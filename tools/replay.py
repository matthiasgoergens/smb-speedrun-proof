"""Replay a power-on FM2 movie at its native rate and emit post-frame CPU RAM."""

import argparse
import base64
import csv
import ctypes as c
import hashlib
from pathlib import Path
import sys
import tempfile
import zipfile


JOYPAD = 1
SYSTEM_RAM = 2
SET_PIXEL_FORMAT = 10
GET_VARIABLE = 15
# FM2 columns RLDUTSBA, in libretro joypad button IDs.
BUTTON_IDS = (7, 6, 5, 4, 3, 2, 0, 8)
RAM_FIELDS = {
    "mode": 0x0770,
    "mode_task": 0x0772,
    "engine_subroutine": 0x000E,
    "world": 0x075F,
    "level": 0x075C,
    "area": 0x0760,
    "interval_timer": 0x077F,
    "game_frame": 0x0009,
    "player_page": 0x006D,
    "player_x": 0x0086,
    "player_y": 0x00CE,
    "star_flag_task": 0x0746,
    "timer_control": 0x0747,
    "pause_status": 0x0776,
    "event_music": 0x07B1,
    **{f"enemy_interval_{slot}": 0x0796 + slot for slot in range(6)},
    "x_speed": 0x0057,
    "x_fraction": 0x0400,
    "collision_bits": 0x0490,
}
POLL_FIELDS = (
    "writes_4016",
    "rises_4016",
    "falls_4016",
    "reads_4016",
    "reads_4017",
    "reads_strobe_high",
)


class GameInfo(c.Structure):
    _fields_ = [
        ("path", c.c_char_p),
        ("data", c.c_void_p),
        ("size", c.c_size_t),
        ("meta", c.c_char_p),
    ]


class CoreVariable(c.Structure):
    _fields_ = [("key", c.c_char_p), ("value", c.c_char_p)]


def read_rom(path):
    if path.suffix.lower() != ".zip":
        return path.read_bytes()
    with zipfile.ZipFile(path) as archive:
        names = [name for name in archive.namelist() if name.lower().endswith(".nes")]
        if len(names) != 1:
            raise ValueError("ROM archive must contain exactly one .nes file")
        return archive.read(names[0])


def read_movie(path, rom, region="NTSC"):
    header = {}
    frames = []
    for line in path.read_text(encoding="utf-8-sig").splitlines():
        if not line:
            continue
        if not line.startswith("|"):
            name, _, value = line.partition(" ")
            header[name] = value
            continue
        fields = line.split("|")
        row = len(frames) + 1
        if len(fields) != 6 or fields[0] or fields[4:] != ["", ""]:
            raise ValueError(f"unsupported FM2 fields in input row {row}")
        if fields[1] != "0" and (row != 1 or fields[1] != "1"):
            raise ValueError(f"unsupported FM2 command in input row {row}")
        controllers = []
        for port, pad in enumerate(fields[2:4]):
            if header.get(f"port{port}") == "0":
                if pad:
                    raise ValueError(f"input for absent controller in input row {row}")
                controllers.append(0)
                continue
            if len(pad) != 8 or any(
                pressed not in (".", " ", button)
                for pressed, button in zip(pad, "RLDUTSBA")
            ):
                raise ValueError(f"invalid controller buttons in input row {row}")
            controllers.append(
                sum(1 << button for pressed, button in zip(pad, BUTTON_IDS) if pressed not in ". ")
            )
        frames.append(tuple(controllers))

    expected = {"version": "3", "port0": "1"}
    for name, value in expected.items():
        if header.get(name) != value:
            raise ValueError(f"unsupported FM2 {name}")
    if header.get("port1") not in ("0", "1"):
        raise ValueError("unsupported FM2 port1")
    if header.get("palFlag", "0") != ("1" if region == "PAL" else "0"):
        raise ValueError(f"FM2 region does not match requested {region} timing")
    for name in ("fourscore", "port2", "binary", "startsFromSavestate",
                 "microphone", "FDS"):
        if header.get(name, "0") != "0":
            raise ValueError(f"unsupported FM2 {name}")
    if "savestate" in header or not frames:
        raise ValueError("expected a non-empty power-on FM2 movie")
    digest = "base64:" + base64.b64encode(hashlib.md5(rom[16:]).digest()).decode("ascii")
    if header.get("romChecksum") != digest:
        raise ValueError("FM2 ROM checksum does not match the ROM payload")
    return frames


def replay(core_path, rom_path, rom, frames, region="NTSC", polls=False, *,
           devices=(), peripheral_input=None, after_frame=None):
    core = c.CDLL(str(core_path.resolve()))
    poll_counters = ()
    if polls:
        try:
            poll_counters = tuple(
                c.c_uint.in_dll(core, f"quicknes_poll_{name}") for name in POLL_FIELDS
            )
        except ValueError as error:
            raise ValueError("--polls requires the instrumented QuickNES core") from error
    pads = (0, 0)
    frame_index = 0
    region_option = region.encode("ascii")

    def environment(command, data):
        if command == GET_VARIABLE:
            variable = CoreVariable.from_address(data)
            if variable.key in (b"quicknes_up_down_allowed", b"fceumm_up_down_allowed"):
                variable.value = b"enabled"
                return True
            if variable.key == b"fceumm_region":
                variable.value = region_option
                return True
        return command == SET_PIXEL_FORMAT

    def input_state(port, device, index, button):
        if port < len(pads) and device == JOYPAD and index == 0 and button < 16:
            return (pads[port] >> button) & 1
        return peripheral_input(frame_index, port, device, index, button) if peripheral_input else 0

    # The core calls these from C. Keep each ctypes callback alive through unload.
    callbacks = (
        ("environment", c.CFUNCTYPE(c.c_bool, c.c_uint, c.c_void_p), environment),
        ("video_refresh", c.CFUNCTYPE(None, c.c_void_p, c.c_uint, c.c_uint, c.c_size_t),
         lambda *_: None),
        ("audio_sample", c.CFUNCTYPE(None, c.c_int16, c.c_int16), lambda *_: None),
        ("audio_sample_batch", c.CFUNCTYPE(c.c_size_t, c.c_void_p, c.c_size_t),
         lambda _, count: count),
        ("input_poll", c.CFUNCTYPE(None), lambda: None),
        ("input_state", c.CFUNCTYPE(c.c_int16, c.c_uint, c.c_uint, c.c_uint, c.c_uint),
         input_state),
    )
    installed = []
    for name, callback_type, implementation in callbacks:
        callback = callback_type(implementation)
        installed.append(callback)
        setter = getattr(core, f"retro_set_{name}")
        setter.argtypes = [callback_type]
        setter.restype = None
        setter(callback)
    for name in ("init", "run", "unload_game", "deinit"):
        function = getattr(core, f"retro_{name}")
        function.argtypes = []
        function.restype = None
    core.retro_load_game.argtypes = [c.POINTER(GameInfo)]
    core.retro_load_game.restype = c.c_bool
    core.retro_get_memory_data.argtypes = [c.c_uint]
    core.retro_get_memory_data.restype = c.c_void_p
    core.retro_get_memory_size.argtypes = [c.c_uint]
    core.retro_get_memory_size.restype = c.c_size_t
    core.retro_api_version.argtypes = []
    core.retro_api_version.restype = c.c_uint
    core.retro_get_region.argtypes = []
    core.retro_get_region.restype = c.c_uint
    core.retro_set_controller_port_device.argtypes = [c.c_uint, c.c_uint]
    core.retro_set_controller_port_device.restype = None
    if core.retro_api_version() != 1:
        raise ValueError("unsupported libretro API version")

    rom_buffer = c.create_string_buffer(rom)
    info = GameInfo(bytes(rom_path), c.addressof(rom_buffer), len(rom), None)
    core.retro_init()
    try:
        if not core.retro_load_game(c.byref(info)):
            raise ValueError("emulator could not load the ROM")
        try:
            if core.retro_get_region() != (1 if region == "PAL" else 0):
                raise ValueError(f"core did not load the game in {region} mode")
            for port, device in devices:
                core.retro_set_controller_port_device(port, device)
            pointer = core.retro_get_memory_data(SYSTEM_RAM)
            if not pointer or core.retro_get_memory_size(SYSTEM_RAM) != 0x800:
                raise ValueError("expected the core to expose 2 KiB of CPU RAM")
            ram = (c.c_uint8 * 0x800).from_address(pointer)
            for frame_index, pads in enumerate(frames):
                core.retro_run()
                if after_frame is not None:
                    after_frame(frame_index + 1, ram)
                yield (
                    *(ram[address] for address in RAM_FIELDS.values()),
                    *(counter.value for counter in poll_counters),
                )
        finally:
            core.retro_unload_game()
    finally:
        core.retro_deinit()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core", type=Path, required=True)
    parser.add_argument("--rom", type=Path, required=True)
    parser.add_argument("--movie", type=Path, required=True)
    parser.add_argument("--region", choices=("NTSC", "PAL"), default="NTSC")
    parser.add_argument("--polls", action="store_true", help="include instrumented QuickNES counters")
    parser.add_argument("--input-skip", type=int, default=0,
                        help="skip this many leading neutral FM2 rows")
    parser.add_argument("--frames", type=int, help="emit the first N emulator frames")
    parser.add_argument("--coast", type=int, default=0,
                        help="append this many neutral frames to the supplied input")
    args = parser.parse_args()
    try:
        rom = read_rom(args.rom)
        if len(rom) < 16 or not rom.startswith(b"NES\x1a"):
            raise ValueError("expected an iNES ROM")
        frames = read_movie(args.movie, rom, args.region)
        if not 0 <= args.input_skip < len(frames):
            raise ValueError("--input-skip must be smaller than the movie length")
        if any(first or second for first, second in frames[:args.input_skip]):
            raise ValueError("--input-skip can only skip neutral input")
        frames = frames[args.input_skip:]
        if args.frames is not None:
            if not 1 <= args.frames <= len(frames):
                raise ValueError("--frames must be between 1 and the movie length")
            frames = frames[:args.frames]
        if args.coast < 0:
            raise ValueError("--coast must be nonnegative")
        frames.extend([(0, 0)] * args.coast)
        writer = csv.writer(sys.stdout, lineterminator="\n")
        poll_fields = POLL_FIELDS if args.polls else ()
        writer.writerow(("emulator_frame", "movie_input_row", *RAM_FIELDS, *poll_fields))
        with tempfile.TemporaryDirectory(prefix="smb-replay-") as directory:
            # FCEUmm may require a physical path even if given an in-memory ROM.
            rom_path = Path(directory) / "game.nes"
            rom_path.write_bytes(rom)
            samples = replay(args.core, rom_path, rom, frames, args.region, polls=args.polls)
            for row, values in enumerate(samples, start=1):
                writer.writerow((row, row + args.input_skip, *values))
    except (OSError, ValueError, zipfile.BadZipFile) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()

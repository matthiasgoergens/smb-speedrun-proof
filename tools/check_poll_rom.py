"""Check the audited SMB1 cartridge poll and its immediate callers."""

import argparse
import hashlib
from pathlib import Path

from replay import read_rom


# The intervals are inclusive at the start and exclusive at the end.
SHARED = {
    (0x8182, 0x81C6): "2d73590ec1cc8ed4c7c7eec6044467602d8275cd7fc0a9a5fc400b6a58e2aac4",
    (0x8E5C, 0x8E92): "d56f87aeb7f5e672e79a8ad843a81b664a01d4fb7ea3a5e6fbf2b545b96010e2",
    (0x8F97, 0x8FBC): "fd3cc2c673eae96ad8d0a87dad2dc01d9b48c2bbeb6ce19fd8fd0f7608e64cfc",
}
NMI_TAIL = {
    "NTSC": "72bd699da7710671291e678f4a54d694675abae60960165bdcdb16bf4c41ff4f",
    "PAL": "4c679a7ac91e476475459b03bf6a43b6b8b7c67501efc68e04a1dc280637085f",
}


def check(image, region):
    if len(image) != 40976 or image[:4] != b"NES\x1a" or image[4:6] != bytes((2, 1)):
        raise ValueError("expected a 32 KiB PRG and 8 KiB CHR iNES image")
    if image[6] & 0xF4 or image[7] & 0xF0:
        raise ValueError("expected a mapper 0 image with no trainer")
    prg = image[16:16 + 32768]
    if int.from_bytes(prg[0x7FFA:0x7FFC], "little") != 0x8082:
        raise ValueError("unexpected NMI vector")
    checks = {(0x80E7, 0x8126): NMI_TAIL[region], **SHARED}
    for (start, end), expected in checks.items():
        digest = hashlib.sha256(prg[start - 0x8000:end - 0x8000]).hexdigest()
        if digest != expected:
            raise ValueError(f"fingerprint differs at ${start:04x} to ${end - 1:04x}")
        print(f"{region}: ${start:04x}–${end - 1:04x} verified")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--region", choices=("NTSC", "PAL"), required=True)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    try:
        check(read_rom(args.rom), args.region)
    except (OSError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()

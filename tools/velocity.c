#include <assert.h>
#include <stdint.h>

static int sign8(uint8_t b) {
    return b < 128 ? b : (int)b - 256;
}

void verify_adjust(uint8_t speed, uint8_t force, uint8_t low,
                   uint8_t high, uint8_t limit, _Bool add) {
    int s = sign8(speed), cap = sign8(limit);
    if (s < -48 || s > 48 || high > 3) return;
    if (add ? (cap < 1 || cap > 48) : (cap < -48 || cap > -1)) return;

    int f = add ? force + low : force - low;
    uint8_t v = add ? speed + high + (f > 255) : speed - high - (f < 0);
    uint8_t diff = v - limit;
    if (add ? diff < 128 : diff >= 128) v = limit;

    int a = high * 256 + low;
    int raw = s * 256 + force + (add ? a : -a);
    int q = raw >= 0 ? raw / 256 : -((-raw + 255) / 256);
    int clipped = (add ? q > cap : q < cap) ? cap : q;
    assert(sign8(v) == clipped);
    assert((uint8_t)f == raw - 256 * q);
    assert(sign8(v) >= -48 && sign8(v) <= 48);
}

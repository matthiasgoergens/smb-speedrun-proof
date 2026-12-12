#include <stdint.h>
#include <stdio.h>

void verify_adjust(uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, _Bool);

int main(void) {
    for (int add = 0; add <= 1; ++add) {
        uint64_t count = 0;
        for (int speed = -48; speed <= 48; ++speed)
            for (int limit = 1; limit <= 48; ++limit)
                for (int amount = 0; amount < 1024; ++amount)
                    for (int force = 0; force < 256; ++force) {
                        verify_adjust(speed, force, amount % 256, amount / 256,
                                      add ? limit : -limit, add);
                        ++count;
                    }
        printf("add=%d calls=%llu\n", add, (unsigned long long)count);
    }
}

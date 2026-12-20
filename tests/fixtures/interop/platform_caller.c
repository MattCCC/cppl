// SPEC: FFI-008, FFI-011, ABI-001, ABI-002
#include <unistd.h>

unsigned observed(int descriptor);
unsigned swapped(unsigned input);

int main(void) {
    if (swapped(0x23000000u) != 35u || swapped(0x01000001u) != 100u)
        return 1;
    int channel[2];
    if (pipe(channel) != 0)
        return 2;
    const unsigned char bytes[] = {7, 100, 255};
    const ssize_t sent = write(channel[1], bytes, sizeof bytes);
    const int closed = close(channel[1]);
    const int ok = sent == 3 && closed == 0 && observed(channel[0]) == 7u && observed(channel[0]) == 100u &&
                   observed(channel[0]) == 100u && observed(channel[0]) == 0u && observed(-1) == 0u;
    return close(channel[0]) != 0 || !ok;
}

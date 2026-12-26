#define SECOND_UNIT
#include "shared_body.cpp"

int main() {
    const unsigned value = part(1u);
    if (value == 1u) {
        return 0;
    }
    return 1;
}

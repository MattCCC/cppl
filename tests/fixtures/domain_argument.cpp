#define Z 0, 1
#define N 0, 1
#define EXPECT_PICK 0
#include "include/domain_argument.hpp"

int main() {
    return PICK(Z) == 1 && PICK(N) == 1 ? 0 : 1;
}

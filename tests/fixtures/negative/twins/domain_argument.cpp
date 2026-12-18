// SPEC: CXXTYPE-008. Neither domain name can inject a second argument.
#define Z 0, 1
#define N 0, 1
#define EXPECT_PICK 1
#include "../../include/domain_argument.hpp"

int main() {
    return 0;
}

#include "cppl/driver/crash.hpp"
#include "cppl/driver/driver.hpp"
#include "math_schema.hpp"

#include <string_view>

int main(int argc, char** argv) {
    cppl::driver::install_crash_report();
    if (argc >= 2 && std::string_view(argv[1]) == "--cppl-math")
        return cppl::driver::math::run(argc, argv);
    return cppl::driver::run_driver(argc, argv);
}

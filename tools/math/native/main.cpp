#include "io.hpp"
#include "law.hpp"

#include <exception>
#include <iostream>
#include <stdexcept>
#include <string>
namespace math {
void dispatch(const string& task, const Strings& args) {
    if (task == "build")
        return build(args);
    throw std::runtime_error("unknown math subcommand " + task);
}
} // namespace math
int main(int argc, char** argv) {
    try {
        math::check(argc >= 3, "expected math root and command");
        math::home = argv[1];
        math::dispatch(argv[2], math::Strings(argv + 3, argv + argc));
        std::cout.flush();
        return std::cout ? 0 : 1;
    } catch (const std::exception& e) {
        std::cerr << "math import: " << e.what() << '\n';
        return 1;
    }
}

// SPEC: SCHEMA-015. Expand an archived candidate fixture. No verification
// or evidence API is available through this helper.
#include "../../compiler/driver/src/math_schema.hpp"

#include <cstddef>
#include <iostream>
#include <string>

int main() {
    namespace math = cppl::driver::math;
    std::string input(1048577, '\0');
    std::cin.read(input.data(), static_cast<std::streamsize>(input.size()));
    if (std::cin.bad() || !std::cin.eof())
        return 2;
    input.resize(static_cast<std::size_t>(std::cin.gcount()));
    try {
        std::cout << math::elaborate(math::parse(input));
        return std::cout ? 0 : 1;
    } catch (const math::Error& error) {
        std::cerr << error.line << ": " << error.what() << '\n';
        return 1;
    }
}

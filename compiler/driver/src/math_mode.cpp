// SPEC: SCHEMA-001, SCHEMA-008. The ordinary driver still owns proof
// construction, rejection and evidence output for the concrete Laws.
#include "cppl/driver/driver.hpp"
#include "cppl/driver/scratch.hpp"
#include "math_schema.hpp"

#include <cstddef>
#include <exception>
#include <fstream>
#include <iostream>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::driver::math {
namespace {
constexpr std::size_t max_input = 1048576;
int usage() {
    std::cerr << "usage: cppl --cppl-math FILE [--cppl-emit-evidence=PATH] [--cppl-emit-projection=PATH]\n";
    return 2;
}
} // namespace
int run(int argc, const char* const* argv) {
    if (argc < 3 || argc > 5)
        return usage();
    try {
        std::vector<const char*> args{argv[0], "-std=c++20", "-fsyntax-only", "-undef"};
        for (int i = 3; i < argc; ++i) {
            const std::string_view flag(argv[i]);
            if (!flag.starts_with("--cppl-emit-evidence=") && !flag.starts_with("--cppl-emit-projection="))
                return usage();
            args.push_back(argv[i]);
        }
        std::ifstream input(argv[2], std::ios::binary);
        if (!input)
            throw Error(1, "cannot open math unit");
        std::string buffer(max_input + 1, '\0');
        input.read(buffer.data(), static_cast<std::streamsize>(buffer.size()));
        if (input.bad() || !input.eof())
            throw Error(1, "read error or math unit exceeds 1 MiB");
        buffer.resize(static_cast<std::size_t>(input.gcount()));
        const auto laws = elaborate(parse(buffer));
        ScratchDirectory scratch;
        const auto file = scratch.path() / "instantiated.cpp";
        if (scratch.path().empty() || !write_scratch_file(file, laws))
            throw Error(1, "cannot write concrete Laws");
        const auto path = file.string();
        args.push_back(path.c_str());
        const int status = run_driver(static_cast<int>(args.size()), args.data());
        if (status != 0)
            return status;
        std::cout << laws;
        return std::cout ? 0 : 1;
    } catch (const Error& e) {
        std::cerr << argv[2] << ':' << e.line << ": error: [math-schema] " << e.what() << '\n';
    } catch (const std::exception& e) {
        std::cerr << "cppl: error: [math-schema] " << e.what() << '\n';
    }
    return 1;
}
} // namespace cppl::driver::math

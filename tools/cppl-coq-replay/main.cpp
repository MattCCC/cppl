#include "build_binding.hpp"
#include "cppl/artifact/evidence.hpp"
#include "wire.hpp"

#include <array>
#include <cstddef>
#include <exception>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <string_view>

namespace {
// Return a bounded prefix. The canonical reader itself refuses oversized input.
std::string read_bounded(const char* path) {
    std::ifstream file(path, std::ios::binary);
    if (!file)
        throw std::runtime_error("cannot open evidence file");
    std::string data;
    std::array<char, 65536> buffer{};
    while (data.size() <= cppl::artifact::kMaxEvidenceBytes && file) {
        file.read(buffer.data(), buffer.size());
        if (file.gcount() > 0)
            data.append(buffer.data(), static_cast<std::size_t>(file.gcount()));
    }
    if (file.bad())
        throw std::runtime_error("cannot read evidence file");
    return data;
}
} // namespace

int main(int argc, char** argv) {
    if (argc >= 2 && std::string_view(argv[1]) == "--describe-build-unit")
        return cppl::replay::describe_build_unit(argc, argv);
    if (argc != 2 || std::string_view(argv[1]).empty() || std::string_view(argv[1]).starts_with("-")) {
        std::cerr << "usage: cppl-coq-replay <canonical.evidence> > replay.wire\n";
        return 2;
    }
    try {
        const auto evidence = cppl::artifact::read_evidence(read_bounded(argv[1]));
        if (!evidence) {
            std::cerr << "cppl-coq-replay: canonical reader refused input\n";
            return 3;
        }
        std::cout << cppl::replay::document(*evidence) << std::flush;
        return std::cout ? 0 : 2;
    } catch (const std::exception& error) {
        std::cerr << "cppl-coq-replay: transport error: " << error.what() << '\n';
        return 2;
    }
}

#include "build_binding.hpp"
#include "cppl/artifact/evidence.hpp"
#include "cppl/artifact/replay_inventory.hpp"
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

int main(int argc, char** argv) try {
    if (argc >= 2 && std::string_view(argv[1]) == "--describe-build-unit")
        return cppl::replay::describe_build_unit(argc, argv);
    const bool with_inventory = argc == 4 && std::string_view(argv[1]) == "--with-inventory";
    if (!with_inventory &&
        (argc != 2 || std::string_view(argv[1]).empty() || std::string_view(argv[1]).starts_with("-"))) {
        std::cerr << "usage: cppl-coq-replay <canonical.evidence> | --with-inventory <inventory> <evidence>\n";
        return 2;
    }
    try {
        const auto evidence = cppl::artifact::read_evidence(read_bounded(argv[with_inventory ? 3 : 1]));
        if (!evidence) {
            std::cerr << "cppl-coq-replay: canonical reader refused input\n";
            return 3;
        }
        if (!cppl::artifact::validate_reductions(*evidence)) {
            std::cerr << "cppl-coq-replay: inconsistent typed Law reduction\n";
            return 3;
        }
        std::string wire = cppl::replay::document(*evidence);
        if (with_inventory) {
            const std::string raw = read_bounded(argv[2]);
            const auto expected = cppl::artifact::read_replay_inventory(raw);
            // Compare all canonical metadata as well as the semantic payload.
            // The extracted checker independently checks the typed claims and
            // context and accepts only proofs from the actual evidence.
            if (!expected || cppl::artifact::replay_inventory(*evidence) != raw) {
                std::cerr << "cppl-coq-replay: inventory differs from evidence\n";
                return 3;
            }
            std::string inventory_wire = cppl::replay::document(*expected);
            constexpr std::string_view prefix = "(ReplayInventoryDocument ";
            if (inventory_wire.size() > cppl::replay::kMaxWireBytes - prefix.size() - 2 ||
                wire.size() > cppl::replay::kMaxWireBytes - prefix.size() - 2 - inventory_wire.size())
                throw std::runtime_error("inventory replay exceeds its wire byte limit");
            wire = std::string(prefix) + inventory_wire + wire + ")\n";
        }
        std::cout << wire << std::flush;
        return std::cout ? 0 : 2;
    } catch (const std::exception& error) {
        std::cerr << "cppl-coq-replay: transport error: " << error.what() << '\n';
        return 2;
    }
} catch (...) {
    return 2;
}

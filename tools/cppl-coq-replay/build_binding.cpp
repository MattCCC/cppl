#include "build_binding.hpp"

#include "cppl/artifact/evidence.hpp"
#include "cppl/artifact/interface.hpp"
#include "cppl/artifact/replay_inventory.hpp"
#include "cppl/artifact/replay_report.hpp"
#include "cppl/source/digest.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>

namespace cppl::replay {
namespace {
namespace fs = std::filesystem;
constexpr std::uintmax_t kMaxHashedFile = std::uintmax_t{8} << 30U;

void require(bool condition, const char* message) {
    if (!condition)
        throw std::runtime_error(message);
}

// Read a regular file exactly once to its observed size. A change to length
// is refused. As elsewhere in the compiler, the build environment must keep
// its input files stable while compiling and recording them.
std::string read_text(const fs::path& path, std::size_t limit) {
    require(fs::is_regular_file(path), "not a regular artifact");
    const auto size = fs::file_size(path);
    require(size <= limit, "artifact exceeds its reader limit");
    std::ifstream in(path, std::ios::binary);
    require(static_cast<bool>(in), "cannot open artifact");
    std::string text(static_cast<std::size_t>(size), '\0');
    in.read(text.data(), static_cast<std::streamsize>(text.size()));
    require(in.gcount() == static_cast<std::streamsize>(text.size()) && !in.bad() &&
                in.peek() == std::ifstream::traits_type::eof(),
            "artifact changed while reading");
    return text;
}

source::Digest digest_file(const fs::path& path) {
    require(fs::is_regular_file(path), "bound input is not a regular file");
    auto left = fs::file_size(path);
    require(left <= kMaxHashedFile, "bound input exceeds hashing limit");
    std::ifstream in(path, std::ios::binary);
    require(static_cast<bool>(in), "cannot open bound input");
    source::Hasher hash;
    std::array<char, 65536> bytes{};
    while (left != 0) {
        const auto wanted = static_cast<std::streamsize>(std::min<std::uintmax_t>(left, bytes.size()));
        in.read(bytes.data(), wanted);
        require(in.gcount() == wanted && !in.bad(), "bound input changed while reading");
        hash.update(bytes.data(), static_cast<std::size_t>(wanted));
        left -= static_cast<std::uintmax_t>(wanted);
    }
    require(in.peek() == std::ifstream::traits_type::eof() && !in.bad(), "bound input grew while reading");
    return hash.finish();
}
} // namespace

int describe_build_unit(int argc, char** argv) {
    if (argc != 8) {
        std::cerr << "usage: cppl-coq-replay --describe-build-unit <evidence> <interface> <object> <source> <compiler> "
                     "<inventory>\n";
        return 2;
    }
    try {
        const auto evidence = artifact::read_evidence(read_text(argv[2], artifact::kMaxEvidenceBytes));
        const auto iface = artifact::parse(read_text(argv[3], artifact::kMaxBytes));
        require(evidence.has_value() && iface.has_value(), "invalid canonical build artifact");
        require(artifact::validate_reductions(*evidence).has_value(), "invalid typed Law reduction");
        require(read_text(argv[7], artifact::kMaxEvidenceBytes) == artifact::replay_inventory(*evidence),
                "evidence does not match the independently recorded claim inventory");
        require(!iface->library && iface->objects.size() == 1, "not a single compiled unit interface");
        require(iface->configuration.kernel == evidence->kernel && iface->configuration.core == evidence->core,
                "interface and evidence versions differ");
        require(iface->configuration.build == digest_file(argv[6]), "compiler identity differs");
        require(iface->objects.front().digest == digest_file(argv[4]), "object binding differs");
        const std::string primary = fs::absolute(argv[5]).lexically_normal().string();
        require(iface->unit == primary, "interface names another translation unit");
        bool primary_seen = false;
        for (const auto& file : iface->sources) {
            require(fs::path(file.path).is_absolute(), "interface source is not absolute");
            require(file.digest == digest_file(file.path), "bound source or dependency changed");
            primary_seen = primary_seen || file.path == primary;
        }
        require(primary_seen, "primary source is absent from the source binding");
        std::size_t proven = 0, relative = 0, trusted = 0;
        for (const auto& entry : evidence->obligations) {
            if (!entry.proof) {
                require(entry.premises.empty(), "assumption carries premises");
                ++trusted;
            } else if (entry.premises.empty()) {
                ++proven;
            } else {
                ++relative;
            }
        }
        // These are claims in the canonical document, not checker verdicts.
        std::cout << "COUNTS " << evidence->obligations.size() << ' ' << proven << ' ' << relative << ' ' << trusted
                  << "\nSOURCES " << iface->sources.size() << '\n';
        for (std::size_t i = 0; i < evidence->obligations.size(); ++i) {
            const auto& entry = evidence->obligations[i];
            const char* status = !entry.proof ? "TRUSTED" : entry.premises.empty() ? "PROVEN" : "RELATIVE";
            std::cout << artifact::replay_report_line(status, i, entry);
        }
        std::cout << "COMPLETE " << evidence->obligations.size() << '\n' << std::flush;
        return std::cout ? 0 : 2;
    } catch (const std::exception& e) {
        std::cerr << "cppl-coq-replay: build binding: " << e.what() << '\n';
        return 2;
    }
}
} // namespace cppl::replay

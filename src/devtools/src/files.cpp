#include "cppl/devtools/files.hpp"

#include <cerrno>
#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <ios>
#include <string>
#include <string_view>
#include <system_error>

// mkdtemp is declared in <stdlib.h> by glibc, as POSIX specifies, and in
// <unistd.h> by macOS. Both are included so each platform finds its own.
#include <stdlib.h> // IWYU pragma: keep
#include <unistd.h> // IWYU pragma: keep

namespace cppl::devtools {

namespace fs = std::filesystem;

std::string read_text(const fs::path& path, std::size_t limit) {
    std::error_code error;
    if (!fs::is_regular_file(path, error)) {
        throw Failure("'" + path.string() + "' is not a file that can be read");
    }
    std::ifstream stream(path, std::ios::binary);
    if (!stream) {
        throw Failure("could not open '" + path.string() + "'");
    }
    constexpr std::size_t kChunk = std::size_t{1} << 16U;
    std::string text;
    std::string buffer(kChunk, '\0');
    while (text.size() <= limit) {
        stream.read(buffer.data(), static_cast<std::streamsize>(buffer.size()));
        const std::streamsize got = stream.gcount();
        if (got <= 0) {
            break;
        }
        text.append(buffer, 0, static_cast<std::size_t>(got));
    }
    if (stream.bad()) {
        throw Failure("could not read '" + path.string() + "'");
    }
    if (text.size() > limit) {
        throw Failure("'" + path.string() + "' is larger than " + std::to_string(limit) + " bytes");
    }
    return text;
}

void write_new(const fs::path& path, std::string_view text) {
    std::ofstream stream(path, std::ios::binary | std::ios::noreplace);
    if (!stream) {
        std::error_code error;
        throw Failure(fs::exists(path, error) ? "'" + path.string() + "' already exists"
                                              : "could not create '" + path.string() + "'");
    }
    stream.write(text.data(), static_cast<std::streamsize>(text.size()));
    stream.close();
    if (!stream) {
        throw Failure("could not write '" + path.string() + "'");
    }
}

void create_private_directory(const fs::path& path) {
    std::error_code error;
    if (!fs::create_directory(path, error)) {
        throw Failure(error ? "could not create '" + path.string() + "': " + error.message()
                            : "'" + path.string() + "' already exists");
    }
    fs::permissions(path, fs::perms::owner_all, error);
    if (error) {
        throw Failure("could not restrict '" + path.string() + "' to its owner: " + error.message());
    }
}

std::string well_formed_utf8(std::string_view text) {
    const auto byte = [&](std::size_t index) {
        return static_cast<std::uint8_t>(text[index]);
    };
    std::string out;
    out.reserve(text.size());
    for (std::size_t index = 0; index < text.size();) {
        const std::uint8_t lead = byte(index);
        std::size_t length = 0;
        std::uint8_t low = 0x80;
        std::uint8_t high = 0xBF;
        if (lead < 0x80) {
            length = 1;
        } else if (lead >= 0xC2 && lead <= 0xDF) {
            length = 2;
        } else if (lead >= 0xE0 && lead <= 0xEF) {
            length = 3;
            low = lead == 0xE0 ? 0xA0 : low;   // no overlong form
            high = lead == 0xED ? 0x9F : high; // no surrogate
        } else if (lead >= 0xF0 && lead <= 0xF4) {
            length = 4;
            low = lead == 0xF0 ? 0x90 : low;
            high = lead == 0xF4 ? 0x8F : high; // nothing above U+10FFFF
        }
        bool valid = length != 0 && length <= text.size() - index;
        for (std::size_t next = 1; valid && next < length; ++next) {
            const std::uint8_t continuation = byte(index + next);
            valid = continuation >= (next == 1 ? low : 0x80) && continuation <= (next == 1 ? high : 0xBF);
        }
        if (valid) {
            out += text.substr(index, length);
            index += length;
        } else {
            out += "\xEF\xBF\xBD";
            ++index;
        }
    }
    return out;
}

TemporaryDirectory::TemporaryDirectory() : TemporaryDirectory(fs::temp_directory_path()) {}

TemporaryDirectory::TemporaryDirectory(const fs::path& parent) {
    std::string pattern = (parent / ".cppl-XXXXXX").string();
    const char* created = ::mkdtemp(pattern.data());
    if (created == nullptr) {
        throw Failure("could not create a temporary directory in '" + parent.string() +
                      "': " + std::generic_category().message(errno));
    }
    path_ = created;
}

TemporaryDirectory::~TemporaryDirectory() {
    std::error_code error;
    fs::remove_all(path_, error);
}

} // namespace cppl::devtools

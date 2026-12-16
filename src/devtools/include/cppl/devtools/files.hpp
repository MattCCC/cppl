#pragma once

#include <cstddef>
#include <filesystem>
#include <stdexcept>
#include <string>
#include <string_view>

namespace cppl::devtools {

// What a tool reports to its user and stops on: an input it refuses, or a
// step that could not be done. main() prints it.
class Failure : public std::runtime_error {
  public:
    explicit Failure(const std::string& message) : std::runtime_error(message) {}
};

inline constexpr std::size_t kMaxFileBytes = std::size_t{8} << 20U;

// The contents of a regular file of at most `limit` bytes. Throws Failure for
// anything else, before reading past the limit.
[[nodiscard]] std::string read_text(const std::filesystem::path& path, std::size_t limit = kMaxFileBytes);

// Writes a file that does not exist yet; one that does is never overwritten.
void write_new(const std::filesystem::path& path, std::string_view text);

// Creates a directory only its owner can enter; one that exists is refused.
void create_private_directory(const std::filesystem::path& path);

// `text` with every byte that is not part of well-formed UTF-8 replaced by
// U+FFFD, so output of another program can stand in a JSON string.
[[nodiscard]] std::string well_formed_utf8(std::string_view text);

// A directory of this object's own under `parent`, owner-only, removed with it.
class TemporaryDirectory {
  public:
    TemporaryDirectory();
    explicit TemporaryDirectory(const std::filesystem::path& parent);

    TemporaryDirectory(const TemporaryDirectory&) = delete;
    TemporaryDirectory& operator=(const TemporaryDirectory&) = delete;

    ~TemporaryDirectory();

    [[nodiscard]] const std::filesystem::path& path() const {
        return path_;
    }

  private:
    std::filesystem::path path_;
};

} // namespace cppl::devtools

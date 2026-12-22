#pragma once

// A directory a tool works in, made with POSIX's mkdtemp, so the developer
// tools that need one are the POSIX-only ones; reading and writing files
// (cppl/devtools/files.hpp) is portable.

#include <filesystem>

namespace cppl::devtools {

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

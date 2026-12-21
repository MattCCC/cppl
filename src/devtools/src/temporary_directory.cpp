#include "cppl/devtools/temporary_directory.hpp"

#include "cppl/devtools/files.hpp"

#include <cerrno>
#include <filesystem>
#include <string>
#include <system_error>

// mkdtemp is declared in <stdlib.h> by glibc, as POSIX specifies, and in
// <unistd.h> by macOS. Both are included so each platform finds its own.
#include <stdlib.h> // IWYU pragma: keep
#include <unistd.h> // IWYU pragma: keep

namespace cppl::devtools {

namespace fs = std::filesystem;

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

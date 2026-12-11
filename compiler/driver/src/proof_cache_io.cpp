#include "proof_cache_io.hpp"

#include "cppl/artifact/evidence.hpp"
#include "cppl/artifact/proof_cache.hpp"
#include "cppl/automation/evidence.hpp"
#include "cppl/driver/options.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/obligations/interface.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/verifier_semantics.hpp"

#include <cstddef>
#include <cstdint>
#include <expected>
#include <filesystem>
#include <fstream>
#include <ios>
#include <iostream>
#include <optional>
#include <random>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>

#ifndef _WIN32
#include <cerrno>
#include <fcntl.h>
#include <span>
#include <sys/stat.h>
#include <sys/types.h>
#include <unistd.h>
#endif

namespace cppl::driver::detail {

namespace {

constexpr std::string_view kStatsMagic = "cppl-proof-cache-stats 1";

enum class Found : std::uint8_t {
    Absent,   // no file by that name
    Unusable, // a file that is not one an entry can be: refused unread
    Read,
};

struct EntryFile {
    Found found = Found::Absent;
    std::string text;
};

// A name no other writer of the directory has chosen, for a partial entry.
std::string unique_suffix() {
    std::random_device random;
    constexpr std::string_view kHex = "0123456789abcdef";
    std::string suffix;
    for (int word = 0; word < 4; ++word) {
        std::uint32_t value = random();
        for (int digit = 0; digit < 8; ++digit) {
            suffix.push_back(kHex[value & 0xfU]);
            value >>= 4U;
        }
    }
    return suffix;
}

#ifndef _WIN32

// An open file descriptor, closed when it goes out of scope.
class Descriptor {
  public:
    explicit Descriptor(int descriptor) noexcept : descriptor_(descriptor) {}
    Descriptor(const Descriptor&) = delete;
    Descriptor& operator=(const Descriptor&) = delete;
    Descriptor(Descriptor&&) = delete;
    Descriptor& operator=(Descriptor&&) = delete;
    ~Descriptor() {
        if (descriptor_ >= 0) {
            ::close(descriptor_);
        }
    }

    [[nodiscard]] int get() const noexcept {
        return descriptor_;
    }

    // Closes now, saying whether everything written reached the file.
    [[nodiscard]] bool close() noexcept {
        const int descriptor = descriptor_;
        descriptor_ = -1;
        return ::close(descriptor) == 0;
    }

  private:
    int descriptor_;
};

// An entry is a regular file of the directory itself. No link is followed,
// and opening never waits: a FIFO or a device planted under an entry's name
// is refused rather than read.
EntryFile read_entry(const std::filesystem::path& path) {
    // NOLINTNEXTLINE(cppcoreguidelines-pro-type-vararg): open(2) is variadic by POSIX, and no mode is passed.
    const Descriptor file(::open(path.c_str(), O_RDONLY | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK));
    if (file.get() < 0) {
        return EntryFile{errno == ENOENT ? Found::Absent : Found::Unusable, {}};
    }
    struct stat status{};
    if (::fstat(file.get(), &status) != 0 || !S_ISREG(status.st_mode) || status.st_size < 0 ||
        static_cast<std::uintmax_t>(status.st_size) > artifact::kMaxEvidenceBytes) {
        return EntryFile{Found::Unusable, {}};
    }
    const auto size = static_cast<std::size_t>(status.st_size);
    // One byte past the size is asked for, so a file that grew since it was
    // examined is refused rather than read in part.
    std::string text(size + 1, '\0');
    std::size_t total = 0;
    while (total < text.size()) {
        const std::span<char> rest = std::span<char>(text).subspan(total);
        const ssize_t got = ::read(file.get(), rest.data(), rest.size());
        if (got < 0 && errno == EINTR) {
            continue;
        }
        if (got <= 0) {
            break;
        }
        total += static_cast<std::size_t>(got);
    }
    if (total != size) {
        return EntryFile{Found::Unusable, {}};
    }
    text.resize(size);
    return EntryFile{Found::Read, std::move(text)};
}

bool write_all(const Descriptor& file, std::string_view text) {
    while (!text.empty()) {
        const ssize_t written = ::write(file.get(), text.data(), text.size());
        if (written < 0 && errno == EINTR) {
            continue;
        }
        if (written <= 0) {
            return false;
        }
        text.remove_prefix(static_cast<std::size_t>(written));
    }
    return true;
}

// Writes `text` to a partial file only this writer can have created, never
// through a link, and renames it over `destination`, so a reader sees the old
// entry or the new one whole, however many compiles write the same entry at
// once.
bool write_entry(const std::filesystem::path& destination, std::string_view text) {
    for (int attempt = 0; attempt < 4; ++attempt) {
        std::filesystem::path partial = destination;
        partial += ".partial-" + unique_suffix();
        // NOLINTNEXTLINE(cppcoreguidelines-pro-type-vararg): open(2) is variadic by POSIX; the mode is an int.
        Descriptor file(::open(partial.c_str(), O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC | O_NOFOLLOW, 0644));
        if (file.get() < 0) {
            if (errno == EEXIST) {
                continue;
            }
            return false;
        }
        const bool complete = write_all(file, text);
        std::error_code error;
        if (file.close() && complete) {
            std::filesystem::rename(partial, destination, error);
            if (!error) {
                return true;
            }
        }
        std::filesystem::remove(partial, error);
        return false;
    }
    return false;
}

#else

// Without O_NOFOLLOW, the entry is examined first and read only when it is a
// regular file within the bound, and never past the size it had then.
EntryFile read_entry(const std::filesystem::path& path) {
    std::error_code error;
    const std::filesystem::file_status status = std::filesystem::symlink_status(path, error);
    if (status.type() == std::filesystem::file_type::not_found) {
        return EntryFile{Found::Absent, {}};
    }
    if (error || status.type() != std::filesystem::file_type::regular) {
        return EntryFile{Found::Unusable, {}};
    }
    const std::uintmax_t size = std::filesystem::file_size(path, error);
    if (error || size > artifact::kMaxEvidenceBytes) {
        return EntryFile{Found::Unusable, {}};
    }
    std::ifstream stream(path, std::ios::binary);
    std::string text(static_cast<std::size_t>(size) + 1, '\0');
    stream.read(text.data(), static_cast<std::streamsize>(text.size()));
    if (stream.bad() || static_cast<std::uintmax_t>(stream.gcount()) != size) {
        return EntryFile{Found::Unusable, {}};
    }
    text.resize(static_cast<std::size_t>(size));
    return EntryFile{Found::Read, std::move(text)};
}

bool write_entry(const std::filesystem::path& destination, std::string_view text) {
    std::filesystem::path partial = destination;
    partial += ".partial-" + unique_suffix();
    std::error_code error;
    if (std::filesystem::exists(std::filesystem::symlink_status(partial, error))) {
        return false;
    }
    {
        std::ofstream stream(partial, std::ios::binary | std::ios::trunc);
        stream.write(text.data(), static_cast<std::streamsize>(text.size()));
        if (!stream) {
            std::filesystem::remove(partial, error);
            return false;
        }
    }
    std::filesystem::rename(partial, destination, error);
    if (error) {
        std::filesystem::remove(partial, error);
        return false;
    }
    return true;
}

#endif

// What this compiler's searches are, as a key names them: its version, its
// declared verification semantics and the digest of its semantic sources.
artifact::SearchIdentity this_compiler() {
    artifact::SearchIdentity identity;
    identity.compiler = CPPL_VERSION;
    identity.semantics = std::string(obligations::kVerificationSemanticsVersion);
    identity.verifier.bytes = kVerifierSemanticsDigest;
    return identity;
}

} // namespace

std::string describe(const ProofCacheCounts& counts) {
    std::string text(kStatsMagic);
    text += '\n';
    const auto line = [&text](std::string_view name, std::size_t value) {
        text += name;
        text += ' ';
        text += std::to_string(value);
        text += '\n';
    };
    line("consulted", counts.consulted);
    line("reused", counts.reused);
    line("absent", counts.absent);
    line("refused", counts.refused);
    line("rejected", counts.rejected);
    line("unkeyed", counts.unkeyed);
    line("recorded", counts.recorded);
    line("unrecorded", counts.unrecorded);
    return text;
}

DirectoryCache::DirectoryCache(std::filesystem::path directory, artifact::SearchIdentity identity)
    : directory_(std::move(directory)),
      identity_(std::move(identity)) {
    std::error_code error;
    std::filesystem::create_directories(directory_, error);
    usable_ = !error && std::filesystem::is_directory(directory_, error) && !error;
}

std::optional<automation::Evidence> DirectoryCache::recall(const kernel::Context& context,
                                                           const kernel::Proposition& goal) {
    ++counts_.consulted;
    const std::optional<source::Digest> key = artifact::search_key(identity_, context, goal);
    if (!key.has_value()) {
        ++counts_.unkeyed;
        return std::nullopt;
    }
    if (!usable_) {
        ++counts_.absent;
        return std::nullopt;
    }
    const EntryFile file = read_entry(directory_ / (key->to_hex() + ".evidence"));
    if (file.found == Found::Absent) {
        ++counts_.absent;
        return std::nullopt;
    }
    if (file.found == Found::Unusable) {
        ++counts_.refused;
        return std::nullopt;
    }
    std::expected<artifact::SearchAnswer, std::string> answer =
        artifact::read_search_entry(file.text, identity_, context, goal);
    if (!answer.has_value()) {
        ++counts_.refused;
        return std::nullopt;
    }
    return automation::Evidence{std::move(answer->proof), std::move(answer->strategy)};
}

void DirectoryCache::recalled(const kernel::Context& /*context*/, const kernel::Proposition& /*goal*/, bool accepted) {
    ++(accepted ? counts_.reused : counts_.rejected);
}

void DirectoryCache::remember(const kernel::Context& context, const kernel::Proposition& goal,
                              const automation::Evidence& evidence) {
    const std::optional<source::Digest> key = artifact::search_key(identity_, context, goal);
    const std::optional<std::string> text = artifact::write_search_entry(
        identity_, context, goal, artifact::SearchAnswer{evidence.proof, evidence.strategy});
    if (!usable_ || !key.has_value() || !text.has_value() ||
        !write_entry(directory_ / (key->to_hex() + ".evidence"), *text)) {
        ++counts_.unrecorded;
        return;
    }
    ++counts_.recorded;
}

ProofCache::ProofCache(const Options& options) : stats_(options.proof_cache_stats) {
    if (!options.proof_cache.empty()) {
        cache_.emplace(options.proof_cache, this_compiler());
    }
}

automation::SearchCache* ProofCache::search() noexcept {
    return cache_.has_value() ? &*cache_ : nullptr;
}

void ProofCache::finish() const {
    if (stats_.empty()) {
        return;
    }
    std::ofstream stream(stats_, std::ios::binary | std::ios::trunc);
    const std::string text = describe(cache_.has_value() ? cache_->counts() : ProofCacheCounts{});
    stream.write(text.data(), static_cast<std::streamsize>(text.size()));
    if (!stream) {
        std::cerr << "cppl: warning: cannot write proof cache statistics '" << stats_ << "'\n";
    }
}

} // namespace cppl::driver::detail

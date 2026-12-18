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
#include <deque>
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

CommandCache::DirectoryBudget::DirectoryBudget(const std::filesystem::path& directory, std::uintmax_t limit)
    : marker_(directory / ".cppl-proof-cache-writing"),
      limit_(limit) {
    namespace fs = std::filesystem;
    std::error_code error;
    owned_ = fs::create_directory(marker_, error);
    if (!owned_) {
        return;
    }
    // Count regular evidence files only. Do not follow a link, open a
    // pipe, or retain an in-memory list proportional to directory size.
    fs::directory_iterator file(directory, error);
    const fs::directory_iterator end;
    constexpr std::size_t max_files = 65536;
    std::size_t seen = 0;
    for (; !error && file != end; file.increment(error)) {
        if (++seen > max_files) {
            return;
        }
        if (file->path().extension() != ".evidence") {
            continue;
        }
        const auto status = file->symlink_status(error);
        if (error) {
            return;
        }
        if (fs::is_regular_file(status)) {
            const auto bytes = file->file_size(error);
            if (error || bytes > limit_ - used_) {
                return;
            }
            used_ += bytes;
        }
    }
    ready_ = !error;
}

CommandCache::DirectoryBudget::~DirectoryBudget() {
    if (owned_) {
        std::error_code error;
        if (std::filesystem::is_directory(std::filesystem::symlink_status(marker_, error))) {
            std::filesystem::remove(marker_, error);
        }
    }
}

bool CommandCache::DirectoryBudget::publish(const std::filesystem::path& path, std::string_view text) {
    namespace fs = std::filesystem;
    if (!ready_) {
        return false;
    }
    // Replacing a refused regular entry releases exactly its old size
    // when the rename succeeds. A write failure spends no budget.
    std::error_code error;
    const auto status = fs::symlink_status(path, error);
    std::uintmax_t old = 0;
    if (status.type() != fs::file_type::not_found) {
        if (error || !fs::is_regular_file(status)) {
            return false;
        }
        old = fs::file_size(path, error);
        if (error || old > used_) {
            return false;
        }
    }
    const auto retained = used_ - old;
    if (text.size() > limit_ - retained || !write_entry(path, text)) {
        return false;
    }
    used_ = retained + text.size();
    return true;
}

CommandCache::CommandCache(const Options& options)
    : limit_(options.proof_cache_memory),
      directory_(options.proof_cache),
      directory_limit_(options.proof_cache_limit),
      identity_(this_compiler()) {
    if (limit_ != 0) {
        usable_ = true;
        return;
    }
    std::error_code error;
    std::filesystem::create_directories(directory_, error);
    usable_ = !error && std::filesystem::is_directory(directory_, error) && !error;
}

std::optional<automation::Evidence> CommandCache::recall(const kernel::Context& context,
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
    EntryFile file;
    std::string_view text;
    if (limit_ != 0) {
        const auto found = entries_.find(key->to_hex());
        if (found == entries_.end()) {
            ++counts_.absent;
            return std::nullopt;
        }
        text = found->second;
    } else {
        file = read_entry(directory_ / (key->to_hex() + ".evidence"));
        if (file.found == Found::Absent) {
            ++counts_.absent;
            return std::nullopt;
        }
        if (file.found == Found::Unusable) {
            ++counts_.refused;
            return std::nullopt;
        }
        text = file.text;
    }
    std::expected<artifact::SearchAnswer, std::string> answer =
        artifact::read_search_entry(text, identity_, context, goal);
    if (!answer.has_value()) {
        ++counts_.refused;
        return std::nullopt;
    }
    return automation::Evidence{std::move(answer->proof), std::move(answer->strategy)};
}

void CommandCache::recalled(const kernel::Context& /*context*/, const kernel::Proposition& /*goal*/, bool accepted) {
    ++(accepted ? counts_.reused : counts_.rejected);
}

bool CommandCache::store(const artifact::SearchEntry& entry) {
    const std::string key = entry.key.to_hex();
    if (limit_ == 0) {
        const auto path = directory_ / (key + ".evidence");
        if (directory_limit_ == 0) {
            return write_entry(path, entry.text);
        }
        if (!budget_) {
            budget_.emplace(directory_, directory_limit_);
        }
        return budget_->publish(path, entry.text);
    }
    // The writer already bounded this entry by limit_. Bound all retained
    // bytes and separately bound index overhead. Evict oldest insertions first.
    constexpr std::size_t max_entries = 4096;
    if (const auto previous = entries_.find(key); previous != entries_.end()) {
        used_ -= previous->second.size();
        entries_.erase(previous);
        std::erase(order_, key);
    }
    while (used_ > limit_ - entry.text.size() || order_.size() >= max_entries) {
        const auto oldest = entries_.find(order_.front());
        used_ -= oldest->second.size();
        entries_.erase(oldest);
        order_.pop_front();
    }
    entries_.emplace(key, entry.text);
    order_.push_back(key);
    used_ += entry.text.size();
    return true;
}

void CommandCache::remember(const kernel::Context& context, const kernel::Proposition& goal,
                            const automation::Evidence& evidence) {
    if (!usable_) {
        ++counts_.unrecorded;
        return;
    }
    // Skip the rest of the serialization and the round trip through the
    // reader if even an empty store could not fit this answer.
    std::size_t bytes = limit_ == 0 ? artifact::kMaxEvidenceBytes : limit_;
    if (directory_limit_ != 0 && directory_limit_ < bytes) {
        bytes = static_cast<std::size_t>(directory_limit_);
    }
    const auto entry = artifact::make_search_entry(identity_, context, goal, evidence.proof, evidence.strategy, bytes);
    if (!entry || !store(*entry)) {
        ++counts_.unrecorded;
        return;
    }
    ++counts_.recorded;
}

ProofCache::ProofCache(const Options& options) : stats_(options.proof_cache_stats) {
    if (!options.proof_cache.empty() || options.proof_cache_memory != 0) {
        cache_.emplace(options);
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

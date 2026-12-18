#pragma once

// The proof-search cache (directory or memory, TRUST.md 32.4):
// answers earlier searches found, read back as candidates for the kernel to
// check, and the answers this compile's searches find, written for the next.
//
// Everything in the directory is untrusted input, whoever wrote it: an entry is
// read only as a regular file of the directory itself, within the bound of the
// evidence format, and refused unless it is exactly the entry this compiler
// writes for the goal asked (artifact::read_search_entry). Whatever it holds
// then still has to be accepted by the kernel (automation::propose). A problem
// with the cache is never a diagnostic: it costs a search, and the compile's
// verdicts, diagnostics and outputs are those of a compile without the cache.
//
// This header is a private implementation detail of cppl_driver.

#include "cppl/artifact/proof_cache.hpp"
#include "cppl/automation/evidence.hpp"
#include "cppl/automation/search_cache.hpp"
#include "cppl/driver/options.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"

#include <cstddef>
#include <cstdint>
#include <deque>
#include <filesystem>
#include <map>
#include <optional>
#include <string>
#include <string_view>

namespace cppl::driver::detail {

// How a command used its cache. Counts only, in a fixed order, so the same
// command against the same cache reports the same text every time.
struct ProofCacheCounts {
    std::size_t consulted = 0;  // goals the cache was asked about
    std::size_t reused = 0;     // answers recalled and accepted again by the kernel
    std::size_t absent = 0;     // goals with no entry
    std::size_t refused = 0;    // entries unreadable, corrupt, stale or foreign
    std::size_t rejected = 0;   // entries read whole whose proof the kernel refused
    std::size_t unkeyed = 0;    // goals calling a definition the context lacks
    std::size_t recorded = 0;   // answers written
    std::size_t unrecorded = 0; // answers that could not be written
};

[[nodiscard]] std::string describe(const ProofCacheCounts& counts);

// A directory or an invocation-local store. Both use the same canonical
// entry reader and the same search key.
class CommandCache final : public automation::SearchCache {
  public:
    explicit CommandCache(const Options& options);

    [[nodiscard]] std::optional<automation::Evidence> recall(const kernel::Context& context,
                                                             const kernel::Proposition& goal) override;
    void recalled(const kernel::Context& context, const kernel::Proposition& goal, bool accepted) override;
    void remember(const kernel::Context& context, const kernel::Proposition& goal,
                  const automation::Evidence& evidence) override;

    [[nodiscard]] const ProofCacheCounts& counts() const noexcept {
        return counts_;
    }

  private:
    // A single scan, on the first write. Other limited writers may
    // still read the directory while this command owns its budget.
    class DirectoryBudget {
      public:
        DirectoryBudget(const std::filesystem::path& directory, std::uintmax_t limit);
        ~DirectoryBudget();
        DirectoryBudget(const DirectoryBudget&) = delete;
        DirectoryBudget& operator=(const DirectoryBudget&) = delete;
        DirectoryBudget(DirectoryBudget&&) = delete;
        DirectoryBudget& operator=(DirectoryBudget&&) = delete;
        bool publish(const std::filesystem::path& path, std::string_view text);

      private:
        std::filesystem::path marker_;
        std::uintmax_t limit_;
        std::uintmax_t used_ = 0;
        bool owned_ = false;
        bool ready_ = false;
    };

    bool store(const artifact::SearchEntry& entry);
    std::size_t limit_;
    std::size_t used_ = 0;
    std::map<std::string, std::string> entries_;
    std::deque<std::string> order_;
    std::filesystem::path directory_;
    std::uintmax_t directory_limit_;
    std::optional<DirectoryBudget> budget_;
    artifact::SearchIdentity identity_;
    bool usable_ = false;
    ProofCacheCounts counts_;
};

// One cache shared by every translation unit in this command when enabled.
class ProofCache {
  public:
    explicit ProofCache(const Options& options);

    // What a compile offers its searches: null when there is no cache.
    [[nodiscard]] automation::SearchCache* search() noexcept;

    // Writes how the cache was used where `--cppl-proof-cache-stats` asked,
    // once the command's units are compiled. A file that cannot be written is
    // a warning, since it changes nothing that was verified.
    void finish() const;

  private:
    std::optional<CommandCache> cache_;
    std::string stats_;
};

} // namespace cppl::driver::detail

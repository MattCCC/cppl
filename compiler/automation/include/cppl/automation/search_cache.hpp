#pragma once

#include "cppl/automation/evidence.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"

#include <optional>
#include <string_view>

namespace cppl::automation {

// Answers earlier searches found, offered back to the search as candidates
// (TRUST.md 32.4).
//
// A cache can save a search and never a check. What `recall` returns is put to
// the kernel for exactly the goal asked, under the context given, before
// `propose` uses it, and when the kernel refuses it the search runs as though
// nothing had been recalled. An implementation is therefore trusted for
// nothing: a stale, corrupt or forged answer costs a search, and never becomes
// evidence the kernel did not accept for the goal now asked.
class SearchCache {
  public:
    SearchCache() = default;
    SearchCache(const SearchCache&) = delete;
    SearchCache& operator=(const SearchCache&) = delete;
    SearchCache(SearchCache&&) = delete;
    SearchCache& operator=(SearchCache&&) = delete;
    virtual ~SearchCache() = default;

    // Evidence an earlier search found for `goal` under `context`, if the
    // cache holds any for exactly that question.
    [[nodiscard]] virtual std::optional<Evidence> recall(const kernel::Context& context,
                                                         const kernel::Proposition& goal) = 0;

    // Whether the kernel accepted what `recall` returned for `goal`.
    virtual void recalled(const kernel::Context& context, const kernel::Proposition& goal, bool accepted) = 0;

    // Evidence a search found for `goal` under `context`, which the kernel
    // accepted.
    virtual void remember(const kernel::Context& context, const kernel::Proposition& goal,
                          const Evidence& evidence) = 0;
};

// Whether `strategy` names a strategy a cached answer may come from: one the
// search runs after the first. A recalled answer naming any other is refused
// unchecked, so a cache cannot put text of its own where a strategy is shown.
[[nodiscard]] bool recallable(std::string_view strategy);

} // namespace cppl::automation

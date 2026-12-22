#pragma once

// Which function of a unit's resource certificate document the compile's
// gate removes when the document is not checked (SPEC.md MEM-058): the one
// the decision names, or else the one bisection of the document's prefixes
// finds. Every function removed is reported as refused, and every function
// calling it as depending on it; what remains is checked again, so a
// function is covered only in a document the independent checker accepted.
//
// This header is a private implementation detail of cppl_driver.

#include <cstddef>
#include <functional>
#include <optional>
#include <span>
#include <string>
#include <vector>

namespace cppl::driver::detail {

// The decision on one document of some of a unit's functions, which are
// named by their position in the unit.
struct DocumentDecision {
    bool checked = false;
    // The function the decision names as at fault, where it names one.
    std::optional<std::size_t> fault;
    std::string reason;
    // The rule of the resource calculus the refusal names, where the
    // producer, the kernel or the checker refused the document; empty where
    // a bound or the round trip of its text did (RFC 0031 section 10).
    std::string rule;
};

struct DocumentFault {
    std::size_t function = 0;
    std::string reason;
    std::string rule;
};

// `members` ordered so that every function follows the functions it calls,
// `calls[f]` being those of `f`; the unit's calls are acyclic, recursion
// being refused first. Every prefix of the order is then closed under calls,
// and so a document of its own.
[[nodiscard]] std::vector<std::size_t> callees_first(std::span<const std::size_t> members,
                                                     std::span<const std::vector<std::size_t>> calls);

// The function to remove from the document of `order`, nonempty and
// callees-first, which `whole` did not check: the one `whole` names, or else
// the function whose addition to the longest prefix `decide` checks makes the
// first prefix it does not, which bisection finds in a number of decisions
// logarithmic in the document's size. The reason is the checker's own, of the
// decision that isolated it.
[[nodiscard]] DocumentFault function_at_fault(
    std::span<const std::size_t> order, const DocumentDecision& whole,
    const std::function<DocumentDecision(std::span<const std::size_t>)>& decide);

} // namespace cppl::driver::detail

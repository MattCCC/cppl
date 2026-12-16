#pragma once

#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"

#include <cstddef>
#include <cstdint>
#include <deque>
#include <optional>
#include <vector>

// The premises supposed on the way into a goal, and what they make available
// to its evidence.
namespace cppl::obligations::detail {

// A premise supposed on the way into a goal, with the number of binders that
// stood over it at the time.
struct Supposed {
    kernel::Proposition proposition;
    std::size_t binders = 0;
};

// Everything the supposed premises make available at one depth, innermost
// premise first, then what their implications offer. Each entry states how its
// evidence is reached; only the evidence a candidate uses is built.
class Available {
  public:
    Available(const std::deque<Supposed>& supposed, std::size_t binders);

    [[nodiscard]] std::size_t size() const {
        return entries_.size();
    }
    [[nodiscard]] const kernel::Proposition& operator[](std::size_t index) const {
        return *entries_[index].proposition;
    }
    [[nodiscard]] std::optional<std::size_t> find(const kernel::Proposition& proposition, std::size_t from = 0) const;
    [[nodiscard]] kernel::ProofTerm evidence(std::size_t index) const;

  private:
    enum class Reached : std::uint8_t { Supposed, Left, Right, Concluded };
    struct Entry {
        const kernel::Proposition* proposition = nullptr;
        Reached reached = Reached::Supposed;
        // The hypothesis supposed, or the entry this one was reached from.
        std::size_t from = 0;
        std::size_t premise = 0;
    };

    // A conjunction offers itself and, by conjunction elimination, what each of
    // its sides offers in turn.
    //
    // A disjunction offers only itself: neither side follows from it. Using one
    // is a case analysis.
    void reachable(const Entry& entry);

    // An implication available here offers its conclusion wherever its premise is
    // available too, by implication elimination: the postcondition of a verified
    // call or of a validation relating a Boolean result to a proposition, used with
    // the path's fact about that result (SPEC.md RUNTIMECHECK-006,
    // RUNTIMECHECK-011). The premise must be available exactly as stated; nothing
    // is searched for. Each implication is used at most once, so this terminates,
    // and the conclusions are offered after everything the premises offered.
    void chain();

    std::deque<kernel::Proposition> shifted_;
    std::vector<Entry> entries_;
};

} // namespace cppl::obligations::detail

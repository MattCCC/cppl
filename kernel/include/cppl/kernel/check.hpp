#pragma once

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"

#include <cstdint>
#include <expected>
#include <string>
#include <type_traits>
#include <utility>

namespace cppl::kernel {

enum class RejectionKind : std::uint8_t {
    MalformedProposition,   // the goal itself is not a well-formed proposition
    MalformedProofTerm,     // the evidence is structurally invalid
    ProofShapeMismatch,     // the rule applied does not introduce this goal
    NotDefinitionallyEqual, // reflexivity was offered for terms that differ
    CoreFailure,            // typing, depth or budget failure while checking
};

std::string describe(RejectionKind kind);

struct Rejection {
    RejectionKind kind = RejectionKind::MalformedProofTerm;
    std::string detail;
};

class Acceptance;
class Context;

// The single entry point that can establish a proposition.
[[nodiscard]] std::expected<Acceptance, Rejection> check(const Context& context, const Proposition& proposition,
                                                         const ProofTerm& proof, const CoreLimits& limits);

// An object whose proof capability was moved away cannot publish a claim.
struct InvalidAcceptanceAccess {};

// Evidence that the kernel accepted a specific proposition.
//
// Acceptance cannot be constructed anywhere else: check() is its only friend.
// Every layer above the kernel that reports PROVEN must hold one of these and
// must compare the proposition it carries against the obligation it claims to
// have discharged, so an acceptance obtained for one goal cannot be presented
// for another (TRUST.md, AGENTS.md 5).
class Acceptance {
  public:
    Acceptance(const Acceptance&) = default;

    // Copy into a temporary before modifying a published capability. In-place
    // assignment of recursive variant fields can throw after changing only
    // part of a proposition, which must never create a new accepted claim.
    Acceptance& operator=(const Acceptance& other) {
        if (this != &other) {
            auto replacement = other.proposition_;
            proposition_ = std::move(replacement);
            revision_ = other.revision_;
            valid_ = other.valid_;
        }
        return *this;
    }

    // Transfer the capability without a second deep copy. A moved-from
    // Acceptance is empty, not evidence for a moved-from proposition.
    Acceptance(Acceptance&& other) noexcept
        : proposition_(std::move(other.proposition_)),
          revision_(std::move(other.revision_)),
          valid_(other.valid_) {
        other.invalidate();
    }
    Acceptance& operator=(Acceptance&& other) noexcept {
        if (this != &other) {
            proposition_ = std::move(other.proposition_);
            revision_ = std::move(other.revision_);
            valid_ = other.valid_;
            other.invalidate();
        }
        return *this;
    }

    [[nodiscard]] bool has_proposition() const noexcept {
        return valid_;
    }
    // A proposition checked under one definition revision is not evidence
    // under another, even if its syntactic DefIds and goal are identical.
    [[nodiscard]] bool matches_context(const Context& context) const noexcept {
        return valid_ && revision_ == context.revision_;
    }
    [[nodiscard]] const Proposition& proposition() const {
        if (!valid_)
            throw InvalidAcceptanceAccess{};
        return proposition_;
    }

  private:
    explicit Acceptance(const Context& context, Proposition proposition)
        : proposition_(std::move(proposition)),
          revision_(context.revision_) {}

    friend std::expected<Acceptance, Rejection> check(const Context&, const Proposition&, const ProofTerm&,
                                                      const CoreLimits&);

    // The commit and transfer paths must stay nonthrowing on every supported
    // standard library. If a new payload changes that, the build must fail.
    static_assert(std::is_nothrow_move_constructible_v<Proposition>);
    static_assert(std::is_nothrow_move_assignable_v<Proposition>);
    static_assert(std::is_nothrow_destructible_v<Proposition>);
    static_assert(noexcept(Proposition{Falsity{}}));

    void invalidate() noexcept {
        valid_ = false;
        revision_.reset();
        // Replace the moved-from payload with an inert, well-formed value.
        // Falsity is never exposed by proposition() when the handle is empty.
        proposition_ = Proposition{Falsity{}};
    }

    Proposition proposition_;
    Context::Revision revision_;
    bool valid_ = true;
};

using CheckResult = std::expected<Acceptance, Rejection>;

} // namespace cppl::kernel

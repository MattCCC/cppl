#pragma once

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/vir/ids.hpp"

#include <cstdint>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace cppl::obligations {

// The verification statuses of SPEC.md 38. They are distinct states and are
// never collapsed into one generic "verified" result.
enum class Status : std::uint8_t {
    Proven,
    Trusted,
    RuntimeChecked,
    Unsafe,
    Unverified,
    Unresolved,
};

std::string describe(Status status);

// SPEC: TRUSTED-001, TRUSTED-004, TRUSTED-005. A declaration has one
// authority. A proof, a path claim or a failed attempt cannot supply it.
[[nodiscard]] std::optional<vir::LawId> explicit_assumption(const Obligation& declaration) noexcept;

// Both early checks of written proofs and ordinary obligation checks
// report the goal they actually checked, including the offered premises.
[[nodiscard]] diagnostics::ProofFailure rejected_goal(const Program& program, const ObligationId& id,
                                                      std::string origin, const std::string& subject,
                                                      const kernel::Proposition& goal,
                                                      const std::vector<std::string>& names,
                                                      const std::vector<TrustedPremise>& premises,
                                                      const std::string& reason);

// Why values the claim of `obligation` reads hold nothing stated before unsafe
// code ran that may have written them, each reason once: those the claim itself
// names or, where it names none, those a fact it rests on relates to what it
// names. For a diagnostic of a claim that is not proven (SPEC.md VERIFIED-042).
[[nodiscard]] std::vector<std::string> lost_facts(const Obligation& obligation);

// The outcome of one obligation.
//
// `Proven` cannot be constructed without a kernel Acceptance, and the
// acceptance must carry exactly the proposition of the obligation being
// discharged. There is no other path to this status: no frontend, elaborator,
// solver adapter, diagnostic or test can produce one (AGENTS.md 5).
//
// Evidence that rests on trusted laws is accepted for the obligation's goal
// supposed under them, and the verdict keeps them: the claim is PROVEN relative
// to those premises and to nothing else (SPEC.md STATUS-002, TRUSTED-002). An
// acceptance for the goal under any other premises establishes nothing.
class Verdict {
  public:
    Verdict(const Verdict&) = default;
    Verdict& operator=(const Verdict& other) {
        if (this != &other) {
            Verdict replacement(other);
            *this = std::move(replacement);
        }
        return *this;
    }
    // A moved-from relative verdict must not remain PROVEN with fewer premises.
    Verdict(Verdict&& other) noexcept
        : status_(std::exchange(other.status_, Status::Unresolved)),
          reason_(std::move(other.reason_)),
          premises_(std::move(other.premises_)) {
        other.reason_.clear();
        other.premises_.clear();
    }
    Verdict& operator=(Verdict&& other) noexcept {
        if (this != &other) {
            status_ = std::exchange(other.status_, Status::Unresolved);
            reason_ = std::move(other.reason_);
            premises_ = std::move(other.premises_);
            other.reason_.clear();
            other.premises_.clear();
        }
        return *this;
    }
    [[nodiscard]] static Verdict proven(const kernel::Context& context, const kernel::Acceptance& acceptance,
                                        const Obligation& obligation, std::vector<TrustedPremise> premises = {});

    // An assumption the author stated explicitly (SPEC.md 27). This is not a
    // weaker kind of proof: nothing was proved, and the trust report names every
    // one of these. It exists so that a gap CPPL cannot close is recorded where
    // it can be audited, instead of being closed silently.
    [[nodiscard]] static Verdict trusted(const Obligation& declaration);

    [[nodiscard]] static Verdict unresolved(std::string reason);

    [[nodiscard]] Status status() const noexcept {
        return status_;
    }
    [[nodiscard]] const std::string& reason() const noexcept {
        return reason_;
    }
    [[nodiscard]] bool is_proven() const noexcept {
        return status_ == Status::Proven;
    }
    [[nodiscard]] bool is_trusted() const noexcept {
        return status_ == Status::Trusted;
    }

    // The trusted laws a proven claim rests on. Empty for any other status, and
    // for a claim proven outright.
    [[nodiscard]] const std::vector<TrustedPremise>& premises() const noexcept {
        return premises_;
    }

  private:
    Verdict(Status status, std::string reason, std::vector<TrustedPremise> premises = {})
        : status_(status),
          reason_(std::move(reason)),
          premises_(std::move(premises)) {}

    Status status_ = Status::Unresolved;
    std::string reason_;
    std::vector<TrustedPremise> premises_;
};

struct ObligationResult {
    Obligation obligation;
    Verdict verdict;
    std::string strategy; // what produced the evidence, for reporting only
    // Values at which the goal of an obligation that is not proven is false,
    // in words, when a search found them; empty otherwise. A diagnostic aid,
    // for reporting only: nothing reads it back, and it changes no verdict
    // (SPEC.md CEX-001, CEX-002).
    std::string counterexample = {};
    std::optional<diagnostics::CounterexampleSearch> search = std::nullopt;
};

} // namespace cppl::obligations

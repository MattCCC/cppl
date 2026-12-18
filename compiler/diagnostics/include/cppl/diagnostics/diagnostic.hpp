#pragma once

#include "cppl/source/location.hpp"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace cppl::diagnostics {

enum class Severity : std::uint8_t {
    Note,
    Warning,
    Error,
};

// What kind of failure this is. Categories are structured data: policy,
// tooling and reports consume the category, never the rendered wording
// (ARCHITECTURE.md 74, 75).
enum class Category : std::uint8_t {
    CpplSyntax,           // malformed C++L construct
    CppSemantic,          // Clang rejected the C++
    Elaboration,          // the construct could not be given formal meaning
    UnsupportedSemantics, // well-formed, but outside the modeled fragment
    ProofFailure,         // an obligation was not discharged
    KernelRejection,      // the kernel refused the evidence offered
    // A contract of another translation unit is not available: no verification
    // interface records it, or the one that does is not usable here. Distinct
    // from ProofFailure, because the fix is to the build rather than to a
    // proof (SPEC.md TUBOUND-003, TUBOUND-005).
    VerificationInterface,
    Policy, // the build policy refuses the result
    Style,  // canonical formatting is violated; never blocks a build
    // A contract is proven for partial correctness only: it holds if the
    // function returns, and nothing shows that it does (SPEC.md CORRECT-001 to
    // CORRECT-003). Nothing failed, so it is neither a ProofFailure nor any
    // other refusal; like Style, it never blocks a build.
    PartialCorrectness,
    Internal, // the compiler failed; never a verification result
};

std::string describe(Category category);
std::string describe(Severity severity);

struct Note {
    std::string message;
    source::SourceLocation location;
};

// Diagnostic data only. Keep values as strings so neither a 64-bit
// integer nor an IEEE encoding passes through a JSON double.
struct Assignment {
    std::string name;
    std::string type;
    std::string value;
};

struct GoalBinder {
    std::string name;
    std::string type;
};

// SPEC: CEX-001, CEX-002. A bounded search can have no result. A
// counterexample of a closed goal can have no assignments. Keep both
// distinct from the absence of a search.
struct CounterexampleSearch {
    std::optional<std::vector<Assignment>> assignments = std::nullopt;
    bool closed_collections = false;
};

struct ProofFailure {
    std::string obligation;
    std::string status;
    std::string goal;
    std::string reason;
    std::string obligation_digest;
    std::string origin;
    std::string subject;
    std::vector<GoalBinder> binders;
    std::vector<std::string> assumptions;
    std::string to_prove;
    std::vector<std::string> offered_trusted_laws;
    std::optional<CounterexampleSearch> search = std::nullopt;
};

struct Diagnostic {
    Severity severity = Severity::Error;
    Category category = Category::Internal;
    std::string message;
    source::SourceLocation location;
    std::vector<Note> notes;
    std::optional<ProofFailure> proof = std::nullopt;
};

class Engine {
  public:
    void report(Diagnostic diagnostic);

    [[nodiscard]] const std::vector<Diagnostic>& diagnostics() const noexcept {
        return diagnostics_;
    }

    [[nodiscard]] bool has_errors() const noexcept {
        return errors_ != 0;
    }
    [[nodiscard]] std::size_t error_count() const noexcept {
        return errors_;
    }

  private:
    std::vector<Diagnostic> diagnostics_;
    std::size_t errors_ = 0;
};

std::string render(const Diagnostic& diagnostic);

} // namespace cppl::diagnostics

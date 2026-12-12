#pragma once

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/frontend/projection.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"

#include <cstddef>
#include <string_view>
#include <vector>

namespace cppl::erasure {

struct Report {
    std::size_t erased_spans = 0;
    std::size_t erased_bytes = 0;

    // Runtime-bearing declarations, and the bytes of canonical C++ they lowered
    // to (TRUST.md 29).
    std::size_t lowered_spans = 0;
    std::size_t lowered_bytes = 0;

    // The checked properties. All six must hold for the runtime program to be
    // accepted for code generation.
    bool only_deletions = false;      // outside a lowering, no byte was added or altered
    bool spans_erased = false;        // every proof-only span is blank, keeping only its newlines and directives
    bool directives_kept = false;     // every directive line inside a proof-only span is kept byte for byte
    bool lines_preserved = false;     // every line of the remaining program is where it was
    bool columns_preserved = false;   // what follows a lowering on its line is at the column it was
    bool lowerings_canonical = false; // each lowering is exactly what its declaration means

    [[nodiscard]] bool preserved() const noexcept {
        return only_deletions && spans_erased && directives_kept && lines_preserved && columns_preserved &&
               lowerings_canonical;
    }
};

struct Erased {
    std::string_view runtime;
    Report report;
};

// The proof-only spans of `syntax`, which erasure blanks: each Law, proof and
// ghost declaration whole, each `pure`, `unsafe` and `verified` marker, each
// contract and loop clause, and each claim that a path cannot occur outside a
// case split (SPEC.md ERASE-002, ERASE-003, ERASE-011, ERASE-016). A
// runtime-bearing declaration, which is lowered rather than blanked, is not
// among them. A unit's erasure and a shared header's (SPEC.md TU-005) erase
// exactly these.
[[nodiscard]] std::vector<source::ByteSpan> proof_only_spans(const frontend::Syntax& syntax);

// Selects the runtime program and checks that erasure did what it claims.
//
// The property checked here is stronger than "the formal syntax is gone". C++L
// syntax falls into two classes (TRUST.md 29):
//
//   - proof-only syntax is blanked, so no byte is added or altered, and none of
//     it is left behind;
//   - a runtime-bearing declaration is replaced by the canonical C++ it means,
//     which this function recomputes from the declaration itself rather than
//     taking the projector's word for it.
//
// Every line stays where it was in both cases. That is what makes erasure unable
// to alter runtime behaviour, and unable to introduce a construct the target
// standard does not have (TRUST.md 29, COMPATIBILITY.md).
[[nodiscard]] Erased erase(const frontend::TokenStream& stream, const frontend::Syntax& syntax,
                           const frontend::Projection& projection, diagnostics::Engine& engine);

} // namespace cppl::erasure

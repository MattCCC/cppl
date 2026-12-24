#pragma once

#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"

#include <string>
#include <vector>

namespace cppl::frontend {

// The first loop of a function whose definition the text holds that states no
// 'decreases', so that the function's contract is partial (SPEC.md CORRECT-002).
struct UnmeasuredLoop {
    std::string function_name;
    source::ByteSpan contract;   // the `verified` of the declaration that states the contract
    source::ByteSpan definition; // the function's name in its definition
    source::ByteSpan keyword;    // the `while`, `for` or `do`
    source::SourceLocation location;
};

// One for each function declared verified that has such a loop, read from the
// text alone: for what is written from a text that no analysis is made of, the
// erased form of a header. Two loops are not among them: one in an unsafe block,
// whose author answers for how it ends, and a range-based one, whose measure is
// generated (LOOP-006).
//
// A definition written apart from its verified declaration is found by its name.
// An overload, or a function of another namespace, may have that name too: only
// Clang could tell, so its loops are listed as well.
[[nodiscard]] std::vector<UnmeasuredLoop> unmeasured_loops(const TokenStream& stream, const Syntax& syntax);

} // namespace cppl::frontend

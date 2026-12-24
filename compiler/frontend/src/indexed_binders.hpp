#pragma once

#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"
#include "formal_projection.hpp"

#include <cstddef>
#include <optional>
#include <span>
#include <string>
#include <utility>
#include <vector>

// The types an index selects from a refinement family, as a binder, a result
// type or an equality writes them.
namespace cppl::frontend::detail {

struct CollectionArgument {
    source::ByteSpan span;
    std::string replacement;
};

std::vector<CollectionArgument> collection_arguments(const TokenStream& stream, source::ByteSpan written,
                                                     const FormulaContext& context);

// A dependent scalar binder has an ordinary, index-independent carrier and a
// predicate applied at proof terms. Keep the source family lookup visible to
// Clang through a marker of its written alias, but never substitute the marker's
// zero indices into the proposition. The marker is proof-only and is used only
// to resolve the alias declaration. The following probe call carries the actual
// index expressions, with their ordinary lexical lookup and conversions.
struct IndexedBinder {
    std::string carrier;
    std::string name;
    std::string marker_type;
    std::string predicate_probe;
    std::string probe_name;
    std::string arguments;
    std::string runtime_carrier;
};

// A template argument containing a comparison/shift must be parenthesized in
// this initial slice. Reject unbalanced angle tokens rather than guessing which
// comma belongs to a template and which separates quantifier parameters.
// A token of a default argument, where the list has any, is part of none.
std::optional<std::vector<std::pair<std::size_t, std::size_t>>> binder_groups(
    const std::vector<Token>& tokens, std::size_t first, std::size_t last,
    std::span<const source::ByteSpan> defaults = {});

// The application whose tokens are `[first, closing]`, its `>` at `closing`, as
// the type of the value named `name_of_value`; nothing for any other type, nor
// for one whose indices are fewer or more than the family declares.
std::optional<IndexedBinder> indexed_type(const TokenStream& stream, std::size_t first, std::size_t closing,
                                          std::string name_of_value, const FormulaContext& context);

// The application followed by the name it declares, in `[first, last)`.
std::optional<IndexedBinder> indexed_binder(const TokenStream& stream, std::size_t first, std::size_t last,
                                            const FormulaContext& context);

} // namespace cppl::frontend::detail

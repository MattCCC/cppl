#pragma once

#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/projection.hpp"

#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::frontend::detail {

struct FormulaProjection {
    source::ProjectionShape shape;
    std::string expression;
    std::optional<std::string> failure;
};

// Where a proposition stands. Only a contract clause of a unit compiled in the
// memory safety profile reads the resource specification intrinsics
// (SPEC.md MEM-025); everywhere else their names are ordinary C++.
struct FormulaContext {
    bool intrinsics = false;
    // These are the declarations of the current projected unit, in source
    // order. Candidate selection is syntactic; Clang must confirm identity.
    const Syntax* syntax = nullptr;
    std::string_view generated_prefix = {};
    std::string_view unit_key = {};
};

std::string line_directive(std::uint32_t line, std::string_view file);
// Whether an indexed family's carrier has an index-independent type-id that
// the analysis projection can bind at the family declaration site.
bool symbolic_carrier(const TokenStream& stream, const RefinementType& family);

struct DependentParameterProjection {
    source::ByteSpan type_span;
    source::SourceLocation location;
    std::string carrier;
    FormulaProjection membership;
    std::string runtime_carrier;
};
// Compute proof-only replacements from the original parameter tokens. No
// generated predicate can be accepted without resolving its alias in Clang.
std::vector<DependentParameterProjection> dependent_parameters(const TokenStream& stream, source::ByteSpan parameters,
                                                               FormulaContext context, bool executable = false);
std::optional<DependentParameterProjection> dependent_result(const TokenStream& stream,
                                                             const VerifiedFunction& function, FormulaContext context);
bool contains_formal_syntax(const TokenStream& stream, source::ByteSpan expression, FormulaContext context = {});
FormulaProjection project_formula(const TokenStream& stream, source::ByteSpan expression, FormulaContext context = {});

} // namespace cppl::frontend::detail

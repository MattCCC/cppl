#pragma once

#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/projection.hpp"
#include "template_headers.hpp"

#include <cstddef>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::frontend::detail {

struct FormulaProjection {
    source::ProjectionShape shape;
    std::string expression;
    std::optional<std::string> failure;
    // The index in the token stream of the token a failure is about, when it
    // is about one; otherwise the diagnostic names the proposition's start.
    std::optional<std::size_t> failure_token = std::nullopt;
    // The failure breaks a grammar rule of the proposition (a malformed C++L
    // construct), not the modeled fragment.
    bool malformed = false;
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

// The indices a refinement type declares, none where it is no family.
std::vector<templates::Parameter> index_parameters(const TokenStream& stream, const RefinementType& refinement);

// Whether an indexed family's carrier has an index-independent type-id that
// the analysis projection can bind at the family declaration site.
bool symbolic_carrier(const TokenStream& stream, const RefinementType& family);

// The token of an indexed family's base type that names one of its indices,
// the first one, or nothing when the carrier is the same for every index.
std::optional<std::size_t> carrier_index(const TokenStream& stream, const RefinementType& family);

// The default arguments of a parameter list, each from its `=` to its last
// token, and the `=` of the first one whose end only lookup decides.
struct DefaultArguments {
    std::vector<source::ByteSpan> spans;
    std::optional<source::SourceLocation> ambiguous;
};
DefaultArguments default_arguments(const TokenStream& stream, source::ByteSpan parameters);

struct DependentParameterProjection {
    source::ByteSpan type_span;
    source::ByteSpan name_span; // the parameter's own name, empty for a result
    source::SourceLocation location;
    std::string carrier;
    FormulaProjection membership;
    std::string runtime_carrier;
};
// The name a membership probe gives the value whose type it states. A name an
// index spells is looked up where the type is written, before the parameter's
// own name is declared (C++ [basic.scope.pdecl], SPEC.md DEP-006), so the probe
// declares no name the program could have written.
std::string bound_value_name(const FormulaContext& context);
// Compute proof-only replacements from the original parameter tokens. No
// generated predicate can be accepted without resolving its alias in Clang.
std::vector<DependentParameterProjection> dependent_parameters(const TokenStream& stream, source::ByteSpan parameters,
                                                               FormulaContext context, bool executable = false);
std::optional<DependentParameterProjection> dependent_result(const TokenStream& stream,
                                                             const VerifiedFunction& function, FormulaContext context);
bool contains_formal_syntax(const TokenStream& stream, source::ByteSpan expression, FormulaContext context = {});
FormulaProjection project_formula(const TokenStream& stream, source::ByteSpan expression, FormulaContext context = {});

} // namespace cppl::frontend::detail

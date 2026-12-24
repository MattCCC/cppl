#pragma once
#include "cppl/artifact/evidence.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/location.hpp"
#include "math_schema.hpp"

#include <cstddef>
#include <string_view>
#include <vector>

namespace cppl::driver::math {
struct Encode;
struct TypedLaws;

// SPEC: SCHEMA-086, SCHEMA-087 (RFC 0064). Quotients in typed Law units.
// Whether a declaration of a unit is a quotient the scalar certificate of
// SCHEMA-012 does not state, a definition or lift over such a quotient, or a
// Law that mentions one of them.
[[nodiscard]] bool typed_quotient_unit(const TypedLaws& laws, const Node& n);
[[nodiscard]] bool typed_quotient(const TypedLaws& laws, std::string_view name);
// Refuses the type of a `let` (SCHEMA-078) that is a quotient or names one: a
// term of a proof is a carrier value.
void refuse_quotient_type(const TypedLaws& laws, const Node& type);
// Checks the declaration and proves the equivalence Laws of a quotient (QR2)
// or the independence Laws of a lift (QR4), each by the earlier Law that has
// its statement (SCHEMA-096) or by the automation, or checks a Law.
void add_typed_quotient_unit(TypedLaws& laws, std::size_t index, const frontend::TokenStream& stream, const Node& n,
                             const frontend::ProofDeclaration* proof, source::SourceLocation& location,
                             source::ByteSpan& span, std::vector<obligations::Obligation>& obligations);
// The type `(quot k)` of a quotient, its declaration placed in the block.
[[nodiscard]] artifact::SchemaNode quotient_type(Encode& encoder, const Node& name);
} // namespace cppl::driver::math

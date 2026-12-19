#pragma once

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <cstdint>
#include <expected>
#include <optional>
#include <span>
#include <vector>

namespace cppl::kernel {

// RFC 0040. A family binds its indices in order and the fixed carrier
// last. Its instance is still open in exactly one additional binder, self.
// The caller retains nominal declaration identity and index definedness.
struct AppliedFamily {
    Type carrier;
    Proposition membership;
};

[[nodiscard]] std::expected<AppliedFamily, CoreError> apply_family(const Context& context, std::span<const Type> locals,
                                                                   std::span<const Type> parameters,
                                                                   const Proposition& body,
                                                                   std::span<const Term> indices);

// Check every index and self against the declared telescope, including
// arguments erased by specialization. Locals are outermost first.
[[nodiscard]] std::expected<Proposition, CoreError> expand_membership(const Context& context,
                                                                      std::span<const Type> locals,
                                                                      std::span<const Type> parameters,
                                                                      const Proposition& body,
                                                                      std::span<const Term> arguments);

namespace lowering {
// When enclosing binders are still being built, retain type checks for
// all open actuals in the proposed member. Index requirements are separate
// because a collection must satisfy them even when it contains no keys.
struct OpenMembership {
    Proposition member;
    std::optional<Proposition> domain;
};
[[nodiscard]] std::expected<OpenMembership, CoreError> open_membership(
    const Context& context, std::span<const Type> parameters, const Proposition& body, std::span<const Term> arguments,
    const std::optional<Proposition>& domain = std::nullopt);
} // namespace lowering

// Primitive recursion on a natural rank. base is under parameters alone.
// step is under parameters, predecessor : @Z, previous : result. There
// is no way to supply a recursive call at an unchecked rank.
struct RecursiveDefinition {
    std::vector<Type> parameters;
    Type result;
    Term base;
    Term step;
};

inline constexpr std::uint32_t kMaxExpandedRank = 128;

// Reserve first for the step, then one id per rank from zero through rank.
// Returns the definition at rank, or leaves the entire context unchanged.
[[nodiscard]] std::expected<DefId, CoreError> define_recursive(Context& context, DefId first,
                                                               const RecursiveDefinition& definition, Wide rank);

} // namespace cppl::kernel

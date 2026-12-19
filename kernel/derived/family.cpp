// SPEC: DEP-001 DEP-003 DEP-006 DEP-007 DEP-009. The carrier is fixed.
// The caller resolves the declaration and establishes index definedness.
#include "cppl/kernel/box.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/derived.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "structure.hpp"

#include <bitset>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <ranges>
#include <span>
#include <type_traits>
#include <utility>
#include <variant>

namespace cppl::kernel {
namespace {

// Bound both the input trees and the amount copied during substitution.
// An actual can occur at most once per node of the original predicate.
// All actuals are from the outer scope, so a later substitution can never
// substitute inside an earlier actual.
constexpr std::size_t kMaxNodes = 1U << 20;
constexpr unsigned kMaxDepth = 256;
constexpr std::size_t kMaxParameters = 33;

bool charge(const Proposition& proposition, std::size_t& remaining, unsigned depth) {
    if (depth > kMaxDepth || remaining == 0)
        return false;
    --remaining;
    return std::visit(
        [&](const auto& node) {
            using Node = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<Node, Eq>)
                return structure::charge(node.type, remaining) &&
                       structure::charge(node.lhs, remaining, depth + 1, kMaxDepth) &&
                       structure::charge(node.rhs, remaining, depth + 1, kMaxDepth);
            else if constexpr (std::is_same_v<Node, Forall> || std::is_same_v<Node, Exists>)
                return structure::charge(node.binder, remaining) && charge(*node.body, remaining, depth + 1);
            else if constexpr (std::is_same_v<Node, Implies>)
                return charge(*node.premise, remaining, depth + 1) && charge(*node.conclusion, remaining, depth + 1);
            else if constexpr (std::is_same_v<Node, And> || std::is_same_v<Node, Or>)
                return charge(*node.left, remaining, depth + 1) && charge(*node.right, remaining, depth + 1);
            else {
                static_assert(std::is_same_v<Node, Falsity>);
                return true;
            }
        },
        proposition.node);
}

// The equality annotation fixes both operand types. Calls, projections
// and non-converting integer primitives also fix each argument type.
// For polymorphic positions (e.g. Convert) conservatively keep a separate
// typed reflexivity. Traverse only after the input depth and size checks.
using Slots = std::bitset<kMaxParameters>;
void constrained(const Term& term, std::size_t depth, Slots& slots) {
    std::visit(
        [&](const auto& node) {
            using N = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<N, Var>) {
                if (node.index.value >= depth && node.index.value - depth < slots.size())
                    slots.set(node.index.value - depth);
            } else if constexpr (std::is_same_v<N, Call> || std::is_same_v<N, Projection> || std::is_same_v<N, Prim>) {
                if constexpr (std::is_same_v<N, Prim>)
                    if (node.op == PrimOp::Convert)
                        return;
                for (const auto& child : node.arguments)
                    constrained(child, depth, slots);
            }
        },
        term.node);
}
void constrained(const Proposition& p, std::size_t depth, Slots& slots) {
    std::visit(
        [&](const auto& node) {
            using N = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<N, Eq>) {
                constrained(node.lhs, depth, slots);
                constrained(node.rhs, depth, slots);
            } else if constexpr (std::is_same_v<N, Forall> || std::is_same_v<N, Exists>)
                constrained(*node.body, depth + 1, slots);
            else if constexpr (std::is_same_v<N, Implies>) {
                constrained(*node.premise, depth, slots);
                constrained(*node.conclusion, depth, slots);
            } else if constexpr (std::is_same_v<N, And> || std::is_same_v<N, Or>) {
                constrained(*node.left, depth, slots);
                constrained(*node.right, depth, slots);
            }
        },
        p.node);
}

enum class Scope : std::uint8_t { Checked, OpenMember, OpenDomain };

std::unexpected<CoreError> too_large() {
    return std::unexpected(
        CoreError{CoreErrorKind::DepthLimitExceeded, "family expansion exceeds its structural budget"});
}

std::expected<Proposition, CoreError> expand(const Context& context, std::span<const Type> locals, Scope scope,
                                             std::span<const Type> parameters, const Proposition& body,
                                             std::span<const Term> arguments) {
    try {
        std::size_t remaining = kMaxNodes;
        if (!charge(body, remaining, 0))
            return too_large();
        const auto nodes = kMaxNodes - remaining;
        remaining = kMaxNodes / nodes;
        for (const auto& actual : arguments)
            if (!structure::charge(actual, remaining, 0, kMaxDepth))
                return too_large();

        // Bound cumulative work independently of the single-output limit.
        // Each pass can copy the body plus every inserted actual at each
        // variable occurrence. Include closure, identity and carrier copies.
        auto work = std::size_t{1} << 23;
        if (!structure::signature(locals, work))
            return too_large();
        for (unsigned i = 0; i < 6; ++i)
            if (!structure::signature(parameters, work) || !structure::debit(nodes, work))
                return too_large();
        std::size_t total = 0;
        for (const auto& argument : arguments) {
            auto available = work;
            if (!structure::charge(argument, available, 0, kMaxDepth) || total > work ||
                work - available > work - total)
                return too_large();
            total += work - available;
            if (total + 1 > work / nodes)
                return too_large();
            work -= nodes * (total + 1);
        }
        for (const auto& local : locals)
            if (!is_supported(local))
                return std::unexpected(CoreError{CoreErrorKind::MalformedType, "unsupported family local"});
        Slots deferred;
        for (std::size_t i = 0; i < arguments.size(); ++i) {
            const auto actual = type_of(context, locals, arguments[i]);
            if (!actual) {
                if (scope != Scope::Checked && actual.error().kind == CoreErrorKind::VariableOutOfScope) {
                    deferred.set(parameters.size() - 1 - i);
                    continue;
                }
                return std::unexpected(actual.error());
            }
            if (*actual != parameters[i])
                return std::unexpected(
                    CoreError{CoreErrorKind::TypeMismatch, "argument type does not match family binder"});
        }

        // Form the type in its own scope before substituting. A malformed
        // free variable could otherwise become bound by the caller. Checking
        // P -> P certifies only formation, even when P is False.
        auto closed = body;
        for (const auto& binder : std::views::reverse(parameters)) {
            if (!is_supported(binder))
                return std::unexpected(CoreError{CoreErrorKind::MalformedType, "unsupported family binder"});
            closed = Proposition::for_all(binder, std::move(closed));
        }
        const auto identity = ProofTerm::implication_introduction(closed, ProofTerm::hypothesis(HypothesisIndex{0}));
        if (const auto formed = check(context, Proposition::implication(closed, closed), identity, {}); !formed)
            return std::unexpected(CoreError{CoreErrorKind::MalformedType, formed.error().detail});

        auto instance = body;
        auto depth = static_cast<std::uint32_t>(parameters.size());
        for (const auto& argument : arguments) {
            --depth;
            instance = instantiate(instance, argument, depth);
        }
        if (scope == Scope::OpenMember && deferred.any()) {
            Slots fixed;
            constrained(body, 0, fixed);
            deferred &= ~fixed;
            for (std::size_t i = 0; i < arguments.size(); ++i) {
                if (!deferred.test(parameters.size() - 1 - i))
                    continue;
                if (!structure::debit(2, work) || !structure::charge(parameters[i], work) ||
                    !structure::charge(arguments[i], work, 0, kMaxDepth) ||
                    !structure::charge(arguments[i], work, 0, kMaxDepth))
                    return too_large();
                instance = Proposition::conjunction(std::move(instance),
                                                    Proposition::equality(parameters[i], arguments[i], arguments[i]));
            }
        }
        return instance;
    } catch (const SubstitutionOverflow&) {
        return too_large();
    } catch (const InvalidBoxAccess&) {
        return std::unexpected(CoreError{CoreErrorKind::MalformedType, "empty family predicate component"});
    }
}

} // namespace

std::expected<AppliedFamily, CoreError> apply_family(const Context& context, std::span<const Type> locals,
                                                     std::span<const Type> parameters, const Proposition& body,
                                                     std::span<const Term> indices) {
    if (parameters.empty() || parameters.size() > kMaxParameters || indices.size() != parameters.size() - 1)
        return std::unexpected(CoreError{CoreErrorKind::ArityMismatch, "family index count does not match"});
    auto result = expand(context, locals, Scope::Checked, parameters, body, indices);
    if (!result)
        return std::unexpected(result.error());
    return AppliedFamily{parameters.back(), std::move(*result)};
}

std::expected<Proposition, CoreError> expand_membership(const Context& context, std::span<const Type> locals,
                                                        std::span<const Type> parameters, const Proposition& body,
                                                        std::span<const Term> arguments) {
    if (parameters.empty() || parameters.size() > kMaxParameters || arguments.size() != parameters.size())
        return std::unexpected(
            CoreError{CoreErrorKind::ArityMismatch, "family membership argument count does not match"});
    return expand(context, locals, Scope::Checked, parameters, body, arguments);
}

std::expected<lowering::OpenMembership, CoreError> lowering::open_membership(const Context& context,
                                                                             std::span<const Type> parameters,
                                                                             const Proposition& body,
                                                                             std::span<const Term> arguments,
                                                                             const std::optional<Proposition>& domain) {
    if (parameters.empty() || parameters.size() > kMaxParameters || parameters.size() != arguments.size())
        return std::unexpected(CoreError{CoreErrorKind::ArityMismatch, "open family argument count does not match"});
    auto member = expand(context, {}, Scope::OpenMember, parameters, body, arguments);
    if (!member)
        return std::unexpected(member.error());
    OpenMembership result{std::move(*member), std::nullopt};
    if (domain) {
        auto condition = expand(context, {}, Scope::OpenDomain, parameters, *domain, arguments);
        if (!condition)
            return std::unexpected(condition.error());
        result.domain = std::move(*condition);
    }
    return result;
}

} // namespace cppl::kernel

#include "cppl/kernel/linear.hpp"

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/linear_arithmetic.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/types.hpp"

#include <cstdint>
#include <expected>
#include <limits>
#include <span>
#include <string>
#include <variant>

namespace cppl::kernel {

namespace detail {

[[nodiscard]] bool add(Wide& into, Wide value) {
    return !__builtin_add_overflow(into, value, &into);
}

[[nodiscard]] bool multiply(Wide lhs, Wide rhs, Wide& out) {
    return !__builtin_mul_overflow(lhs, rhs, &out);
}

} // namespace detail

} // namespace cppl::kernel

#include "cppl/kernel/linear_builder.hpp"

namespace cppl::kernel {

std::expected<ArithmeticSystem, CoreError> arithmetic_system(const Context& context, std::span<const Proposition> facts,
                                                             const Proposition& goal, const CoreLimits& limits,
                                                             std::span<const Type> locals) try {
    if (facts.size() > limits.max_arithmetic_facts) {
        return fail("an arithmetic step uses more than " + std::to_string(limits.max_arithmetic_facts) + " facts");
    }
    if (limits.max_term_depth == std::numeric_limits<std::uint32_t>::max()) {
        return fail("depth limit leaves no room for a checked successor");
    }
    for (const Proposition& fact : facts) {
        if (auto admitted = admit_arithmetic_equality(context, locals, fact, limits); !admitted) {
            return std::unexpected(admitted.error());
        }
    }
    if (!std::holds_alternative<Falsity>(goal.node)) {
        if (auto admitted = admit_arithmetic_equality(context, locals, goal, limits); !admitted) {
            return std::unexpected(admitted.error());
        }
    }
    Builder builder(context, locals, limits);
    for (const Proposition& fact : facts) {
        if (auto added = builder.fact(fact); !added) {
            return std::unexpected(added.error());
        }
    }
    if (auto negated = builder.refuted(goal); !negated) {
        return std::unexpected(negated.error());
    }
    return builder.take();
} catch (const std::bad_variant_access&) {
    return fail("invalid variant in arithmetic input");
}

} // namespace cppl::kernel

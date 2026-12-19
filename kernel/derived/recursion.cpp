#include "cppl/kernel/context.hpp"
#include "cppl/kernel/derived.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <cstddef>
#include <cstdint>
#include <expected>
#include <limits>
#include <utility>
#include <vector>

namespace cppl::kernel {

// SPEC: TERMINATION-001 TERMINATION-002 TERMINATION-007
std::expected<DefId, CoreError> define_recursive(Context& context, DefId first, const RecursiveDefinition& definition,
                                                 Wide rank) {
    if (rank < 0 || rank > kMaxExpandedRank)
        return std::unexpected(CoreError{CoreErrorKind::DepthLimitExceeded, "recursive rank outside expansion budget"});
    const auto count = static_cast<std::uint32_t>(rank);
    if (first.value > std::numeric_limits<std::uint32_t>::max() - count - 1)
        return std::unexpected(CoreError{CoreErrorKind::MalformedLiteral, "recursive definition ids would overflow"});
    if (definition.parameters.size() > 32)
        return std::unexpected(CoreError{CoreErrorKind::ArityMismatch, "too many recursive parameters"});

    // Check both equations in the original context. In particular the
    // base cannot smuggle in a call to the about-to-be-added step.
    const auto base = type_of(context, definition.parameters, definition.base);
    if (!base)
        return std::unexpected(base.error());
    auto parameters = definition.parameters;
    parameters.emplace_back(kMathInteger);
    parameters.push_back(definition.result);
    const auto step = type_of(context, parameters, definition.step);
    if (!step)
        return std::unexpected(step.error());
    if (*base != definition.result || *step != definition.result)
        return std::unexpected(CoreError{CoreErrorKind::TypeMismatch, "recursive equation has the wrong result type"});

    Context next(context);
    if (auto added = next.define({first, "step", std::move(parameters), definition.result, definition.step}); !added)
        return std::unexpected(added.error());
    DefId previous{first.value + 1};
    if (auto added = next.define({previous, "zero", definition.parameters, definition.result, definition.base}); !added)
        return std::unexpected(added.error());

    std::vector<Term> inputs;
    inputs.reserve(definition.parameters.size());
    for (std::size_t i = 0; i < definition.parameters.size(); ++i)
        inputs.push_back(Term::variable(parameter_reference(definition.parameters.size(), i)));
    for (std::uint32_t k = 0; k < count; ++k) {
        auto actuals = inputs;
        actuals.push_back(Term::literal(kMathInteger, k));
        actuals.push_back(Term::call(previous, inputs));
        const DefId current{previous.value + 1};
        if (auto added = next.define({current, "successor", definition.parameters, definition.result,
                                      Term::call(first, std::move(actuals))});
            !added)
            return std::unexpected(added.error());
        previous = current;
    }
    context = std::move(next);
    return previous;
}

} // namespace cppl::kernel

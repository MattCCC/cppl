#pragma once

// What a path of the second pass over a partial contract holds where it stands
// (coverage_partial.hpp): the values it bound and what it supposes of them.
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/vir/expr.hpp"
#include "definedness.hpp"
#include "lowering.hpp"

#include <algorithm>
#include <cstddef>
#include <optional>
#include <ranges>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations::detail::coverage_partial {

struct State {
    std::vector<kernel::Type> binders;
    std::vector<std::variant<kernel::Type, kernel::Proposition>> events;
    CallBindings calls;
    VersionBindings versions;
    OpaqueBindings opaque;
    std::vector<std::size_t> dependencies;
    // A characterized function's value at given arguments the path holds: a
    // call's result or an application's binder (SPEC.md SPECEXPR-006).
    struct Held {
        std::size_t callee;
        std::vector<kernel::Term> arguments; // over the first `depth` binders
        std::size_t binder;
        std::size_t depth;
    };
    std::vector<Held> held;
    bool unsafe = false;

    void fresh(const kernel::Type& type) {
        binders.push_back(type);
        events.emplace_back(type);
    }
    void suppose(kernel::Proposition p) {
        events.emplace_back(std::move(p));
    }
    void depend(std::size_t index) {
        if (std::ranges::find(dependencies, index) == dependencies.end())
            dependencies.push_back(index);
    }
    // Remove only propositions of calls that need not execute before the
    // operation `site`; preserve the order of every binder.
    using Posts = std::vector<std::pair<const vir::Expr*, std::size_t>>;
    [[nodiscard]] std::optional<State> entering(const DefinednessSite& site, const Posts& posts) const {
        State left = *this;
        for (const auto& [call, event] : std::views::reverse(posts)) {
            if (sequenced_before(site, *call))
                continue;
            if (event >= left.events.size() || !std::holds_alternative<kernel::Proposition>(left.events[event]))
                return std::nullopt;
            left.events.erase(left.events.begin() + static_cast<std::ptrdiff_t>(event));
        }
        return left;
    }
};

} // namespace cppl::obligations::detail::coverage_partial

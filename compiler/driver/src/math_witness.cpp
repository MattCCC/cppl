// SPEC: SCHEMA-004, SCHEMA-009, SCHEMA-026, SCHEMA-067.
// Propose closed calls only. Replay independently infers the full tree.
#include "cppl/artifact/evidence.hpp"
#include "math_typed.hpp"

#include <algorithm>
#include <cstddef>
#include <optional>
#include <utility>
#include <vector>

namespace cppl::driver::math {
namespace {
using N = artifact::SchemaNode;
struct Candidate {
    N type;
    N term;
};

struct Applications {
    std::size_t fuel{4096};
    std::vector<Candidate> values;

    // Charge every copy, including repeated uses of a previously built
    // tree. Substitution stops at the actual and never rewrites it again.
    std::optional<N> copy(const N& n, const std::vector<N>& actuals, std::size_t depth) {
        if (!fuel || depth > 24)
            return {};
        --fuel;
        if (n.tag == "local") {
            if (n.slot >= actuals.size())
                return {};
            return copy(actuals[n.slot], {}, depth);
        }
        N out{n.tag, n.slot};
        for (const auto& part : n.parts) {
            auto child = copy(part, actuals, depth + 1);
            if (!child)
                return {};
            out.parts.push_back(std::move(*child));
        }
        return out;
    }

    std::optional<Candidate> apply(const N& type, std::size_t slot) {
        N call{"call", slot};
        for (const auto& part : type.parts) {
            auto expected = copy(part, call.parts, 0);
            if (!expected)
                return {};
            if (&part == &type.parts.back())
                return Candidate{std::move(*expected), std::move(call)};
            const auto found = std::ranges::find(values, *expected, &Candidate::type);
            if (found == values.end())
                return {};
            auto arg = copy(found->term, {}, 1);
            if (!arg)
                return {};
            call.parts.push_back(std::move(*arg));
        }
        return {};
    }
};
} // namespace

std::vector<artifact::SchemaNode> witness_calls(const artifact::SchemaNode& context, const artifact::SchemaNode& goal) {
    Applications search;
    const auto* body = &goal;
    while ((body->tag == "all" || body->tag == "imp") && body->parts.size() == 2) {
        if (body->tag == "all")
            search.values.push_back({body->parts.front(), N{"ref", context.parts.size() + search.values.size()}});
        body = &body->parts.back();
    }
    for (std::size_t i = 0; i < context.parts.size(); ++i)
        search.values.push_back({context.parts[i], N{"ref", i}});
    search.values.push_back({N{"natural"}, N{"nat_lit"}});

    // At most one proposal per function. A new result can enable an
    // earlier function, but a cycle cannot create its own first input.
    std::vector<N> proposals;
    std::vector<bool> applied(context.parts.size());
    bool progress = true;
    while (progress && search.fuel && proposals.size() < 8) {
        progress = false;
        for (std::size_t i = 0; i < context.parts.size() && search.fuel; ++i) {
            const auto& type = context.parts[i];
            if (applied[i] || (type.tag != "fn" && type.tag != "pi") || type.parts.empty() ||
                type.parts.back().tag == "prop")
                continue;
            auto result = search.apply(type, i);
            if (!result)
                continue;
            applied[i] = true;
            progress = true;
            if (body->tag != "some" || body->parts.empty() || body->parts.front() == result->type)
                proposals.push_back(result->term);
            search.values.push_back(std::move(*result));
            if (proposals.size() == 8)
                break;
        }
    }
    return proposals;
}
} // namespace cppl::driver::math

// SPEC: SCHEMA-004, SCHEMA-009, SCHEMA-022, SCHEMA-026, SCHEMA-067.
// Propose closed calls only. Replay independently infers the full tree.
#include "cppl/artifact/evidence.hpp"
#include "math_typed.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <optional>
#include <utility>
#include <vector>

namespace cppl::driver::math {
namespace {
using N = artifact::SchemaNode;
constexpr std::size_t kProposals = 8;
struct Candidate {
    N type;
    N term;
};

struct Applications {
    std::size_t fuel{4096};
    std::vector<Candidate> values;

    // Charge every copy, including repeated uses of a previously built
    // tree. Substitution stops at the actual and never rewrites it again.
    std::optional<N> copy(const N& n, const std::vector<N>& actuals, std::size_t depth, bool field = false) {
        if (!fuel || depth > 24)
            return {};
        --fuel;
        if (field ? (n.tag == "rigid" || n.tag == "ref") : n.tag == "local") {
            if (n.slot >= actuals.size())
                return {};
            return copy(actuals[n.slot], {}, depth);
        }
        N out{n.tag, n.slot};
        for (const auto& part : n.parts) {
            auto child = copy(part, actuals, depth + 1, field);
            if (!child)
                return {};
            out.parts.push_back(std::move(*child));
        }
        return out;
    }

    // Restrict receivers to original slots. Copy before appending to
    // values, since a reallocation would invalidate the receiver.
    bool projections() {
        const auto count = values.size();
        for (std::size_t i = 0; i < count && fuel; ++i) {
            const auto& type = values[i].type;
            const auto receiver = values[i].term;
            if (type.tag == "dict" && type.parts.size() >= 3) {
                // Save the declaration before growing values. These
                // signatures guide search only. Replay opens the actual
                // telescope of each field independently.
                const N dictionary = type;
                const auto& carrier = dictionary.parts[1];
                const auto actuals = carrier.tag == "parameters" ? carrier.parts.at(1).parts : std::vector<N>{carrier};
                for (std::size_t j = 2; j < dictionary.parts.size(); ++j) {
                    auto signature = copy(dictionary.parts[j].parts.at(1), actuals, 0, true);
                    if (!signature)
                        return false;
                    N member{"member", receiver.slot, {N{"field_at", j - 2}}};
                    values.push_back({std::move(*signature), std::move(member)});
                }
            } else if (type.tag == "sigma" && type.parts.size() == 2) {
                N first{"fst", 0, {receiver}};
                auto left = copy(type.parts.front(), {}, 0);
                auto right = copy(type.parts.back(), {first}, 0);
                if (!left || !right)
                    return false;
                values.push_back({std::move(*left), std::move(first)});
                values.push_back({std::move(*right), N{"snd", 0, {receiver}}});
            } else if (type.tag == "subtype" && !type.parts.empty()) {
                auto base = copy(type.parts.front(), {}, 0);
                if (!base)
                    return false;
                values.push_back({std::move(*base), N{"value", 0, {receiver}}});
            } else if (type.tag == "fin")
                values.push_back({N{"natural"}, N{"value", 0, {receiver}}});
            else if (type.tag == "seq" || type.tag == "sized")
                values.push_back({N{"natural"}, N{"size", 0, {receiver}}});
        }
        return values.size() != count;
    }

    // Indices into values remain local to one application attempt. Discard
    // tentative bindings whenever a later part of the pattern disagrees.
    using Hints = std::vector<std::optional<std::size_t>>;

    bool match(const N& pattern, const N& actual, Hints& hints) {
        if (!fuel)
            return false;
        --fuel;
        if (pattern.tag == "local") {
            if (pattern.slot >= hints.size())
                return false;
            auto& hint = hints[pattern.slot];
            if (hint)
                return values[*hint].term == actual;
            for (std::size_t i = 0; i < values.size(); ++i)
                if (values[i].term == actual) {
                    hint = i;
                    return true;
                }
            return false;
        }
        if (pattern.tag != actual.tag || pattern.slot != actual.slot || pattern.parts.size() != actual.parts.size())
            return false;
        for (std::size_t i = 0; i < pattern.parts.size(); ++i)
            if (!match(pattern.parts[i], actual.parts[i], hints))
                return false;
        return true;
    }

    Hints indices(const N& type, const N& target) {
        Hints hints(type.parts.size() - 1);
        auto trial = hints;
        const auto* result = &type.parts.back();
        while (result->tag == "fn" && !result->parts.empty())
            result = &result->parts.back();
        if (match(*result, target, trial))
            hints.swap(trial);
        const auto from_input = [&](const N& input) {
            for (const auto& value : values) {
                if (!fuel)
                    break;
                trial = hints;
                if (match(input, value.type, trial)) {
                    hints.swap(trial);
                    break;
                }
            }
        };
        for (std::size_t i = hints.size(); i > 1 && fuel; --i)
            from_input(type.parts[i - 1]);
        // A later argument of the returned operation can determine
        // an outer index even when its final result is constant.
        for (auto* fn = &type.parts.back(); fn != result && fuel; fn = &fn->parts.back()) {
            for (std::size_t i = 0; i + 1 < fn->parts.size() && fuel; ++i)
                from_input(fn->parts[i]);
        }
        return hints;
    }

    // Take one digit of the tuple ordinal in the domain just opened.
    // No later argument is chosen before its earlier indices are known.
    const N* argument(const N& expected, std::size_t index, const Hints& hints, std::size_t& ordinal) {
        const auto known = index < hints.size() ? hints[index] : std::nullopt;
        std::array<const N*, kProposals> matches{};
        std::size_t count = 0;
        for (std::size_t i = 0; i < values.size(); ++i) {
            if (ordinal) {
                if (!fuel)
                    return nullptr;
                --fuel;
            }
            const auto& value = values[i];
            if (value.type != expected || (known && i != *known))
                continue;
            if (!ordinal)
                return &value.term;
            matches[count++] = &value.term;
            if (count == matches.size())
                break;
        }
        if (!count)
            return nullptr;
        const auto* selected = matches[ordinal % count];
        ordinal /= count;
        return selected;
    }

    std::optional<Candidate> apply(const N& type, std::size_t slot, const N* target, std::size_t& next) {
        auto ordinal = next;
        N call{"call", slot};
        const auto hints = target && type.tag == "pi" ? indices(type, *target) : Hints{};
        for (const auto& part : type.parts) {
            auto expected = copy(part, call.parts, 0);
            if (!expected)
                return {};
            if (&part == &type.parts.back()) {
                if (ordinal)
                    return {};
                return Candidate{std::move(*expected), std::move(call)};
            }
            const auto* found = argument(*expected, call.parts.size(), hints, ordinal);
            if (!found) {
                // A different prefix can leave this fiber empty. Skip
                // that tuple only. A missing first input may appear later.
                if (ordinal != next)
                    ++next;
                return {};
            }
            auto arg = copy(*found, {}, 1);
            if (!arg)
                return {};
            call.parts.push_back(std::move(*arg));
        }
        return {};
    }
};

std::vector<N> propose(const N& context, const N& goal, bool guided, bool project = false) {
    Applications search;
    const auto* body = &goal;
    while ((body->tag == "all" || body->tag == "imp") && body->parts.size() == 2) {
        if (body->tag == "all")
            search.values.push_back({body->parts.front(), N{"ref", context.parts.size() + search.values.size()}});
        body = &body->parts.back();
    }
    for (std::size_t i = 0; i < context.parts.size(); ++i)
        search.values.push_back({context.parts[i], N{"ref", i}});
    if (project && !search.projections())
        return {};
    search.values.push_back({N{"natural"}, N{"nat_lit"}});

    // Preserve the original first choices before trying other tuples.
    // New results can enable earlier functions, including compositions.
    std::vector<N> proposals;
    std::vector<std::size_t> next(search.values.size());
    const auto wanted = [&](const N& type) {
        return type.tag != "fn" && (body->tag != "some" || body->parts.empty() || body->parts.front() == type);
    };
    for (const auto& candidate : search.values)
        if (candidate.term.tag == "member" && wanted(candidate.type)) {
            proposals.push_back(candidate.term);
            if (proposals.size() == kProposals)
                return proposals;
        }
    bool alternatives = false;
    bool progress = true;
    while (progress && search.fuel && proposals.size() < kProposals) {
        progress = false;
        for (std::size_t i = 0; i < search.values.size() && search.fuel; ++i) {
            const auto& [type, term] = search.values[i];
            if (next[i] >= (alternatives ? kProposals : 1) || (type.tag != "fn" && type.tag != "pi") ||
                type.parts.empty() || type.parts.back().tag == "prop")
                continue;
            const auto* target = guided && body->tag == "some" && !body->parts.empty() ? &body->parts.front() : nullptr;
            const auto before = next[i];
            auto result = search.apply(type, term.slot, target, next[i]);
            if (!result) {
                progress |= before != next[i];
                continue;
            }
            if (term.tag == "member") {
                result->term.tag = "invoke";
                result->term.parts.insert(result->term.parts.begin(), term.parts.front());
            } else if (term.tag == "call" || term.tag == "invoke" || term.tag == "reapply") {
                auto head = search.copy(term, {}, 1);
                if (!head)
                    return proposals;
                result->term.tag = "reapply";
                result->term.slot = result->term.parts.size();
                result->term.parts.insert(result->term.parts.begin(), std::move(*head));
            }
            ++next[i];
            progress = true;
            if (alternatives &&
                std::ranges::any_of(search.values, [&](const Candidate& v) { return v.term == result->term; }))
                continue;
            if (wanted(result->type))
                proposals.push_back(result->term);
            search.values.push_back(std::move(*result));
            next.push_back(0);
            if (proposals.size() == kProposals)
                break;
        }
        if (!progress && !alternatives && !proposals.empty()) {
            alternatives = true;
            progress = true;
        }
    }
    return proposals;
}
} // namespace

std::vector<artifact::SchemaNode> witness_calls(const artifact::SchemaNode& context, const artifact::SchemaNode& goal) {
    auto calls = propose(context, goal, false);
    if (calls.empty() && std::ranges::any_of(context.parts, [](const N& t) { return t.tag == "pi"; }))
        calls = propose(context, goal, true);
    if (calls.empty())
        return propose(context, goal, true, true);
    return calls;
}

// Proposals only. A call under a universal uses the slot of that
// particular branch. Replay reconstructs the prefix before checking it.
artifact::SchemaNode branch_calls(const N& context, const N& goal, const N& edge) {
    N plan{"combined", 0, {edge}};
    std::size_t leaves = 0;
    N scope = context;
    const auto visit = [&](const auto& self, const N& body) -> void {
        if (leaves >= 8)
            return;
        if (body.tag == "all") {
            scope.parts.push_back(body.parts[0]);
            self(self, body.parts[1]);
            scope.parts.pop_back();
        } else if (body.tag == "imp") {
            if (body.parts[0].tag == "or")
                self(self, body.parts[1]);
            self(self, body.parts[1]);
        } else if (body.tag == "and" || body.tag == "iff") {
            self(self, body.parts[body.tag == "iff" ? 1 : 0]);
            self(self, body.parts[body.tag == "iff" ? 0 : 1]);
        } else {
            if (body.tag == "some") {
                auto calls = witness_calls(scope, body);
                if (!calls.empty())
                    plan.parts.push_back({"witness", leaves, {std::move(calls.front())}});
            }
            ++leaves;
        }
    };
    visit(visit, goal);
    return plan;
}
} // namespace cppl::driver::math

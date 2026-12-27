// SPEC: SCHEMA-028, SCHEMA-029, SCHEMA-030, SCHEMA-060, SCHEMA-068 and CXXTYPE-016.
#include "cppl/artifact/evidence.hpp"
#include "evidence_quantifiers.hpp"
#include "evidence_schema_reader.hpp"

#include <cstddef>
#include <map>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace cppl::artifact::detail {
namespace {
using N = SchemaNode;

std::string key(const N& n) {
    auto bytes = encode_schema(n);
    if (bytes.empty())
        throw Invalid{"invalid equality endpoint"};
    return bytes;
}

// SCHEMA-085. A read is a function of its collection and its index; its
// witness only shows that it is defined. Model: `read_congruence`.
bool witnessed_read(const N& n) {
    return n.tag == "at" && !n.slot && n.parts.size() == 3;
}

// Total functions of all their operands, so congruence holds for them.
bool application(const N& n) {
    return n.tag == "call" || n.tag == "invoke" || n.tag == "result_call" || n.tag == "fst" || n.tag == "snd" ||
           n.tag == "value" || n.tag == "size" || witnessed_read(n);
}

N both(N a, N b) {
    if (a.tag == "top")
        return b;
    if (b.tag == "top")
        return a;
    return {"and", 0, {std::move(a), std::move(b)}};
}
} // namespace

void Relations::charge() {
    if (!fuel_)
        throw Invalid{"typed equality search limit"};
    --fuel_;
}

void Relations::collect(const SchemaNode& premise) {
    if (premise.tag == "and") {
        for (const auto& child : premise.parts)
            collect(child);
    } else if (premise.tag == "eq" || premise.tag == "heq") {
        const auto a = key(premise.parts[0]);
        const auto b = key(premise.parts[1]);
        if (a != b) {
            edges_[a].push_back({b, &premise});
            edges_[b].push_back({a, &premise});
        }
    } else if (premise.tag == "all")
        universals_.push_back(&premise);
    else if (premise.tag == "iff" && premise.parts[0].tag == "holds")
        decisions_.push_back(&premise);
    else if (premise.tag == "contains")
        memberships_.push_back(&premise);
    else if (premise.tag == "ref" || premise.tag == "call" || premise.tag == "invoke" || premise.tag == "result_call" ||
             premise.tag == "holds")
        predicates_.push_back(&premise);
}

// A checked Boolean gives this particular proposition a decision.
// Return the actual equivalence for replay, including both directions.
std::optional<SchemaNode> Relations::decision(const SchemaNode& disjunction) {
    if (decisions_.empty())
        return {};
    for (std::size_t i = 0; i < 2; ++i) {
        const auto& p = disjunction.parts[i];
        const auto& arm = disjunction.parts[1 - i];
        const auto& opposite = arm.tag == "and" ? arm.parts[0] : arm;
        if (opposite.tag != "imp" || opposite.parts[0] != p || opposite.parts[1].tag != "bottom")
            continue;
        for (const auto* fact : decisions_) {
            charge();
            if (fact->parts[1] == p) {
                // SCHEMA-028,085. In P or (not P and Q), Q is still
                // required under not P. The Boolean decides only P.
                if (arm.tag == "and")
                    return both(*fact, N{"imp", 0, {opposite, arm.parts[1]}});
                return *fact;
            }
        }
    }
    return {};
}

std::optional<SchemaNode> Relations::reflection(const SchemaNode& guard) {
    for (const auto* fact : decisions_) {
        charge();
        if (fact->parts[0] == guard)
            return *fact;
    }
    return {};
}

std::optional<SchemaNode> Relations::path(const SchemaNode& from, const SchemaNode& to) {
    if (from == to)
        return N{"top"};
    if (edges_.empty())
        return {};
    // With a local budget the search fails quietly when the budget or the
    // path length runs out; the original search keeps the shared limits.
    const auto search = [&](const N& source, const N& target, std::size_t* local = nullptr) -> std::optional<N> {
        if (source == target)
            return N{"top"};
        const auto start = key(source);
        const auto end = key(target);
        if (!edges_.contains(start) || !edges_.contains(end))
            return {};
        struct Link {
            std::string value;
            std::size_t parent;
            const N* premise;
        };
        std::vector<Link> queue{{start, 0, nullptr}};
        std::map<std::string, std::size_t> seen{{start, 0}};
        for (std::size_t i = 0; i < queue.size(); ++i) {
            const auto& next = edges_.at(queue[i].value);
            for (const auto& step : next) {
                if (!local)
                    charge();
                else if (!*local)
                    return {};
                else
                    --*local;
                if (!seen.emplace(step.to, queue.size()).second)
                    continue;
                if (step.to == end) {
                    N result = *step.equation;
                    std::size_t depth = 1;
                    for (auto j = i; j; j = queue[j].parent) {
                        if (++depth > kDepth && local)
                            return {};
                        if (depth > kDepth)
                            throw Invalid{"typed equality path limit"};
                        result = both(*queue[j].premise, std::move(result));
                    }
                    return result;
                }
                queue.push_back({step.to, i, step.equation});
            }
        }
        return {};
    };
    if (auto direct = search(from, to))
        return direct;
    // SPEC: SCHEMA-029. Equal arguments give equal results of one function,
    // also below another application and at either end of a chain. The
    // result is the conjunction of the equations used. An exhausted search
    // proves nothing and refuses nothing.
    std::size_t budget = kNodes;
    const auto equal = [&](const auto& self, const N& a, const N& b, std::size_t depth) -> std::optional<N> {
        if (auto direct = search(a, b, &budget))
            return direct;
        if (!depth || !budget || (!application(a) && !application(b)))
            return {};
        --budget;
        const auto congruent = [&](const N& x, const N& y) -> std::optional<N> {
            if (!application(x) || x.tag != y.tag || x.slot != y.slot || x.parts.size() != y.parts.size())
                return {};
            const bool projection = x.tag == "invoke" || x.tag == "result_call";
            if (projection && x.parts.front() != y.parts.front())
                return {};
            N result{"top"};
            for (std::size_t i = projection ? 1 : 0; i < x.parts.size() - (witnessed_read(x) ? 1 : 0); ++i) {
                auto argument = self(self, x.parts[i], y.parts[i], depth - 1);
                if (!argument)
                    return {};
                result = both(std::move(result), std::move(*argument));
            }
            return result;
        };
        if (auto same = congruent(a, b))
            return same;
        for (const auto& entry : edges_) {
            if (!budget)
                return {};
            --budget;
            const auto node = read_schema(entry.first);
            for (const bool forward : {true, false}) {
                const auto& near = forward ? a : b;
                const auto& far = forward ? b : a;
                auto head = node.tag == near.tag ? congruent(near, node) : std::nullopt;
                if (!head)
                    continue;
                if (auto rest = search(node, far, &budget))
                    return both(std::move(*head), std::move(*rest));
            }
        }
        return {};
    };
    return equal(equal, from, to, 3);
}

// A branch denotes a total value, but only its true arm is an observation.
// Keep the full universal as a proof obligation, never an instance of it.
std::optional<SchemaNode> Relations::extensional(const N& a, const N& b, const std::vector<N>& context) {
    if (a.tag != "ref" || b.tag != "ref")
        return {};
    if (a.slot >= context.size() || b.slot >= context.size() || context[a.slot] != context[b.slot])
        return {};
    const auto& type = context[a.slot];
    const bool sequence = type.tag == "seq" || type.tag == "sized";
    if (!sequence && type.tag != "set" && type.tag != "map")
        return {};
    const N index{"ref", context.size()};
    const N domain = sequence ? N{"natural"} : type.parts.front();
    const auto guard = [&](const N& collection) -> N {
        if (sequence)
            return {"lt", 0, {index, N{"size", 0, {collection}}}};
        return {"contains", 0, {collection, index}};
    };
    const auto left = guard(a);
    const auto right = guard(b);
    const auto read = [&](const N& term, const N& collection, const N& condition) {
        return term.tag == "choice" && term.parts[0] == condition &&
               term.parts[1] == N{"at", 0, {collection, index, condition}};
    };
    // Each read carries its own bound or membership witness. Neither
    // observation needs a fallback value. Model: collection_sequence_guarded
    // and CollectionTerms.map_equal. A map also needs both inclusions.
    const auto below = [&](const N& condition) {
        return condition == N{"and", 0, {left, right}} || condition == N{"and", 0, {right, left}};
    };
    const auto inside = [&](const N& term, const N& collection, const N& condition) {
        return term == N{"at", 0, {collection, index, condition}};
    };
    const N* forward = nullptr;
    const N* reverse = nullptr;
    const N* values = nullptr;
    for (const auto* fact : universals_) {
        charge();
        if (fact->parts[0] != domain)
            continue;
        const auto inspect = [&](const auto& self, const N& point) -> void {
            charge();
            if (point.tag == "and") {
                self(self, point.parts[0]);
                self(self, point.parts[1]);
            } else if (!sequence && (point.tag == "iff" || point.tag == "imp")) {
                const bool ab = point.parts[0] == left && point.parts[1] == right;
                const bool ba = point.parts[0] == right && point.parts[1] == left;
                if (ab || (ba && point.tag == "iff"))
                    forward = fact;
                if (ba || (ab && point.tag == "iff"))
                    reverse = fact;
            }
            if ((sequence || type.tag == "map") && point.tag == "imp") {
                const auto& same = point.parts[1];
                if (!below(point.parts[0]) || (same.tag != "eq" && same.tag != "heq"))
                    return;
                const auto& x = same.parts[0];
                const auto& y = same.parts[1];
                if ((inside(x, a, left) && inside(y, b, right)) || (inside(y, a, left) && inside(x, b, right)))
                    values = fact;
            } else if (point.tag == "eq" || point.tag == "heq") {
                const auto& x = point.parts[0];
                const auto& y = point.parts[1];
                if ((read(x, a, left) && read(y, b, right)) || (read(y, a, left) && read(x, b, right)))
                    values = fact;
            }
        };
        inspect(inspect, fact->parts[1]);
    }
    if (sequence) {
        if (!values) {
            // SCHEMA-060. At length zero there is no index to observe.
            // Keep the equations establishing emptiness as obligations.
            // A shared sized type gives both lengths from either one.
            const N zero{"nat_lit"};
            const bool sized = type.tag == "sized";
            if (sized)
                if (auto empty = path(type.parts.back(), zero))
                    return empty;
            auto first = path(N{"size", 0, {a}}, zero);
            if (sized && first)
                return first;
            auto second = path(N{"size", 0, {b}}, zero);
            if (sized)
                return second;
            if (!first || !second)
                return {};
            return both(std::move(*first), std::move(*second));
        }
        if (type.tag == "sized")
            return *values;
        auto length = path(N{"size", 0, {a}}, N{"size", 0, {b}});
        if (!length)
            return {};
        return both(std::move(*length), *values);
    }
    if (!forward || !reverse || (type.tag == "map" && !values))
        return {};
    auto result = forward == reverse ? *forward : both(*forward, *reverse);
    if (values && values != forward && values != reverse)
        result = both(std::move(result), *values);
    return result;
}

std::optional<SchemaNode> Relations::membership(const SchemaNode& target) {
    for (const auto* fact : memberships_) {
        charge();
        auto carrier = path(fact->parts[0], target.parts[0]);
        if (!carrier)
            continue;
        auto element = path(fact->parts[1], target.parts[1]);
        if (element)
            return both(*fact, both(std::move(*carrier), std::move(*element)));
    }
    return {};
}

// No comparison on predicates. Transport an existing fact only along
// checked equations at one fixed operation, including the field ordinal.
std::optional<SchemaNode> Relations::predicate(const SchemaNode& target) {
    for (const auto* fact : predicates_) {
        charge();
        if (fact->tag != target.tag || fact->slot != target.slot || fact->parts.size() != target.parts.size())
            continue;
        const bool projection = target.tag == "invoke" || target.tag == "result_call";
        if (projection && fact->parts.front() != target.parts.front())
            continue;
        N result = *fact;
        bool matches = true;
        for (std::size_t i = projection ? 1 : 0; i < target.parts.size(); ++i) {
            auto equality = path(fact->parts[i], target.parts[i]);
            if (!equality) {
                matches = false;
                break;
            }
            result = both(std::move(result), std::move(*equality));
        }
        if (matches)
            return result;
    }
    return {};
}
} // namespace cppl::artifact::detail

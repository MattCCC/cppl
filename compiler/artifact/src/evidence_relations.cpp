// SPEC: SCHEMA-029, SCHEMA-030, SCHEMA-068 and CXXTYPE-016.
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
    } else if (premise.tag == "contains")
        memberships_.push_back(&premise);
    else if (premise.tag == "ref" || premise.tag == "call" || premise.tag == "invoke" || premise.tag == "holds")
        predicates_.push_back(&premise);
}

std::optional<SchemaNode> Relations::path(const SchemaNode& from, const SchemaNode& to) {
    if (from == to)
        return N{"top"};
    if (edges_.empty())
        return {};
    const auto start = key(from);
    const auto end = key(to);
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
            charge();
            if (!seen.emplace(step.to, queue.size()).second)
                continue;
            if (step.to == end) {
                N result = *step.equation;
                std::size_t depth = 1;
                for (auto j = i; j; j = queue[j].parent) {
                    if (++depth > kDepth)
                        throw Invalid{"typed equality path limit"};
                    result = both(*queue[j].premise, std::move(result));
                }
                return result;
            }
            queue.push_back({step.to, i, step.equation});
        }
    }
    return {};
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
        const bool projection = target.tag == "invoke";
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

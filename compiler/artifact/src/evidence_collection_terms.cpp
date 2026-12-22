// SPEC: COLLTERM-001, COLLTERM-002, COLLTERM-003 (RFC 0068).
// The typing judgment of the three collection term forms. A node of one of
// their tags is read in its wire shape alone and refused otherwise. Nothing
// here computes: the rules are in evidence_collection_terms_rules.cpp.
#include "evidence_collection_terms.hpp"

#include "cppl/artifact/collection_terms.hpp"
#include "cppl/artifact/evidence.hpp"
#include "evidence_definitions.hpp"
#include "evidence_quantifiers.hpp"
#include "evidence_schema_types.hpp"

#include <cstddef>
#include <utility>
#include <vector>

namespace cppl::artifact::detail {
namespace {
using N = SchemaNode;

// The body of `(lambda 0 (params 0 parameter) body)`, or nothing for any
// other node. A term binds exactly one parameter of exactly this type.
const N* function_body(const N& function, const N& parameter) {
    if (!shape(function, "lambda", 2) || !shape(function.parts[0], "params", 1) ||
        function.parts[0].parts[0] != parameter)
        return nullptr;
    return &function.parts[1];
}

// COLLTERM-002. Decidable exactly as the guard of a choice is (SCHEMA-028):
// the judgment is that of a choice between two naturals under `p`, so no
// second notion of a decidable proposition exists.
void decidable_guard(const N& p, const Telescope& context) {
    (void)choice_type(N{"choice", 0, {p, N{"nat_lit"}, N{"nat_lit"}}}, context);
}
} // namespace

bool is_collection_term(const SchemaNode& n) {
    return n.tag == "sequence_of" || n.tag == "set_of" || n.tag == "map_of";
}

bool is_sequence_term(const SchemaNode& n) {
    return n.tag == "sequence_of";
}

std::vector<TermSegment> term_segments(const SchemaNode& term) {
    require(term.tag == "sequence_of" && !term.slot && !term.parts.empty(), "malformed sequence term");
    require(term.parts.size() - 1 <= kMaxCollectionSegments, "sequence term segment limit");
    std::vector<TermSegment> out;
    out.reserve(term.parts.size() - 1);
    for (std::size_t i = 1; i < term.parts.size(); ++i) {
        const auto& segment = term.parts[i];
        require(shape(segment, "segment", 2), "malformed sequence term");
        const auto* body = function_body(segment.parts[1], N{"natural"});
        require(body && shape(*body, "within", 2), "malformed sequence term");
        out.push_back({&segment.parts[0], &body->parts[0], &body->parts[1]});
    }
    return out;
}

SetTerm set_term_parts(const SchemaNode& term) {
    require(shape(term, "set_of", 2), "malformed set term");
    const auto* predicate = function_body(term.parts[1], term.parts[0]);
    require(predicate != nullptr, "malformed set term");
    return {&term.parts[0], predicate};
}

MapTerm map_term_parts(const SchemaNode& term) {
    require(shape(term, "map_of", 4), "malformed map term");
    const auto* domain = function_body(term.parts[2], term.parts[0]);
    const auto* value = function_body(term.parts[3], term.parts[0]);
    require(domain && value && shape(*value, "within", 2), "malformed map term");
    return {&term.parts[0], &term.parts[1], domain, &value->parts[0], &value->parts[1]};
}

// The tags whose slot addresses the telescope are those `open_domain`
// scopes. A binder inside `n` takes a later slot, so nothing shadows.
bool mentions_slot(const SchemaNode& n, std::size_t slot) {
    if (n.slot == slot && (n.tag == "ref" || n.tag == "call" || n.tag == "member" || n.tag == "invoke" ||
                           n.tag == "rigid" || n.tag == "fiber" || n.tag == "base"))
        return true;
    for (const auto& part : n.parts)
        if (mentions_slot(part, slot))
            return true;
    return false;
}

bool bounded_predicate(const SchemaNode& p, std::size_t slot) {
    const N binder{"ref", slot};
    if (shape(p, "bottom", 0))
        return true;
    if (shape(p, "contains", 2))
        return p.parts[1] == binder && !mentions_slot(p.parts[0], slot);
    if (shape(p, "eq", 2))
        return (p.parts[0] == binder && !mentions_slot(p.parts[1], slot)) ||
               (p.parts[1] == binder && !mentions_slot(p.parts[0], slot));
    if (shape(p, "and", 2))
        return bounded_predicate(p.parts[0], slot) || bounded_predicate(p.parts[1], slot);
    if (shape(p, "or", 2))
        return bounded_predicate(p.parts[0], slot) && bounded_predicate(p.parts[1], slot);
    return false;
}

SchemaNode collection_term_type(const SchemaNode& term, const Telescope& context) {
    const auto slot = context.size();
    auto inner = context;
    if (term.tag == "sequence_of") {
        const auto segments = term_segments(term);
        const auto& element = term.parts[0];
        N result{"seq", 0, {element}};
        check_type(result, context, false);
        inner.push_back(N{"natural"});
        for (const auto& segment : segments) {
            require(infer_type(*segment.length, context).tag == "natural", "expected a natural segment length");
            // The length is restated under the binder of the read function.
            require(*segment.guard == N{"lt", 0, {N{"ref", slot}, rebase(*segment.length, slot, slot + 1)}},
                    "segment guard is not its bound");
            require(infer_type(*segment.body, inner) == element, "segment body has a different element type");
        }
        return result;
    }
    if (term.tag == "set_of") {
        const auto set = set_term_parts(term);
        N result{"set", 0, {*set.element}};
        check_type(result, context, false);
        inner.push_back(*set.element);
        decidable_guard(*set.predicate, inner);
        require(bounded_predicate(*set.predicate, slot), "set term predicate is not bounded");
        return result;
    }
    const auto map = map_term_parts(term);
    N result{"map", 0, {*map.key, *map.value}};
    check_type(result, context, false);
    inner.push_back(*map.key);
    decidable_guard(*map.domain, inner);
    require(bounded_predicate(*map.domain, slot), "map term domain is not bounded");
    require(*map.guard == *map.domain, "map term guard is not its domain");
    require(infer_type(*map.body, inner) == *map.value, "map term value has a different type");
    return result;
}

SchemaNode sequence_total(const SchemaNode& term) {
    const auto segments = term_segments(term);
    if (segments.empty())
        return N{"nat_lit"};
    auto total = *segments.back().length;
    for (std::size_t i = segments.size() - 1; i-- > 0;)
        total = N{"add", 0, {*segments[i].length, std::move(total)}};
    return total;
}

SchemaNode make_segment(const SchemaNode& length, SchemaNode body, std::size_t slot) {
    N guard{"lt", 0, {N{"ref", slot}, rebase(length, slot, slot + 1)}};
    N guarded{"within", 0, {std::move(guard), std::move(body)}};
    N function{"lambda", 0, {N{"params", 0, {N{"natural"}}}, std::move(guarded)}};
    return {"segment", 0, {length, std::move(function)}};
}
} // namespace cppl::artifact::detail

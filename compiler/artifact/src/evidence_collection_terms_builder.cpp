// SPEC: COLLTERM-001, COLLTERM-002, COLLTERM-003, COLLTERM-005 (RFC 0068), SCHEMA-076.
// The encoder of collection terms: the three forms as a writer builds them
// and the term each construction of SCHEMA-085 denotes. A construction is
// never a rule of its own: it is written as a term and the reader computes
// it with the rules of the three forms. Nothing built here is trusted.
#include "cppl/artifact/collection_terms.hpp"
#include "cppl/artifact/evidence.hpp"
#include "evidence_collection_terms.hpp"
#include "evidence_quantifiers.hpp"
#include "evidence_schema_reader.hpp"
#include "evidence_schema_types.hpp"

#include <algorithm>
#include <cstddef>
#include <expected>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::artifact {
namespace {
using N = SchemaNode;
using detail::Invalid;
using detail::require;

N binary(const char* tag, const N& a, const N& b) {
    return {tag, 0, {a, b}};
}

N negated(const N& p) {
    return binary("imp", p, N{"bottom"});
}

bool scalar(const N& type) {
    return detail::shape(type, "natural", 0) || detail::shape(type, "integer", 0) || detail::shape(type, "boolean", 0);
}

bool sequence(const N& type) {
    return detail::shape(type, "seq", 1) || detail::shape(type, "sized", 2);
}

// SCHEMA-076. A term that moves `by` guards deeper names each guard of its
// own, at or above `from`, that many places further up the reader's list.
// The reader lists at most kDepth guards.
N deeper(N n, std::size_t from, std::size_t by) {
    if (n.tag == "guard_witness" && n.parts.empty() && n.slot >= from) {
        require(by < detail::kDepth && n.slot < detail::kDepth - by,
                "more than 32 guards are in scope of a collection term (SCHEMA-076)");
        n.slot += by;
    }
    for (auto& part : n.parts)
        part = deeper(std::move(part), from, by);
    return n;
}

N& body_of(N& segment) {
    return segment.parts[1].parts[1].parts[1];
}

N sequence_of(const N& element, std::vector<N> segments) {
    require(segments.size() <= kMaxCollectionSegments, "a sequence term holds at most 64 segments (COLLTERM-001)");
    N term{"sequence_of", 0, {element}};
    for (auto& segment : segments)
        term.parts.push_back(std::move(segment));
    return term;
}

N abstraction(const N& parameter, N body) {
    return {"lambda", 0, {N{"params", 0, {parameter}}, std::move(body)}};
}

N set_of(const N& element, N predicate) {
    return {"set_of", 0, {element, abstraction(element, std::move(predicate))}};
}

N map_of(const N& key, const N& value, const N& domain, N body) {
    N guarded{"within", 0, {domain, std::move(body)}};
    return {"map_of", 0, {key, value, abstraction(key, domain), abstraction(key, std::move(guarded))}};
}

class Builder {
    // The parameter of the term and the guards in scope where it stands.
    std::size_t slot_;
    std::size_t guards_;

    N parameter() const {
        return {"ref", slot_};
    }

    // The guard the term opens `inner` places after those in scope.
    N witness(std::size_t inner) const {
        require(inner < detail::kDepth && guards_ < detail::kDepth - inner,
                "more than 32 guards are in scope of a collection term (SCHEMA-076)");
        return {"guard_witness", guards_ + inner};
    }

    // The segments of a sequence operand: its own when it is a term, and
    // otherwise the one segment that reads all of it in order.
    std::vector<N> segments(const TermOperand& s) const {
        require(sequence(s.type), "expected a sequence operand");
        if (detail::is_sequence_term(s.value)) {
            (void)detail::term_segments(s.value);
            return {s.value.parts.begin() + 1, s.value.parts.end()};
        }
        N body{"at", 0, {inside(s.value, 1), parameter(), witness(0)}};
        std::vector<N> out;
        out.push_back(detail::make_segment(N{"size", 0, {s.value}}, std::move(body), slot_));
        return out;
    }

    N member(const TermOperand& collection, std::size_t guards) const {
        return binary("contains", inside(collection.value, guards), parameter());
    }

    N concat(const TermOperand& s, const TermOperand& t) const {
        require(sequence(s.type) && sequence(t.type) && s.type.parts[0] == t.type.parts[0],
                "'concat' joins two sequences of one element type");
        auto all = segments(s);
        for (auto& segment : segments(t))
            all.push_back(std::move(segment));
        return sequence_of(s.type.parts[0], std::move(all));
    }

    // Each segment keeps its length and its guard. The index of segment k
    // in the whole is the lengths before it plus its own index.
    N update(const TermOperand& s, const TermOperand& i, const TermOperand& v) const {
        require(sequence(s.type) && detail::shape(i.type, "natural", 0) && v.type == s.type.parts[0],
                "'update' writes a value of the element type at a natural index");
        auto all = segments(s);
        const auto index = inside(i.value, 1);
        const auto value = inside(v.value, 2);
        std::optional<N> before;
        for (auto& segment : all) {
            const auto position = before ? binary("add", inside(*before, 1), parameter()) : parameter();
            before = before ? binary("add", *before, segment.parts[0]) : segment.parts[0];
            auto& body = body_of(segment);
            body = N{"choice", 0, {binary("eq", position, index), value, deeper(std::move(body), guards_ + 1, 1)}};
        }
        return sequence_of(s.type.parts[0], std::move(all));
    }

    // The element at j of a reversed segment of n elements is its element
    // at n - (j + 1). That index is below n whenever j is, which the guard
    // of the choice states as the witness of every read at it; the other
    // arm is the segment itself and is never selected.
    N reverse(const TermOperand& s) const {
        auto all = segments(s);
        std::ranges::reverse(all);
        for (auto& segment : all) {
            const auto mirror = [&](std::size_t guards) {
                return binary("natSub", inside(segment.parts[0], guards), binary("add", parameter(), N{"nat_lit", 1}));
            };
            const auto index = mirror(2);
            auto& body = body_of(segment);
            auto mirrored = detail::rebase(deeper(body, guards_, 1), slot_, slot_ + 1, &index);
            body = N{"choice",
                     0,
                     {binary("lt", mirror(1), inside(segment.parts[0], 1)), std::move(mirrored),
                      deeper(std::move(body), guards_ + 1, 1)}};
        }
        return sequence_of(s.type.parts[0], std::move(all));
    }

    N transform(const TermOperand& s, const TermOperand& f) const {
        require(sequence(s.type) && detail::slot(f.value, "ref", slot_) && detail::shape(f.type, "fn", 2) &&
                    f.type.parts[0] == s.type.parts[0],
                "'transform' applies a function parameter of type fn(T) -> U to a sequence of T");
        auto all = segments(s);
        for (auto& segment : all) {
            auto& body = body_of(segment);
            body = N{"call", f.value.slot, {std::move(body)}};
        }
        return sequence_of(f.type.parts[1], std::move(all));
    }

    N combined(std::string_view name, const TermOperand& a, const TermOperand& b) const {
        require(detail::shape(a.type, "set", 1) && a.type == b.type, "expected two sets of one type");
        const auto first = member(a, 0);
        const auto second = member(b, 1);
        if (name == "set_union")
            return set_of(a.type.parts[0], binary("or", first, second));
        return set_of(a.type.parts[0], binary("and", first, name == "set_difference" ? negated(second) : second));
    }

    // Equality with the parameter decides for a scalar type alone, so a
    // set or map term built from one element or key is over such a type.
    N equals(const TermOperand& v, std::size_t guards) const {
        require(scalar(v.type), "'insert', 'erase' and 'put' build a term over a scalar element or key type only: "
                                "equality at a rigid type does not decide (COLLTERM-002)");
        return binary("eq", parameter(), inside(v.value, guards));
    }

    N element(std::string_view name, const TermOperand& a, const TermOperand& v) const {
        require(detail::shape(a.type, "set", 1) && v.type == a.type.parts[0],
                "'insert' and 'erase' take an element of the set's element type");
        if (name == "insert")
            return set_of(v.type, binary("or", equals(v, 0), member(a, 1)));
        return set_of(v.type, binary("and", negated(equals(v, 0)), member(a, 1)));
    }

    N filter(const TermOperand& a, const TermOperand& p) const {
        require(detail::shape(a.type, "set", 1) && detail::slot(p.value, "ref", slot_) &&
                    detail::shape(p.type, "fn", 2) && p.type.parts[0] == a.type.parts[0],
                "'filter' keeps the elements of a set that a function parameter accepts");
        require(detail::shape(p.type.parts[1], "boolean", 0),
                "'filter' with a predicate that returns a proposition denotes no term: its membership does not "
                "decide (COLLTERM-002)");
        const N accepted{"holds", 0, {N{"call", p.value.slot, {parameter()}}}};
        return set_of(a.type.parts[0], binary("and", member(a, 0), accepted));
    }

    N keys(const TermOperand& m) const {
        require(detail::shape(m.type, "map", 2), "'keys' builds a set from a map");
        return set_of(m.type.parts[0], member(m, 0));
    }

    // The value at a key of `put(m, k, v)` is v at k and what m holds
    // elsewhere. A read of m needs its own membership as the witness, which
    // the inner choice states; its last arm is never selected under the
    // domain.
    N put(const TermOperand& m, const TermOperand& k, const TermOperand& v) const {
        require(detail::shape(m.type, "map", 2) && k.type == m.type.parts[0] && v.type == m.type.parts[1],
                "'put' stores a value of the map's value type at a key of its key type");
        const auto domain = binary("or", equals(k, 0), member(m, 1));
        const N held{"at", 0, {inside(m.value, 3), parameter(), witness(2)}};
        const N stored{"choice", 0, {member(m, 2), held, inside(v.value, 3)}};
        return map_of(m.type.parts[0], m.type.parts[1], domain,
                      N{"choice", 0, {equals(k, 1), inside(v.value, 2), stored}});
    }

    N remove(const TermOperand& m, const TermOperand& k) const {
        require(k.type == m.type.parts[0], "'erase' takes a key of the map's key type");
        const auto domain = binary("and", negated(equals(k, 0)), member(m, 1));
        return map_of(m.type.parts[0], m.type.parts[1], domain,
                      N{"at", 0, {inside(m.value, 2), parameter(), witness(1)}});
    }

  public:
    explicit Builder(TermScope scope) : slot_(scope.binders), guards_(scope.guards) {
        require(slot_ < detail::kSlots, "a collection term needs one more binder than is in scope");
    }

    // An operand under the parameter of the term and `guards` of its guards.
    N inside(const N& operand, std::size_t guards) const {
        return deeper(detail::rebase(operand, slot_, slot_ + 1), guards_, guards);
    }

    N segment(const N& length, N body) const {
        return detail::make_segment(length, std::move(body), slot_);
    }

    N build(std::string_view name, const std::vector<TermOperand>& o) const {
        if (name == "slice")
            throw Invalid{"'slice' denotes no collection term: it is defined only under facts about its bounds "
                          "(RFC 0068)"};
        const bool one = name == "reverse" || name == "keys";
        const bool three = name == "update" || name == "put";
        const bool two = name == "concat" || name == "transform" || name == "set_union" || name == "set_intersection" ||
                         name == "set_difference" || name == "insert" || name == "erase" || name == "filter";
        require(one || two || three, "unknown collection construction");
        require(o.size() == (one ? 1U : two ? 2U : 3U), "wrong number of operands for a collection construction");
        if (name == "concat")
            return concat(o[0], o[1]);
        if (name == "update")
            return update(o[0], o[1], o[2]);
        if (name == "reverse")
            return reverse(o[0]);
        if (name == "transform")
            return transform(o[0], o[1]);
        if (name == "insert")
            return element(name, o[0], o[1]);
        if (name == "erase")
            return detail::shape(o[0].type, "map", 2) ? remove(o[0], o[1]) : element(name, o[0], o[1]);
        if (name == "filter")
            return filter(o[0], o[1]);
        if (name == "keys")
            return keys(o[0]);
        if (name == "put")
            return put(o[0], o[1], o[2]);
        return combined(name, o[0], o[1]);
    }
};

template <typename Build> std::expected<SchemaNode, std::string> built(const Build& build) {
    try {
        return build();
    } catch (const Invalid& error) {
        return std::unexpected(std::string(error.message));
    }
}
} // namespace

std::expected<SchemaNode, std::string> restated(const SchemaNode& value, TermScope scope, std::size_t guards) {
    return built([&] { return Builder{scope}.inside(value, guards); });
}

std::expected<SchemaNode, std::string> sequence_segment(const SchemaNode& length, SchemaNode body, TermScope scope) {
    return built([&] { return Builder{scope}.segment(length, std::move(body)); });
}

std::expected<SchemaNode, std::string> sequence_term(SchemaNode element, std::vector<SchemaNode> segments) {
    return built([&] { return sequence_of(element, std::move(segments)); });
}

std::expected<SchemaNode, std::string> read_single_segment(const SchemaNode& term, const SchemaNode& index,
                                                           TermScope scope) {
    return built([&] {
        const auto parts = detail::term_segments(term);
        require(parts.size() == 1, "expected exactly one sequence segment");
        return detail::rebase(*parts.front().body, scope.binders, scope.binders, &index);
    });
}

SchemaNode set_term(const SchemaNode& element, SchemaNode predicate) {
    return set_of(element, std::move(predicate));
}

SchemaNode map_term(const SchemaNode& key, const SchemaNode& value, const SchemaNode& domain, SchemaNode body) {
    return map_of(key, value, domain, std::move(body));
}

std::expected<SchemaNode, std::string> construction_term(std::string_view name,
                                                         const std::vector<TermOperand>& operands, TermScope scope) {
    return built([&] { return Builder{scope}.build(name, operands); });
}
} // namespace cppl::artifact

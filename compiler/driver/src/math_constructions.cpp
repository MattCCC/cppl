// SPEC: SCHEMA-085, SCHEMA-076, SCHEMA-030, SCHEMA-086, CXXTYPE-016, COLLECTION-001 to COLLECTION-004
// Collection constructions in typed Laws. An observed construction never
// reaches a statement: each observation of it becomes its meaning over
// observations of its operands, so the reader checks only nodes it already
// knows. A construction that nothing observes is the collection term it
// denotes (math_collection_values.cpp).
#include "cppl/artifact/collection_terms.hpp"
#include "cppl/artifact/evidence.hpp"
#include "math_elaboration.hpp"
#include "math_encode.hpp"
#include "math_schema.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <iterator>
#include <limits>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::driver::math {
namespace {
using N = artifact::SchemaNode;
using detail::check;

// The reader keeps at most this many guards in scope (SCHEMA-076).
constexpr std::size_t kGuards = 32;
// A statement binds at most this many variables.
constexpr std::size_t kBinders = 64;

constexpr std::array<std::string_view, 13> kConstructions{
    "concat", "update", "reverse",   "transform",        "slice",         "insert", "erase", "filter",
    "keys",   "put",    "set_union", "set_intersection", "set_difference"};

bool sequence(const N& t) {
    return t.tag == "seq" || t.tag == "sized";
}

// The number of guards a proposition supplies, as the reader lists them.
std::size_t conjuncts(const N& p) {
    if (p.tag == "and" && !p.slot && p.parts.size() == 2)
        return conjuncts(p.parts[0]) + conjuncts(p.parts[1]);
    return 1;
}

bool construction_read(const N& n) {
    return n.tag == "at" && n.parts.size() == 3 && construction(n.parts[0]);
}

// A term that moves `by` guards deeper names each guard of its own, at or
// above `from`, that many places further up the reader's list.
N shifted(N n, std::size_t from, std::size_t by, const Node& at) {
    if (n.tag == "guard_witness" && n.parts.empty() && n.slot >= from) {
        n.slot += by;
        check(n.slot < kGuards, at, "more than 32 guards are in scope of one read (SCHEMA-076)");
    }
    for (auto& part : n.parts)
        part = shifted(std::move(part), from, by, at);
    return n;
}

void substitute(N& n, const N& read, const N& value) {
    if (n == read) {
        n = value;
        return;
    }
    for (auto& part : n.parts)
        substitute(part, read, value);
}

// A term written with `binders` variables in scope, as it reads under one
// more: each variable it binds itself takes the next slot. A function
// literal inside an operand would otherwise name the variable that an
// extensional comparison or a sequence membership binds as its parameter.
N under_binder(const N& term, std::size_t binders, const Node& at) {
    check(binders < kBinders, at, "more than 64 variables are in scope of this comparison (SCHEMA-085)");
    auto moved = artifact::restated(term, {binders, 0}, 0);
    if (!moved)
        detail::reject(at, "an operand of this comparison is not restated under its variable: " + moved.error());
    return std::move(*moved);
}

// The innermost read of a construction, and whether a binder lies between
// it and the root of the proposition that holds it.
const N* innermost(const N& n, bool& bound) {
    for (const auto& part : n.parts)
        if (const auto* found = innermost(part, bound)) {
            if (n.tag == "lambda" || n.tag == "match" || n.tag == "all" || n.tag == "some")
                bound = true;
            return found;
        }
    return construction_read(n) ? &n : nullptr;
}

N guard_witness(std::size_t index) {
    return {"guard_witness", index};
}
N binary(const char* tag, N a, N b) {
    return {tag, 0, {std::move(a), std::move(b)}};
}

// COLLTERM-004, COLLTERM-006, COLLTERM-007. The reader observes the first
// segment and then the rest. Use that order for both sizes and read cases.
// Keep the source tree for exact lexical witnesses. Do not turn a balanced
// expression larger than any collection term into an unbounded spine.
std::optional<N> regroup(const N& value) {
    if (value.tag != "concat" || value.parts[0].tag != "concat")
        return {};
    std::vector<const N*> operands;
    const auto collect = [&](const auto& self, const N& part) -> bool {
        if (part.tag == "concat")
            return self(self, part.parts[0]) && self(self, part.parts[1]);
        operands.push_back(&part);
        return operands.size() <= artifact::kMaxCollectionSegments;
    };
    if (!collect(collect, value))
        return {};
    N result = *operands.back();
    for (auto i = operands.size() - 1; i > 0; --i) {
        N joined{"concat"};
        joined.parts.push_back(*operands[i - 1]);
        joined.parts.push_back(std::move(result));
        result = std::move(joined);
    }
    return result;
}

N read(N collection, N key, N witness) {
    return {"at", 0, {std::move(collection), std::move(key), std::move(witness)}};
}

// COLLECTION-001. The witness of a read whose collection or index reads a
// construction, until `lift` knows the case of that construction it reads.
// It holds the fact in scope that states the bound as written, if any.
N awaiting(std::optional<N> fact = std::nullopt) {
    N result{"awaiting_witness"};
    if (fact)
        result.parts.push_back(std::move(*fact));
    return result;
}
bool awaits(const N& n) {
    return n.tag == "at" && n.parts.size() == 3 && n.parts[2].tag == "awaiting_witness" && !n.parts[2].slot;
}
bool holds_awaiting(const N& n) {
    return awaits(n) || std::ranges::any_of(n.parts, [](const N& part) { return holds_awaiting(part); });
}

// One past the deepest guard that `n` names as a witness.
std::size_t guarded_below(const N& n) {
    std::size_t deepest = n.tag == "guard_witness" && n.parts.empty() ? n.slot + 1 : 0;
    for (const auto& part : n.parts)
        deepest = std::max(deepest, guarded_below(part));
    return deepest;
}

// COLLECTION-002. A collection literal: `@Seq`, `@Set` or `@Map` with its
// collection type and then its elements, or `{}` before its context gives
// it a type.
bool literal(const N& n) {
    return !n.slot && (n.tag == "@Seq" || n.tag == "@Set" || n.tag == "@Map" || n.tag == "{}");
}

// The conjuncts of `p`, left to right, as the guards that it supplies.
void split(const N& p, std::vector<N>& out) {
    if (p.tag == "and" && !p.slot && p.parts.size() == 2) {
        split(p.parts[0], out);
        split(p.parts[1], out);
    } else
        out.push_back(p);
}
} // namespace

bool construction_name(std::string_view name) {
    return std::ranges::find(kConstructions, name) != kConstructions.end();
}

bool construction(const N& n) {
    return !n.slot && (construction_name(n.tag) || literal(n));
}

void typed_literal(const N& n, const Node& at) {
    check(n.tag != "{}" || n.slot, at,
          "the type of the literal '{}' is not given by its context; write @Seq<T>{}, @Set<T>{} or @Map<K, V>{} "
          "(COLLECTION-002)");
}

N empty_of(N value, const N& type) {
    if (value.tag != "{}" || value.slot ||
        std::ranges::any_of(type.parts, [](const N& part) { return part.tag.empty(); }))
        return value;
    if ((type.tag == "seq" || type.tag == "sized") && !type.parts.empty())
        return {"@Seq", 0, {N{"seq", 0, {type.parts[0]}}}};
    if ((type.tag == "set" && type.parts.size() == 1) || (type.tag == "map" && type.parts.size() == 2))
        return {type.tag == "set" ? "@Set" : "@Map", 0, {type}};
    return value;
}

// SPEC: COLLECTION-002. The elements of a literal are values of its element
// type: `{}` among them is the empty collection of that type, and an element
// that is a construction is the collection term it denotes.
N Encode::literal_value(const Node& n) {
    if (n.form == Form::List)
        return N{"{}"};
    Node written = n;
    written.parts.pop_back();
    auto collection = type(written);
    check(n.text != "@Map" || n.parts.back().parts.empty(), n,
          "a map literal is empty; add entries with put(m, k, v) (COLLECTION-002)");
    const auto element = collection.parts[0];
    N result{n.text, 0, {std::move(collection)}};
    for (const auto& written_element : n.parts.back().parts) {
        auto value = boolean_term(expr(written_element, element), element);
        check(type_of(value) == element, written_element,
              "a literal of '" + n.text + "' holds values of its element type (COLLECTION-002)");
        result.parts.push_back(std::move(value));
    }
    return result;
}

bool reads_construction(const N& n) {
    return construction_read(n) || std::ranges::any_of(n.parts, [](const N& part) { return reads_construction(part); });
}

std::optional<N> Encode::function(const N& f) const {
    if (f.tag != "ref" || !f.parts.empty())
        return {};
    const auto found = slot_types.find(f.slot);
    if (found == slot_types.end())
        return {};
    auto signature = seen(found->second);
    if (signature.tag != "fn" || signature.parts.size() != 2)
        return {};
    return signature;
}

// SCHEMA-085. The operands are checked here, because an observation such
// as `size(update(s, i, v))` never shows `i` or `v` to the reader.
N Encode::construct(const Node& n) {
    const auto& name = n.text;
    const auto& written = n[0].parts;
    const std::size_t arity = name == "reverse" || name == "keys"                    ? 1
                              : name == "update" || name == "put" || name == "slice" ? 3
                                                                                     : 2;
    check(written.size() == arity, n,
          "'" + name + "' takes " + std::to_string(arity) + (arity == 1 ? " argument" : " arguments") +
              " (SCHEMA-085)");
    std::vector<N> args;
    args.reserve(written.size());
    for (const auto& arg : written) {
        args.push_back(operand(arg));
        check(type_of(args.back()).tag != "quot", arg,
              "'" + name +
                  "' builds no collection from a value of a quotient, which is observed only by its lifts and " +
                  "by equality (SCHEMA-086)");
    }
    // COLLECTION-002. `{}` takes its type from the other operands.
    if (name == "concat" || name.starts_with("set_")) {
        args[0] = empty_of(std::move(args[0]), type_of(args[1]));
        args[1] = empty_of(std::move(args[1]), type_of(args[0]));
    } else if (name == "insert")
        args[0] = empty_of(std::move(args[0]), N{"set", 0, {type_of(args[1])}});
    else if (name == "put")
        args[0] = empty_of(std::move(args[0]), N{"map", 0, {type_of(args[1]), type_of(args[2])}});
    else if (name == "update")
        args[0] = empty_of(std::move(args[0]), N{"seq", 0, {type_of(args[2])}});
    else if (name == "transform" || name == "filter") {
        if (const auto f = function(args[1]))
            args[0] = empty_of(std::move(args[0]), N{name == "filter" ? "set" : "seq", 0, {f->parts[0]}});
    }
    const auto subject = type_of(args[0]);
    // COLLECTION-004, RFC 0068. A stored, inserted or looked-up operand is a
    // value of the element, key or value type: a Boolean literal is a
    // `bool` value, `{}` the empty collection of that type and a
    // construction the collection term it denotes.
    const auto stored = [&](std::size_t i, const N& expected) {
        args[i] = boolean_term(empty_of(std::move(args[i]), expected), expected);
        // A construction of another type is refused below for its type.
        if (construction(args[i]) && type_of(args[i]) == expected)
            args[i] = collection_value(args[i], written[i]);
    };
    if (name == "update" && sequence(subject))
        stored(2, subject.parts[0]);
    else if ((name == "insert" || name == "erase") && (subject.tag == "set" || subject.tag == "map"))
        stored(1, subject.parts[0]);
    else if (name == "put" && subject.tag == "map") {
        stored(1, subject.parts[0]);
        stored(2, subject.parts[1]);
    }
    for (std::size_t i = 0; i < args.size(); ++i)
        typed_literal(args[i], written[i]);
    const auto type = [&](std::size_t i) {
        return type_of(args[i]);
    };
    if (name == "concat" || name == "update" || name == "reverse" || name == "transform" || name == "slice") {
        check(sequence(subject), written[0], "'" + name + "' builds a sequence from a sequence (SCHEMA-085)");
        const auto& element = subject.parts[0];
        if (name == "slice") {
            check(type(1).tag == "natural" && type(2).tag == "natural", n,
                  "'slice(s, b, e)' takes natural bounds (SCHEMA-085)");
            // Defined where `b <= e <= size(s)`: each bound evident or a fact
            // in scope, so no read or size of the slice is ever undefined.
            const auto defined = [&](const N& low, const N& high) {
                return low == high || low == N{"nat_lit"} || witnessed(binary("le", low, high)).has_value();
            };
            check(defined(args[1], args[2]) &&
                      (defined(args[2], size_of(args[0], n)) || defined(args[2], size_of(args[0], n, true))),
                  n,
                  "'slice(s, b, e)' is defined where 'b <= e' and 'e <= size(s)'; state each as a premise, a "
                  "branch case or a guard in scope (SCHEMA-085)");
        }
        if (name == "concat")
            check(sequence(type(1)) && type(1).parts[0] == element, written[1],
                  "'concat(s, t)' joins two sequences of one element type (SCHEMA-085)");
        if (name == "update") {
            check(type(1).tag == "natural", written[1], "'update(s, i, v)' writes at a natural index (SCHEMA-085)");
            check(type(2) == element, written[2],
                  "'update(s, i, v)' writes a value of the element type of s (SCHEMA-085)");
        }
        if (name == "transform") {
            const auto f = function(args[1]);
            check(f && f->parts[0] == element, written[1],
                  "'transform(s, f)' applies a function parameter f of type @Fn<T, U> to each element of s of "
                  "type @Seq<T> (SCHEMA-085)");
        }
    } else if (name == "keys" || name == "put" || (name == "erase" && subject.tag == "map")) {
        check(subject.tag == "map", written[0], "'" + name + "' builds from a map (SCHEMA-085)");
        if (name != "keys")
            check(type(1) == subject.parts[0], written[1],
                  "'" + name + "' takes a key of the map's key type (SCHEMA-085)");
        if (name == "put")
            check(type(2) == subject.parts[1], written[2],
                  "'put(m, k, v)' stores a value of the map's value type (SCHEMA-085)");
    } else {
        check(subject.tag == "set", written[0], "'" + name + "' builds a set from a set (SCHEMA-085)");
        const auto& element = subject.parts[0];
        if (name == "insert" || name == "erase")
            check(type(1) == element, written[1],
                  "'" + name + "' takes an element of the set's element type (SCHEMA-085)");
        else if (name == "filter") {
            const auto p = function(args[1]);
            check(p && p->parts[0] == element && (p->parts[1].tag == "boolean" || p->parts[1].tag == "prop"),
                  written[1],
                  "'filter(S, p)' keeps the elements of S of type @Set<T> that a parameter p of type @Fn<T, bool> "
                  "or @Fn<T, @Prop> accepts (SCHEMA-085)");
        } else
            check(type(1) == subject, written[1], "'" + name + "' combines two sets of one type (SCHEMA-085)");
    }
    return {name, 0, std::move(args)};
}

N Encode::construction_type(const N& value) const {
    if (literal(value))
        return value.parts.empty() ? N{} : value.parts[0];
    auto subject = type_of(value.parts[0]);
    const auto& tag = value.tag;
    if (tag == "concat" || tag == "update" || tag == "reverse" || tag == "slice")
        return sequence(subject) ? N{"seq", 0, {subject.parts[0]}} : N{};
    if (tag == "transform") {
        const auto f = function(value.parts[1]);
        return f ? N{"seq", 0, {f->parts[1]}} : N{};
    }
    if (tag == "keys")
        return subject.tag == "map" ? N{"set", 0, {subject.parts[0]}} : N{};
    return subject;
}

N Encode::size_of(const N& collection, const Node& n, bool as_written) const {
    if (!construction(collection))
        return {"size", 0, {collection}};
    typed_literal(collection, n);
    if (collection.tag == "@Seq")
        return {"nat_lit", collection.parts.size() - 1};
    if (collection.tag == "concat") {
        if (!as_written)
            if (auto joined = regroup(collection))
                return size_of(*joined, n);
        return binary("add", size_of(collection.parts[0], n, as_written), size_of(collection.parts[1], n, as_written));
    }
    if (collection.tag == "slice")
        return collection.parts[1] == N{"nat_lit"} ? collection.parts[2]
                                                   : binary("natSub", collection.parts[2], collection.parts[1]);
    check(collection.tag == "update" || collection.tag == "reverse" || collection.tag == "transform", n,
          "a set or map has no size in a typed Law: it denotes its membership, not a count (SCHEMA-085)");
    return size_of(collection.parts[0], n, as_written);
}

// SCHEMA-085. The membership of a constructed set or map, placed `depth`
// guards below the position `from` at which its operands were encoded.
N Encode::membership(const N& collection, const N& key, std::size_t from, std::size_t depth, const Node& n) const {
    const auto here = [&](const N& term) {
        return shifted(term, from, depth, n);
    };
    const auto base = from + depth;
    if (sequence(type_of(collection))) {
        // `exists (@N j) { j < size(s) && s[j] == x }`, the read witnessed
        // by the conjunct before it. A sequence that reads a construction
        // (COLLECTION-001) has that conjunct lifted, and its read takes
        // the bound of each case from `lift`.
        const bool nested = reads_construction(collection);
        check(base + 1 <= kGuards, n, "more than 32 guards are in scope of one read (SCHEMA-076)");
        const N j{"ref", slots.size()};
        const auto sequence_under = under_binder(collection, slots.size(), n);
        const auto key_under = under_binder(key, slots.size(), n);
        auto bound = binary("lt", j, size_of(shifted(sequence_under, from, depth, n), n));
        if (nested)
            bound = lift(std::move(bound), base, n);
        const auto inside = conjuncts(bound);
        check(base + inside <= kGuards, n, "more than 32 guards are in scope of one read (SCHEMA-076)");
        const auto below = [&](const N& term) {
            return shifted(term, from, depth + inside, n);
        };
        auto element = read(below(sequence_under), j, nested ? awaiting() : guard_witness(base));
        auto found = lift(binary("eq", std::move(element), below(key_under)), base + inside, n);
        return {"some", 0, {N{"natural"}, binary("and", std::move(bound), std::move(found))}};
    }
    if (!construction(collection))
        return lift(binary("contains", here(collection), here(key)), base, n);
    typed_literal(collection, n);
    const auto& args = collection.parts;
    const auto& tag = collection.tag;
    // COLLECTION-003. `y == a || (y == b || ...)`, each element below the
    // negations of those before it; nothing is a key of an empty map.
    if (tag == "@Set" || tag == "@Map") {
        const auto element = [&](const auto& self, std::size_t i, std::size_t at) -> N {
            auto first = lift(binary("eq", shifted(key, from, at, n), shifted(args[i], from, at, n)), from + at, n);
            if (i + 1 == args.size())
                return first;
            auto rest = self(self, i + 1, at + conjuncts(negated(first)));
            return binary("or", std::move(first), std::move(rest));
        };
        return args.size() < 2 ? N{"bottom"} : element(element, 1, depth);
    }
    if (tag == "keys")
        return membership(args[0], key, from, depth, n);
    if (tag == "insert" || tag == "put") {
        auto first = lift(binary("eq", here(key), here(args[1])), base, n);
        auto second = membership(args[0], key, from, depth + conjuncts(negated(first)), n);
        return binary("or", std::move(first), std::move(second));
    }
    if (tag == "erase") {
        auto first = negated(lift(binary("eq", here(key), here(args[1])), base, n));
        auto second = membership(args[0], key, from, depth + conjuncts(first), n);
        return binary("and", std::move(first), std::move(second));
    }
    auto first = membership(args[0], key, from, depth, n);
    if (tag == "filter") {
        const auto deeper = depth + conjuncts(first);
        const auto p = function(args[1]);
        if (!p)
            detail::reject(n, "'filter(S, p)' takes a function parameter p (SCHEMA-085)");
        N accepted{"call", args[1].slot, {shifted(key, from, deeper, n)}};
        if (p->parts[1].tag == "boolean")
            accepted = N{"holds", 0, {std::move(accepted)}};
        return binary("and", std::move(first), lift(std::move(accepted), from + deeper, n));
    }
    const bool union_ = tag == "set_union";
    auto second = membership(args[1], key, from, depth + conjuncts(union_ ? negated(first) : first), n);
    if (tag == "set_difference")
        second = negated(second);
    return binary(union_ ? "or" : "and", std::move(first), std::move(second));
}

// SCHEMA-085, SCHEMA-076. Exactly the fact in scope that states `p`, as for
// a read written without its witness. The reader takes one witness whose
// proposition is exactly the bound, so a bound split over facts is none.
std::optional<N> Encode::witnessed(const N& p) const {
    std::optional<std::size_t> innermost;
    for (const auto& [name, index] : cases) {
        const auto fact = facts.find(name);
        if (fact != facts.end() && fact->second == p && (!innermost || index > *innermost))
            innermost = index;
    }
    if (innermost)
        return N{"case_witness", *innermost};
    std::optional<std::size_t> first;
    for (const auto& [name, index] : witnesses) {
        const auto fact = facts.find(name);
        if (fact != facts.end() && fact->second == p && (!first || index < *first))
            first = index;
    }
    if (first)
        return N{"witness", *first};
    for (std::size_t i = guards.size(); i-- > 0;)
        if (guards[i] == p)
            return guard_witness(i);
    return {};
}

// The bound a read of a constructed collection owes: its index below the
// size, or its key in the membership (SCHEMA-085).
N Encode::bound_of(const N& collection, const N& key, const Node& n, bool as_written) const {
    const auto type = type_of(collection);
    check(sequence(type) || type.tag == "map", n, "'at' reads a sequence or a map; a set has no index (SCHEMA-085)");
    if (sequence(type))
        return binary("lt", key, size_of(collection, n, as_written));
    return membership(collection, key, guards.size(), 0, n);
}

void Encode::in_scope(const N& witness, std::size_t base, const Node& n) const {
    const bool inner_guard = witness.tag == "guard_witness" && witness.slot >= base;
    const bool inner_case = witness.tag == "case_witness" && witness.slot >= cases.size();
    check(!inner_guard && !inner_case, n,
          "a read of a constructed collection is witnessed inside the comparison that holds it; state the "
          "comparison under that guard or case instead (SCHEMA-085)");
}

// SCHEMA-085. Every read of a construction in the proposition `p`, which
// stands `base` guards deep, becomes the cases of its meaning, each under
// its own condition: `(c1 ==> p[r1]) && (c2 ==> p[r2])`. Where the read's
// bound holds, exactly the cases whose condition holds apply and each
// replaces the read by its value, so the result is equivalent to `p` there;
// the bound holds wherever `p` matters because its witness encloses `p`.
N Encode::lift(N p, std::size_t base, const Node& n, bool segments) const {
    bool bound = false;
    const auto* found = innermost(p, bound);
    if (!found)
        return p;
    check(!bound, n,
          "a read of a constructed collection under a binder of the comparison that holds it; bind the read "
          "outside (SCHEMA-085)");
    const N original = *found;
    // COLLECTION-001. A read that awaits its witness holds the fact that
    // states its bound: that fact encloses the comparison like any witness.
    const auto& held = original.parts[2];
    in_scope(awaits(original) && !held.parts.empty() ? held.parts[0] : held, base, n);
    const auto joined = regroup(original.parts[0]);
    const auto& collection = joined ? *joined : original.parts[0];
    typed_literal(collection, n);
    const auto& tag = collection.tag;
    const auto move = [&](const N& term, std::size_t by) {
        return shifted(term, base, by, n);
    };
    std::vector<N> arms;
    // Case `j` stands below the `j` cases before it; its value below its
    // own condition as well.
    const auto arm = [&](std::optional<N> condition, const auto& value) {
        const auto before = arms.size() + (condition ? conjuncts(*condition) : 0);
        const auto instance = [&](std::size_t by) {
            auto body = move(p, by);
            substitute(body, move(original, by), value(by));
            return body;
        };
        // COLLECTION-001. A read whose collection or index held this one
        // owes its own bound in this case; that bound joins the condition.
        std::vector<N> bounds;
        auto trial = instance(before);
        resolve_reads(trial, base + before, std::numeric_limits<std::size_t>::max(), bounds, n);
        const auto deeper = before + bounds.size();
        check(base + deeper <= kGuards, n, "more than 32 guards are in scope of one read (SCHEMA-076)");
        auto body = instance(deeper);
        bounds.clear();
        resolve_reads(body, base + before, base + deeper, bounds, n);
        for (auto& owed : bounds)
            condition = condition ? binary("and", std::move(*condition), std::move(owed)) : std::move(owed);
        body = lift(std::move(body), base + deeper, n, segments);
        arms.push_back(condition ? binary("imp", std::move(*condition), std::move(body)) : std::move(body));
    };
    const auto& args = collection.parts;
    const auto index = [&](std::size_t by) {
        return move(original.parts[1], by);
    };
    const auto& witness = original.parts[2];
    if (tag == "concat") {
        // COLLTERM-005, SCHEMA-067. Below a segment's own bound, read
        // a single segment just as substitution of its value does. Keep
        // the original index for the fallback and the local guard for
        // the mirrored read. A nested construction still owes its cases.
        const auto segment = [&](std::size_t depth, const N& operand, const N& at, N within) {
            if (segments && (operand.tag == "reverse" || operand.tag == "update") && operand.parts[0].tag == "ref") {
                const auto& source = operand.parts[0];
                check(base + depth < kGuards, n, "more than 32 guards are in scope of one read (SCHEMA-076)");
                const auto otherwise = read(source, at, std::move(within));
                if (operand.tag == "update")
                    return N{
                        "choice",
                        0,
                        {binary("eq", at, operand.parts[1]), shifted(operand.parts[2], base + depth, 1, n), otherwise}};
                auto mirror = binary("natSub", size_of(source, n), binary("add", at, N{"nat_lit", 1}));
                auto inside = binary("lt", mirror, size_of(source, n));
                auto first = read(source, shifted(std::move(mirror), base + depth, 1, n), guard_witness(base + depth));
                return N{"choice", 0, {std::move(inside), std::move(first), otherwise}};
            }
            return read(operand, at, std::move(within));
        };
        const auto length = [&](std::size_t by) {
            return size_of(move(args[0], by), n);
        };
        arm(binary("lt", index(0), length(0)),
            [&](std::size_t d) { return segment(d, move(args[0], d), index(d), guard_witness(base)); });
        // The second conjunct of the condition stands below the first.
        auto beyond = binary("natSub", index(2), length(2));
        arm(binary("and", negated(binary("lt", index(1), length(1))),
                   binary("lt", std::move(beyond), size_of(move(args[1], 2), n))),
            [&](std::size_t d) {
                return segment(d, move(args[1], d), binary("natSub", index(d), length(d)), guard_witness(base + 2));
            });
    } else if (tag == "update" || tag == "put") {
        arm(binary("eq", index(0), move(args[1], 0)), [&](std::size_t d) { return move(args[2], d); });
        auto other = negated(binary("eq", index(1), move(args[1], 1)));
        if (tag == "update")
            arm(std::move(other), [&](std::size_t d) { return read(move(args[0], d), index(d), witness); });
        else {
            const auto inner = 1 + conjuncts(other);
            auto present = membership(args[0], original.parts[1], base, inner, n);
            arm(binary("and", std::move(other), std::move(present)),
                [&](std::size_t d) { return read(move(args[0], d), index(d), guard_witness(base + inner)); });
        }
    } else if (tag == "reverse") {
        const auto mirrored = [&](std::size_t by) {
            return binary("natSub", size_of(move(args[0], by), n), binary("add", index(by), N{"nat_lit", 1}));
        };
        arm(binary("lt", mirrored(0), size_of(move(args[0], 0), n)),
            [&](std::size_t d) { return read(move(args[0], d), mirrored(d), guard_witness(base)); });
    } else if (tag == "slice") {
        // Where the slice is defined, `b + j < e <= size(s)` holds below
        // its size, so the condition only names the operand's bound.
        const auto offset = [&](std::size_t by) {
            return args[1] == N{"nat_lit"} ? index(by) : binary("add", move(args[1], by), index(by));
        };
        arm(binary("lt", offset(0), size_of(move(args[0], 0), n)),
            [&](std::size_t d) { return read(move(args[0], d), offset(d), guard_witness(base)); });
    } else if (tag == "transform") {
        arm(std::nullopt,
            [&](std::size_t d) { return N{"call", args[1].slot, {read(move(args[0], d), index(d), witness)}}; });
    } else if (tag == "@Seq") {
        // COLLECTION-003. Element `k` under `i == k`; an empty literal has
        // no case, and no read of it is ever defined.
        for (std::size_t k = 1; k < args.size(); ++k)
            arm(binary("eq", index(k - 1), N{"nat_lit", k - 1}), [&](std::size_t d) { return move(args[k], d); });
    } else if (tag != "@Map") {
        check(tag == "erase", n, "only a sequence or a map is read at an index or key (SCHEMA-085)");
        arm(membership(args[0], original.parts[1], base, 0, n),
            [&](std::size_t d) { return read(move(args[0], d), index(d), guard_witness(base)); });
    }
    if (arms.empty())
        return N{"top"};
    auto result = std::move(arms.front());
    for (std::size_t k = 1; k < arms.size(); ++k)
        result = binary("and", std::move(result), std::move(arms[k]));
    return result;
}

// COLLECTION-001. The bound a read owes as it is written `depth` guards
// deep: its index below the size of the sequence, or its key in the map,
// with the size and the membership of a constructed collection and the
// cases of each constructed collection that the bound reads.
N Encode::read_bound(const N& collection, const N& key, std::size_t depth, const Node& n, bool as_written) const {
    const auto type = type_of(collection);
    check(sequence(type) || type.tag == "map", n, "'at' reads a sequence or a map; a set has no index (SCHEMA-085)");
    if (sequence(type))
        return lift(binary("lt", key, size_of(collection, n, as_written)), depth, n);
    return membership(collection, key, depth, 0, n);
}

// COLLECTION-001. The premise, branch case or guards from position `k` on
// that state the bound of the read of `collection` at `key` as it was
// written there, `k` guards deep: the innermost case, else the first
// premise, else the innermost guards. An explicit witness `name` must
// state it itself.
std::optional<N> Encode::stated(const N& collection, const N& key, const Node* name, const Node& n,
                                bool as_written) const {
    const auto known = [&](const std::string& fact, const N& lifted) {
        const auto found = facts.find(fact);
        return found != facts.end() && found->second == lifted;
    };
    std::optional<N> guard;
    // A fact written `k` guards deep names no guard at or beyond `k`.
    const auto lowest = std::max(guarded_below(collection), guarded_below(key));
    for (auto k = lowest; k <= guards.size() && k < kGuards; ++k) {
        const auto lifted = read_bound(collection, key, k, n, as_written);
        if (name) {
            if (known(name->text, lifted))
                return cases.contains(name->text) ? N{"case_witness", cases.at(name->text)}
                                                  : N{"witness", witnesses.at(name->text)};
            continue;
        }
        std::optional<std::size_t> innermost;
        for (const auto& [fact, index] : cases)
            if (known(fact, lifted) && (!innermost || index > *innermost))
                innermost = index;
        if (innermost)
            return N{"case_witness", *innermost};
        std::optional<std::size_t> first;
        for (const auto& [fact, index] : witnesses)
            if (known(fact, lifted) && (!first || index < *first))
                first = index;
        if (first)
            return N{"witness", *first};
        std::vector<N> pieces;
        split(lifted, pieces);
        if (k + pieces.size() <= guards.size() &&
            std::equal(pieces.begin(), pieces.end(), guards.begin() + static_cast<std::ptrdiff_t>(k)))
            guard = guard_witness(k + pieces.size() - 1);
    }
    return guard;
}

// COLLECTION-001. A read whose collection or index reads a constructed
// collection owes its bound as written, stated in scope. Its witness is the
// bound in the condition of each case that `lift` writes for the reads it
// holds, once no constructed collection is read in its operands any more.
N Encode::dependent_read(N value, const Node& n) const {
    const Node* name = value.parts.size() == 3 ? &n[0][2] : nullptr;
    auto fact = stated(value.parts[0], value.parts[1], name, n, false);
    if (!fact && sequence(type_of(value.parts[0])))
        fact = stated(value.parts[0], value.parts[1], name, n, true);
    check(fact.has_value(), n,
          name ? "missing or mismatched proof of the bound of this read (COLLECTION-001)"
               : "this read of a collection read from a constructed collection needs its bound in scope as written, "
                 "such as 'j < size(c[i])': name a premise, bind a branch case or guard it with '==>', '&&' or '?:' "
                 "(COLLECTION-001)");
    value.parts.resize(2);
    value.parts.push_back(awaiting(std::move(fact)));
    return value;
}

// COLLECTION-001. Each read in `t` that awaits its witness and whose
// operands read no construction any more, innermost first, takes the guard
// at `next` onward; its bound joins the condition of the case. A bound
// that names a guard at or below `limit` lies inside the comparison.
void Encode::resolve_reads(N& t, std::size_t next, std::size_t limit, std::vector<N>& bounds, const Node& n) const {
    for (auto& part : t.parts)
        resolve_reads(part, next, limit, bounds, n);
    // A read of a construction is left to `lift`, which writes its cases.
    if (!awaits(t) || construction(t.parts[0]) || reads_construction(t.parts[0]) || reads_construction(t.parts[1]) ||
        holds_awaiting(t.parts[0]) || holds_awaiting(t.parts[1]))
        return;
    auto bound = read_bound(t.parts[0], t.parts[1], 0, n);
    const auto& fact = t.parts[2].parts;
    const bool inner = !fact.empty() && ((fact[0].tag == "guard_witness" && fact[0].slot >= limit) ||
                                         (fact[0].tag == "case_witness" && fact[0].slot >= cases.size()));
    check(!inner && guarded_below(bound) <= limit, n,
          "a read of a collection read from a constructed collection is witnessed inside the comparison that holds "
          "it; state the comparison under that guard or case instead (COLLECTION-001)");
    // Reads that owe one bound share the guard that states it.
    const auto known = std::ranges::find(bounds, bound);
    const auto position = static_cast<std::size_t>(std::ranges::distance(bounds.begin(), known));
    check(next + position < kGuards, n, "more than 32 guards are in scope of one read (SCHEMA-076)");
    t.parts[2] = guard_witness(next + position);
    if (known == bounds.end())
        bounds.push_back(std::move(bound));
}

// SCHEMA-085, CXXTYPE-016. Equality with a construction is extensional:
// equal sizes and reads for sequences, equal membership for sets, and for
// maps equal membership and equal values at every common key.
N Encode::extensional(const N& written_a, const N& written_b, const Node& n) const {
    const auto left = type_of(written_a);
    const auto right = type_of(written_b);
    const bool sequences = sequence(left) && sequence(right) && left.parts[0] == right.parts[0];
    check(sequences || (left == right && (left.tag == "set" || left.tag == "map")), n,
          "'==' compares collections of one type (SCHEMA-085)");
    const auto from = guards.size();
    const N key{"ref", slots.size()};
    // Under the variable of the comparison each operand's own variables
    // take the next slot.
    const auto a = under_binder(written_a, slots.size(), n);
    const auto b = under_binder(written_b, slots.size(), n);
    const auto move = [&](const N& term, std::size_t by) {
        return shifted(term, from, by, n);
    };
    // COLLECTION-001. An operand that reads a constructed collection has no
    // single proposition as the bound of its read: the read awaits the
    // bound of each case that `lift` writes.
    const auto element = [&](const N& operand, std::size_t by, std::size_t guard) {
        return read(move(operand, by), key, reads_construction(operand) ? awaiting() : guard_witness(from + guard));
    };
    if (left.tag == "set")
        return {
            "all", 0, {left.parts[0], binary("iff", membership(a, key, from, 0, n), membership(b, key, from, 0, n))}};
    if (sequences) {
        auto lengths = lift(binary("eq", size_of(written_a, n), size_of(written_b, n)), from, n);
        const auto first = conjuncts(lengths);
        auto below_a = lift(binary("lt", key, size_of(move(a, first), n)), from + first, n);
        const auto second = first + conjuncts(below_a);
        auto below_b = lift(binary("lt", key, size_of(move(b, second), n)), from + second, n);
        const auto deeper = second + conjuncts(below_b);
        check(from + deeper <= kGuards, n, "more than 32 guards are in scope of one read (SCHEMA-076)");
        // Two concatenations compare their ordered segments. Mixed
        // constructions need the full case expansion over both operands.
        auto values = lift(binary("eq", element(a, deeper, first), element(b, deeper, second)), from + deeper, n,
                           a.tag == "concat" && b.tag == "concat");
        auto bounds = binary("and", std::move(below_a), std::move(below_b));
        return binary("and", std::move(lengths),
                      N{"all", 0, {N{"natural"}, binary("imp", std::move(bounds), std::move(values))}});
    }
    auto domain = binary("iff", membership(a, key, from, 0, n), membership(b, key, from, 0, n));
    auto in_a = membership(a, key, from, 1, n);
    const auto after_a = 1 + conjuncts(in_a);
    auto in_b = membership(b, key, from, after_a, n);
    const auto deeper = after_a + conjuncts(in_b);
    check(from + deeper <= kGuards, n, "more than 32 guards are in scope of one read (SCHEMA-076)");
    auto values = lift(binary("eq", element(a, deeper, 1), element(b, deeper, after_a)), from + deeper, n);
    auto common = binary("imp", binary("and", std::move(in_a), std::move(in_b)), std::move(values));
    return {"all", 0, {left.parts[0], binary("and", std::move(domain), std::move(common))}};
}

N Encode::equality(N a, N b, const Node& n) const {
    a = empty_of(std::move(a), type_of(b));
    b = empty_of(std::move(b), type_of(a));
    typed_literal(a, n);
    typed_literal(b, n);
    a = boolean_term(std::move(a), type_of(b));
    b = boolean_term(std::move(b), type_of(a));
    if (construction(a) || construction(b))
        return extensional(a, b, n);
    return lift(binary("eq", std::move(a), std::move(b)), guards.size(), n);
}

// SCHEMA-085. A construction stays only under an observation or another
// construction; a comparison or membership resolves the reads it holds.
// Under any other node it is the collection term it denotes (RFC 0068).
N Encode::settled(N value, const Node& n) const {
    if (construction(value) || construction_read(value))
        return value;
    for (auto& part : value.parts)
        if (construction(part))
            part = collection_value(part, n);
    const auto& tag = value.tag;
    const bool predicate = (tag == "call" || tag == "invoke" || tag == "result_call") && type_of(value).tag == "prop";
    if (tag == "eq" || tag == "heq" || tag == "lt" || tag == "le" || tag == "contains" || tag == "holds" || predicate)
        return lift(std::move(value), guards.size(), n);
    if (tag == "imp" || tag == "and" || tag == "or" || tag == "iff" || tag == "all" || tag == "some")
        check(!reads_construction(value), n,
              "a read of a constructed collection stands in a comparison or a membership (SCHEMA-085)");
    return value;
}
} // namespace cppl::driver::math

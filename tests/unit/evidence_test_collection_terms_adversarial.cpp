// SPEC: COLLTERM-001 to COLLTERM-012 (RFC 0068), SCHEMA-028, SCHEMA-076.
// A certificate is hostile input. Every way a collection term, or an
// observation of one, can be outside its typing judgment is refused by
// name; the bounds on the size of a term and on the work of reading one
// hold; and no single-node mutation of a well-formed term is read as the
// term it was made from.
#include "cppl/artifact/collection_terms.hpp"
#include "cppl/artifact/evidence.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <expected>
#include <functional>
#include <string>
#include <utility>
#include <vector>

namespace {
namespace a = cppl::artifact;
using N = a::SchemaNode;

N ref(std::size_t slot) {
    return {"ref", slot};
}

N two(const char* tag, N x, N y) {
    return {tag, 0, {std::move(x), std::move(y)}};
}

N eq(N x, N y) {
    return two("eq", std::move(x), std::move(y));
}

N lt(N x, N y) {
    return two("lt", std::move(x), std::move(y));
}

N imp(N p, N q) {
    return two("imp", std::move(p), std::move(q));
}

N conj(N p, N q) {
    return two("and", std::move(p), std::move(q));
}

N disj(N p, N q) {
    return two("or", std::move(p), std::move(q));
}

N add(N x, N y) {
    return two("add", std::move(x), std::move(y));
}

N contains(N collection, N key) {
    return two("contains", std::move(collection), std::move(key));
}

N size(N sequence) {
    return {"size", 0, {std::move(sequence)}};
}

N lit(std::size_t value) {
    return {"nat_lit", value};
}

N negated(N p) {
    return imp(std::move(p), N{"bottom"});
}

// A read whose bound is the guard at `guard` of those in scope (SCHEMA-076).
N read(N collection, N key, std::size_t guard) {
    return {"at", 0, {std::move(collection), std::move(key), N{"guard_witness", guard}}};
}

// A sequence read as the reader states it: under the bound its typing
// judgment asks for.
N at(const N& sequence, const N& index) {
    return {"at", 0, {sequence, index, lt(index, size(sequence))}};
}

N function(const N& parameter, N body) {
    return {"lambda", 0, {N{"params", 0, {parameter}}, std::move(body)}};
}

N within(N guard, N body) {
    return two("within", std::move(guard), std::move(body));
}

// The three forms in their wire shape. The read function of a segment
// binds `binder`; a set or map term binds the slot its body mentions.
N segment(const N& length, std::size_t binder, N body) {
    return {"segment", 0, {length, function(N{"natural"}, within(lt(ref(binder), length), std::move(body)))}};
}

N sequence_of(const N& element, std::vector<N> segments) {
    N term{"sequence_of", 0, {element}};
    for (auto& part : segments)
        term.parts.push_back(std::move(part));
    return term;
}

N set_of(const N& element, N predicate) {
    return {"set_of", 0, {element, function(element, std::move(predicate))}};
}

N map_of(const N& key, const N& value, const N& domain, N body) {
    return {"map_of", 0, {key, value, function(key, domain), function(key, within(domain, std::move(body)))}};
}

N statement(const std::vector<N>& context, N goal) {
    return {"law", 0, {N{"context", 0, context}, N{"given"}, std::move(goal), N{"direct"}}};
}

std::string law(const std::vector<N>& context, N goal) {
    return a::encode_schema(statement(context, std::move(goal)));
}

// A certificate as its bytes, without the bounds the encoder keeps.
std::string wire(const N& n) {
    std::string out = " (" + n.tag + " " + std::to_string(n.slot);
    for (const auto& part : n.parts)
        out += wire(part);
    return out + ")";
}

// Why the reader refuses a Law over `context` with this goal: nothing when
// it reads it.
std::string refusal(const std::vector<N>& context, N goal) {
    const auto claim = a::reduce_schema(law(context, std::move(goal)), {});
    return claim ? std::string{} : claim.error();
}

// The goal of a Law over `context` as the reader reads it.
std::expected<N, std::string> reading(const std::vector<N>& context, N goal) {
    auto result = a::expanded_schema(law(context, std::move(goal)), {}, {});
    if (!result)
        return std::unexpected(result.error());
    return std::move(result->statement.parts[2]);
}

// Every node of `n` by the child positions that lead to it.
void positions(const N& n, std::vector<std::size_t>& here, std::vector<std::vector<std::size_t>>& out) {
    out.push_back(here);
    for (std::size_t child = 0; child < n.parts.size(); ++child) {
        here.push_back(child);
        positions(n.parts[child], here, out);
        here.pop_back();
    }
}

// What a hostile writer changes in one node: its slot, its tag, its last
// part, which is dropped or, for a leaf, added, and its last part once
// more. Returns whether the node changed.
bool mutate(N& n, std::size_t kind) {
    if (kind == 0)
        ++n.slot;
    else if (kind == 1)
        n.tag += "x";
    else if (kind == 2 && n.parts.empty())
        n.parts.push_back(N{"top"});
    else if (kind == 2)
        n.parts.pop_back();
    else if (n.parts.empty())
        return false;
    else
        n.parts.push_back(N{n.parts.back()});
    return true;
}

// The single-node mutations of `term` that the reader of `goal(term)`
// neither refuses nor reads differently from the original.
std::size_t unnoticed(const std::vector<N>& context, const N& term, const std::function<N(const N&)>& goal) {
    const auto original = reading(context, goal(term));
    CPPL_CHECK(original.has_value());
    std::vector<std::vector<std::size_t>> nodes;
    std::vector<std::size_t> here;
    positions(term, here, nodes);
    std::size_t count = 0;
    for (const auto& position : nodes)
        for (std::size_t kind = 0; kind < 4; ++kind) {
            auto mutant = term;
            auto* node = &mutant;
            for (const auto child : position)
                node = &node->parts[child];
            if (!mutate(*node, kind))
                continue;
            const auto mutated = reading(context, goal(mutant));
            if (mutated && *mutated == *original)
                ++count;
        }
    return count;
}

const N natural{"natural"}, integer{"integer"}, rigid{"rigid", 0}, sort{"sort"}, top{"top"}, bottom{"bottom"};
const N elements{"seq", 0, {rigid}}, naturals{"set", 0, {natural}}, table{"map", 0, {natural, natural}};

// `T`, a sequence of `T` at slot 1, a natural at 2, a value of `T` at 3, a
// natural at 4 and an integer at 5. A term that stands here binds slot 6.
const std::vector<N> sequences{sort, elements, natural, rigid, natural, integer};

// A set of naturals at slot 0, a natural at 1, a proposition about a
// natural at 2 and an integer at 3. A term that stands here binds slot 4.
const std::vector<N> sets{naturals, natural, N{"fn", 0, {natural, N{"prop"}}}, integer};

// A map between naturals at slot 0, three naturals at 1 to 3 and an
// integer at 4. A term that stands here binds slot 5.
const std::vector<N> maps{table, natural, natural, natural, integer};

// The term that reads the sequence of `sequences` in order `count` times,
// written where `guards` guards are in scope.
N repeated(std::size_t count, std::size_t guards) {
    const N whole = ref(1);
    return sequence_of(rigid, std::vector<N>(count, segment(size(whole), 6, read(whole, ref(6), guards))));
}

// An observation of a sequence term of `sequences`: its size.
N sized(N term) {
    return eq(size(std::move(term)), ref(4));
}

const std::string malformed_sequence = "malformed sequence term";
const std::string unbounded_read = "missing or mismatched index proof";
} // namespace

// COLLTERM-001. A sequence term is read in its wire shape alone: an element
// type, then segments, each a length and a function of one natural whose
// body stands under `within`.
CPPL_TEST(a_sequence_term_outside_its_wire_shape_is_refused) {
    const N s = ref(1), x = ref(3);
    const auto good = segment(size(s), 6, read(s, ref(6), 0));
    CPPL_CHECK_EQ(refusal(sequences, sized(sequence_of(rigid, {good, good}))), std::string{});
    const auto with = [&](const std::function<void(N&)>& change) {
        auto part = segment(size(s), 6, x);
        change(part);
        return refusal(sequences, sized(sequence_of(rigid, {part})));
    };
    // A part that is no segment, and the element type stated twice.
    CPPL_CHECK_EQ(refusal(sequences, sized(sequence_of(rigid, {lit(3)}))), malformed_sequence);
    CPPL_CHECK_EQ(refusal(sequences, sized(sequence_of(rigid, {rigid, good}))), malformed_sequence);
    // A segment with a part too many, a slot, or a function with one.
    CPPL_CHECK_EQ(with([](N& part) { part.parts.push_back(lit(0)); }), malformed_sequence);
    CPPL_CHECK_EQ(with([](N& part) { part.slot = 1; }), malformed_sequence);
    CPPL_CHECK_EQ(with([](N& part) { part.parts[1].slot = 1; }), malformed_sequence);
    // A read function without `within`, of an integer, and of two naturals.
    CPPL_CHECK_EQ(with([&](N& part) { part.parts[1] = function(natural, x); }), malformed_sequence);
    CPPL_CHECK_EQ(with([](N& part) { part.parts[1].parts[0].parts[0] = integer; }), malformed_sequence);
    CPPL_CHECK_EQ(with([](N& part) { part.parts[1].parts[0].parts.push_back(natural); }), malformed_sequence);
    // A body under an implication, which guards as `within` does but is no
    // part of a term.
    CPPL_CHECK_EQ(with([](N& part) { part.parts[1].parts[1].tag = "imp"; }), malformed_sequence);
    // A term with a slot, and a term without an element type.
    auto slotted = sequence_of(rigid, {good});
    slotted.slot = 1;
    CPPL_CHECK_EQ(refusal(sequences, sized(slotted)), malformed_sequence);
    CPPL_CHECK_EQ(refusal(sequences, sized(N{"sequence_of"})), malformed_sequence);
}

// COLLTERM-001. The guard of a segment is its own bound, the body reads
// only under that bound and has the element type, and the length is a
// natural.
CPPL_TEST(a_segment_is_checked_against_its_bound_and_its_element_type) {
    const N s = ref(1), c = ref(6), x = ref(3);
    const auto one = [](N part) {
        return refusal(sequences, sized(sequence_of(rigid, {std::move(part)})));
    };
    const auto guarded = [&](N guard) {
        return N{"segment", 0, {size(s), function(natural, within(std::move(guard), read(s, c, 0)))}};
    };
    CPPL_CHECK_EQ(one(segment(x, 6, x)), std::string("expected a natural segment length"));
    // A guard one beyond the length, one that allows the length itself and
    // the bound of something else.
    const std::string wrong_bound = "segment guard is not its bound";
    CPPL_CHECK_EQ(one(guarded(lt(c, add(size(s), lit(1))))), wrong_bound);
    CPPL_CHECK_EQ(one(guarded(two("le", c, size(s)))), wrong_bound);
    CPPL_CHECK_EQ(one(guarded(lt(c, ref(4)))), wrong_bound);
    // A length one beyond the sequence the body reads: the guard is the
    // bound of the segment, but no bound of that read.
    CPPL_CHECK_EQ(one(segment(add(size(s), lit(1)), 6, read(s, c, 0))), unbounded_read);
    // A body of another type than the element type, in both directions.
    const std::string wrong_element = "segment body has a different element type";
    CPPL_CHECK_EQ(one(segment(ref(4), 6, c)), wrong_element);
    const auto numbers = sequence_of(natural, {segment(size(s), 6, read(s, c, 0))});
    CPPL_CHECK_EQ(refusal(sequences, sized(numbers)), wrong_element);
    // A segment of length 0, which the normal form drops, is checked first.
    CPPL_CHECK_EQ(one(segment(lit(0), 6, ref(4))), wrong_element);
    CPPL_CHECK_EQ(one(segment(lit(0), 6, read(s, c, 0))), unbounded_read);
    // An element type no sequence has.
    const std::string wrong_type = "invalid collection element";
    CPPL_CHECK_EQ(refusal(sequences, sized(sequence_of(naturals, {}))), wrong_type);
    CPPL_CHECK_EQ(refusal(sequences, sized(sequence_of(N{"prop"}, {}))), wrong_type);
}

// COLLTERM-002. The predicate of a set term decides as the guard of a
// choice does and is bounded by its syntax: nothing infinite is a set.
CPPL_TEST(a_set_term_needs_a_decidable_bounded_predicate) {
    const N p = ref(0), k = ref(1), c = ref(4);
    const auto member = [&](N term) {
        return refusal(sets, contains(std::move(term), k));
    };
    CPPL_CHECK_EQ(member(set_of(natural, disj(contains(p, c), eq(c, k)))), std::string{});
    const std::string malformed = "malformed set term";
    const auto empty = function(natural, bottom);
    CPPL_CHECK_EQ(member(N{"set_of", 0, {natural}}), malformed);
    CPPL_CHECK_EQ(member(N{"set_of", 0, {natural, bottom}}), malformed);
    CPPL_CHECK_EQ(member(N{"set_of", 0, {natural, function(integer, bottom)}}), malformed);
    CPPL_CHECK_EQ(member(N{"set_of", 0, {natural, empty, empty}}), malformed);
    // A proposition about the element that nothing decides.
    const std::string undecided = "expected a decidable guard";
    CPPL_CHECK_EQ(member(set_of(natural, conj(contains(p, c), N{"call", 2, {c}}))), undecided);
    CPPL_CHECK_EQ(member(set_of(natural, conj(contains(p, c), N{"all", 0, {natural, top}}))), undecided);
    // Equality at a rigid type decides nothing either.
    CPPL_CHECK_EQ(refusal(sequences, contains(set_of(rigid, eq(ref(6), ref(3))), ref(3))), undecided);
    // Every natural, the complement of a set, the naturals below one, a
    // union with them, and those equal to their own successor.
    const std::string unbounded = "set term predicate is not bounded";
    CPPL_CHECK_EQ(member(set_of(natural, top)), unbounded);
    CPPL_CHECK_EQ(member(set_of(natural, negated(contains(p, c)))), unbounded);
    CPPL_CHECK_EQ(member(set_of(natural, lt(c, k))), unbounded);
    CPPL_CHECK_EQ(member(set_of(natural, disj(contains(p, c), lt(c, k)))), unbounded);
    CPPL_CHECK_EQ(member(set_of(natural, eq(c, add(c, lit(1))))), unbounded);
    // The naturals that are members of the set a function gives for them.
    const std::vector<N> families{N{"fn", 0, {natural, naturals}}, natural};
    const auto selected = set_of(natural, contains(N{"call", 0, {ref(2)}}, ref(2)));
    CPPL_CHECK_EQ(refusal(families, contains(selected, ref(1))), unbounded);
}

// SCHEMA-028. Membership of a rigid element decides only through the
// reflected equality of its type, which this statement does not have.
CPPL_TEST(a_set_term_over_a_rigid_type_needs_its_reflected_equality) {
    const N members{"set", 0, {rigid}};
    const std::vector<N> context{sort, members, members, rigid};
    const auto joined = set_of(rigid, disj(contains(ref(1), ref(4)), contains(ref(2), ref(4))));
    CPPL_CHECK_EQ(refusal(context, contains(joined, ref(3))), std::string("missing reflected key equality"));
}

// COLLTERM-003. A map term has a decidable bounded domain, a value function
// that stands under exactly that domain and reads only what the domain
// allows, and values of its value type.
CPPL_TEST(a_map_term_needs_a_finite_domain_and_a_guarded_value) {
    const N m = ref(0), k = ref(1), v = ref(2), c = ref(5);
    const auto member = [&](N term) {
        return refusal(maps, contains(std::move(term), k));
    };
    const auto known = contains(m, c);
    const auto keys = function(natural, known);
    CPPL_CHECK_EQ(member(map_of(natural, natural, known, read(m, c, 0))), std::string{});
    const std::string malformed = "malformed map term";
    CPPL_CHECK_EQ(member(N{"map_of", 0, {natural, natural, keys}}), malformed);
    CPPL_CHECK_EQ(member(N{"map_of", 0, {natural, natural, keys, function(natural, v)}}), malformed);
    CPPL_CHECK_EQ(member(N{"map_of", 0, {natural, natural, keys, function(natural, imp(known, v))}}), malformed);
    CPPL_CHECK_EQ(member(N{"map_of", 0, {natural, natural, function(integer, bottom), function(natural, v)}}),
                  malformed);
    auto doubled = map_of(natural, natural, known, v);
    doubled.parts.push_back(N{doubled.parts.back()});
    CPPL_CHECK_EQ(member(doubled), malformed);
    const auto undecided = map_of(natural, natural, conj(known, N{"all", 0, {natural, top}}), v);
    CPPL_CHECK_EQ(member(undecided), std::string("expected a decidable guard"));
    // Every natural as a key, and every natural outside a map.
    const std::string unbounded = "map term domain is not bounded";
    CPPL_CHECK_EQ(member(map_of(natural, natural, top, v)), unbounded);
    CPPL_CHECK_EQ(member(map_of(natural, natural, negated(known), v)), unbounded);
    // A value function that stands under another guard than the domain.
    const N unguarded{"map_of", 0, {natural, natural, keys, function(natural, within(top, v))}};
    CPPL_CHECK_EQ(member(unguarded), std::string("map term guard is not its domain"));
    // The domain is the key `k` alone, and the value reads the map at it:
    // being that key is no membership in the map.
    const auto outside = map_of(natural, natural, eq(c, k), read(m, c, 0));
    CPPL_CHECK_EQ(member(outside), std::string("missing or mismatched membership proof"));
    const auto mistyped = map_of(natural, natural, known, ref(4));
    CPPL_CHECK_EQ(member(mistyped), std::string("map term value has a different type"));
    CPPL_CHECK_EQ(member(map_of(natural, naturals, bottom, m)), std::string("invalid map value"));
}

// COLLTERM-005, COLLTERM-008 to COLLTERM-011. An observation is checked
// against the term it observes: the index, the key and the other side of
// an equality have the types of the term, and a read stands under the
// bound or the domain of the whole term, nothing else.
CPPL_TEST(an_observation_is_checked_against_the_term_it_observes) {
    const N s = ref(1), i = ref(2), x = ref(3), z = ref(5);
    const auto under = [&](N bound, const N& index) {
        return refusal(sequences, imp(std::move(bound), eq(read(repeated(2, 1), index, 0), x)));
    };
    CPPL_CHECK_EQ(under(lt(i, size(repeated(2, 0))), i), std::string{});
    CPPL_CHECK_EQ(under(lt(z, size(repeated(2, 0))), z), std::string("expected natural sequence index"));
    // One beyond the size of the term, and the size of one of its parts.
    CPPL_CHECK_EQ(under(lt(i, add(size(repeated(2, 0)), lit(1))), i), unbounded_read);
    CPPL_CHECK_EQ(under(lt(i, size(s)), i), unbounded_read);
    // A term of one segment computes its read only under its own bound.
    const auto constant = sequence_of(rigid, {segment(size(s), 6, x)});
    CPPL_CHECK_EQ(refusal(sequences, imp(lt(i, size(constant)), eq(read(constant, i, 0), x))), std::string{});
    CPPL_CHECK_EQ(refusal(sequences, imp(lt(i, lit(5)), eq(read(constant, i, 0), x))), unbounded_read);

    const N m = ref(0), q = ref(3), c = ref(5);
    const auto copy = [&](std::size_t guards) {
        return map_of(natural, natural, contains(m, c), read(m, c, guards));
    };
    const auto value = [&](N guard, const N& key) {
        return refusal(maps, imp(std::move(guard), eq(read(copy(1), key, 0), ref(2))));
    };
    CPPL_CHECK_EQ(value(contains(copy(0), q), q), std::string{});
    CPPL_CHECK_EQ(value(contains(m, ref(4)), ref(4)), std::string("map key type mismatch"));
    // A fact that implies the domain is not the domain.
    const auto wider = map_of(natural, natural, disj(eq(c, ref(1)), contains(m, c)), ref(2));
    CPPL_CHECK_EQ(refusal(maps, imp(contains(m, q), eq(read(wider, q, 0), ref(2)))),
                  std::string("missing or mismatched membership proof"));

    // Nothing is a member of the empty set of naturals, and an integer is
    // not even asked.
    const auto none = set_of(natural, bottom);
    CPPL_CHECK_EQ(refusal(sets, contains(none, ref(1))), std::string{});
    CPPL_CHECK_EQ(refusal(sets, contains(none, ref(3))), std::string("membership type mismatch"));
    CPPL_CHECK_EQ(refusal(sets, eq(none, sequence_of(natural, {}))),
                  std::string("equality operands have different types"));
}

// COLLTERM-009. A claim that two sequences are equal which differ at one
// position is read as its obligation at every position, and that position
// is in it: the reader assumes nothing about the element written there.
CPPL_TEST(an_equality_of_sequences_that_differ_at_one_position_keeps_that_position) {
    const N s = ref(1), x = ref(3), j = ref(4), key = ref(6);
    const auto written = a::construction_term("update", {{s, elements}, {j, natural}, {x, rigid}}, {6, 0});
    CPPL_CHECK(written.has_value());
    const auto below = lt(key, size(s));
    const N there{"choice", 0, {eq(key, j), x, at(s, key)}};
    const N reads{"all", 0, {natural, imp(conj(below, below), eq(there, at(s, key)))}};
    const auto claim = reading(sequences, eq(*written, s));
    CPPL_CHECK(claim && *claim == conj(eq(size(s), size(s)), reads));
}

// Forms of the collection calculus where no term or proposition of that
// form exists, and forms it does not have.
CPPL_TEST(stray_and_unknown_collection_forms_are_refused) {
    const std::string stray = "expected a formal proposition";
    CPPL_CHECK_EQ(refusal(sequences, within(top, top)), stray);
    CPPL_CHECK_EQ(refusal(sequences, sequence_of(rigid, {})), stray);
    CPPL_CHECK_EQ(refusal(sequences, eq(segment(ref(4), 6, ref(6)), ref(4))), stray);
    CPPL_CHECK_EQ(refusal(sequences, sized(N{"list_of", 0, {rigid}})), stray);
    CPPL_CHECK_EQ(refusal(sets, contains(N{"bag_of", 0, {natural, function(natural, bottom)}}, ref(1))), stray);
}

// COLLTERM-001. A term holds at most 64 segments: on the wire, where the
// encoder and the parser agree, in a term that was never parsed, and in
// the normal form of a term that had fewer.
CPPL_TEST(the_segment_bound_holds_on_the_wire_and_after_normalization) {
    const std::vector<N> context{natural};
    const auto small = segment(lit(1), 1, lit(7));
    const auto of = [](std::size_t count, const N& part) {
        return eq(size(sequence_of(natural, std::vector<N>(count, part))), ref(0));
    };
    CPPL_CHECK(reading(context, of(64, small)).has_value());
    CPPL_CHECK_EQ("schema1" + wire(statement(context, of(64, small))), law(context, of(64, small)));
    CPPL_CHECK(law(context, of(65, small)).empty());
    const auto parsed = a::reduce_schema("schema1" + wire(statement(context, of(65, small))), {});
    CPPL_CHECK(!parsed && parsed.error() == "invalid typed Law certificate");
    const auto unparsed = a::expanded_schema(law(context, top), {}, {sequence_of(natural, std::vector<N>(65, small))});
    CPPL_CHECK(!unparsed && unparsed.error() == "sequence term segment limit");
    // 64 segments of 16 nodes each are more nodes than a certificate has.
    const auto large = segment(lit(1), 1, add(lit(1), add(lit(1), add(lit(1), lit(1)))));
    CPPL_CHECK_EQ(refusal(context, of(64, large)), std::string("malformed or excessive typed Law"));

    // Segments that each read all of a term of five segments in order: 12
    // of them are 60 segments in normal form and 13 would be 65.
    const N s = ref(1), c = ref(6);
    const auto five = sequence_of(rigid, std::vector<N>(5, segment(size(s), 7, read(s, ref(7), 1))));
    const auto total = add(size(s), add(size(s), add(size(s), add(size(s), size(s)))));
    const auto reads = [&](std::size_t count) {
        const auto term = sequence_of(rigid, std::vector<N>(count, segment(total, 6, read(five, c, 0))));
        return a::expanded_schema(law(sequences, top), {}, {term});
    };
    const auto normal = reads(12);
    CPPL_CHECK(normal && normal->terms[0] == sequence_of(rigid, std::vector<N>(60, segment(size(s), 6, at(s, c)))));
    const auto beyond = reads(13);
    CPPL_CHECK(!beyond && beyond.error() == "sequence term segment limit");
}

// Each step of a rule is charged to the expansion budget of the
// certificate: a read of many segments is refused, not computed without
// end.
CPPL_TEST(the_work_of_reading_a_term_is_bounded) {
    const N i = ref(2), x = ref(3);
    const auto observed = [&](std::size_t count) {
        return refusal(sequences, imp(lt(i, size(repeated(count, 0))), eq(read(repeated(count, 1), i, 0), x)));
    };
    CPPL_CHECK_EQ(observed(4), std::string{});
    CPPL_CHECK_EQ(observed(24), std::string("definition expansion limit"));
}

// A certificate that stops before its end, or goes on after it, is no
// certificate.
CPPL_TEST(a_term_certificate_that_is_cut_or_extended_is_refused) {
    const N i = ref(2), x = ref(3);
    const auto whole = law(sequences, imp(lt(i, size(repeated(2, 0))), eq(read(repeated(2, 1), i, 0), x)));
    CPPL_CHECK(a::reduce_schema(whole, {}).has_value());
    for (std::size_t length = 0; length < whole.size(); ++length)
        CPPL_CHECK(!a::reduce_schema(whole.substr(0, length), {}));
    CPPL_CHECK(!a::reduce_schema(whole + ")", {}));
    CPPL_CHECK(!a::reduce_schema(whole + " (top 0)", {}));
    CPPL_CHECK(!a::reduce_schema(whole + whole, {}));
}

// No single-node change of a term is read as the term: each is refused, or
// it is another well-formed term and reads differently.
CPPL_TEST(no_mutation_of_a_term_is_read_as_the_term) {
    const N i = ref(2), x = ref(3);
    const auto element = [&](const N& term) {
        return imp(lt(i, size(repeated(2, 0))), eq(read(term, i, 0), x));
    };
    CPPL_CHECK_EQ(unnoticed(sequences, repeated(2, 1), element), std::size_t{0});
    const auto some = set_of(natural, disj(contains(ref(0), ref(4)), eq(ref(4), ref(1))));
    const auto member = [](const N& term) {
        return contains(term, ref(1));
    };
    CPPL_CHECK_EQ(unnoticed(sets, some, member), std::size_t{0});
    const a::TermOperand m{ref(0), table}, k{ref(1), natural}, v{ref(2), natural};
    const auto before = a::construction_term("put", {m, k, v}, {5, 0});
    const auto inside = a::construction_term("put", {m, k, v}, {5, 1});
    CPPL_CHECK(before && inside);
    const auto value = [&](const N& term) {
        return imp(contains(*before, ref(3)), eq(read(term, ref(3), 0), ref(2)));
    };
    CPPL_CHECK_EQ(unnoticed(maps, *inside, value), std::size_t{0});
}

// COLLTERM-001 to COLLTERM-003. The encoder writes a term only for what
// has one, and says by name why anything else has none.
CPPL_TEST(the_encoder_refuses_what_denotes_no_collection_term) {
    const a::TermOperand s{ref(1), elements}, i{ref(2), natural}, x{ref(3), rigid};
    const a::TermOperand some{ref(1), N{"set", 0, {rigid}}}, stored{ref(0), table};
    const auto denied = [](const char* name, const std::vector<a::TermOperand>& operands, a::TermScope scope) {
        const auto term = a::construction_term(name, operands, scope);
        return term ? std::string{} : term.error();
    };
    const a::TermScope here{6, 0};
    CPPL_CHECK_EQ(denied("concat", {s, s}, here), std::string{});
    CPPL_CHECK_EQ(denied("slice", {s, i, i}, here),
                  std::string("'slice' denotes no collection term: it is defined only under facts about its bounds "
                              "(RFC 0068)"));
    CPPL_CHECK_EQ(denied("sorted", {s}, here), std::string("unknown collection construction"));
    CPPL_CHECK_EQ(denied("concat", {s}, here), std::string("wrong number of operands for a collection construction"));
    CPPL_CHECK_EQ(denied("concat", {s, {ref(4), N{"seq", 0, {natural}}}}, here),
                  std::string("'concat' joins two sequences of one element type"));
    CPPL_CHECK_EQ(denied("insert", {some, x}, here),
                  std::string("'insert', 'erase' and 'put' build a term over a scalar element or key type only: "
                              "equality at a rigid type does not decide (COLLTERM-002)"));
    // Each construction names the operands it takes.
    CPPL_CHECK_EQ(denied("reverse", {i}, here), std::string("expected a sequence operand"));
    CPPL_CHECK_EQ(denied("update", {s, x, x}, here),
                  std::string("'update' writes a value of the element type at a natural index"));
    CPPL_CHECK_EQ(denied("transform", {s, i}, here),
                  std::string("'transform' applies a function parameter of type fn(T) -> U to a sequence of T"));
    CPPL_CHECK_EQ(denied("set_union", {some, s}, here), std::string("expected two sets of one type"));
    CPPL_CHECK_EQ(denied("erase", {some, i}, here),
                  std::string("'insert' and 'erase' take an element of the set's element type"));
    CPPL_CHECK_EQ(denied("filter", {some, i}, here),
                  std::string("'filter' keeps the elements of a set that a function parameter accepts"));
    CPPL_CHECK_EQ(denied("keys", {s}, here), std::string("'keys' builds a set from a map"));
    CPPL_CHECK_EQ(denied("put", {s, i, i}, here),
                  std::string("'put' stores a value of the map's value type at a key of its key type"));
    CPPL_CHECK_EQ(denied("erase", {stored, x}, here), std::string("'erase' takes a key of the map's key type"));
    CPPL_CHECK_EQ(denied("filter", {{ref(0), naturals}, {ref(2), sets[2]}}, {4, 0}),
                  std::string("'filter' with a predicate that returns a proposition denotes no term: its membership "
                              "does not decide (COLLTERM-002)"));
    // The reader lists 32 guards and 64 binders, so the encoder writes no
    // term that needs one more of either.
    const std::string guards = "more than 32 guards are in scope of a collection term (SCHEMA-076)";
    CPPL_CHECK_EQ(denied("concat", {s, s}, {6, 31}), std::string{});
    CPPL_CHECK_EQ(denied("concat", {s, s}, {6, 32}), guards);
    CPPL_CHECK_EQ(denied("reverse", {s}, {6, 31}), guards);
    CPPL_CHECK_EQ(denied("concat", {s, s}, {64, 0}),
                  std::string("a collection term needs one more binder than is in scope"));
    const auto many = a::sequence_term(natural, std::vector<N>(65, segment(lit(1), 1, lit(7))));
    CPPL_CHECK(!many && many.error() == "a sequence term holds at most 64 segments (COLLTERM-001)");
}

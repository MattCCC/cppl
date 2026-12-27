// SPEC: COLLTERM-001 to COLLTERM-012 (RFC 0068), SCHEMA-028, SCHEMA-076,
// SCHEMA-077. What the reader of typed Law certificates computes from a
// collection term. Each observation is compared with the proposition a
// writer states without the term, so no expectation depends on how a term
// is built: a construction is only ever a way to write one of three forms.
#include "cppl/artifact/collection_terms.hpp"
#include "cppl/artifact/evidence.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <expected>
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

// Subtraction of naturals, which stops at 0.
N less(N x, N y) {
    return two("natSub", std::move(x), std::move(y));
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

N choice(N guard, N yes, N no) {
    return {"choice", 0, {std::move(guard), std::move(yes), std::move(no)}};
}

N call(std::size_t function, N argument) {
    return {"call", function, {std::move(argument)}};
}

N holds(N value) {
    return {"holds", 0, {std::move(value)}};
}

N all(N type, N body) {
    return {"all", 0, {std::move(type), std::move(body)}};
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

// A map read as the reader states it: under the membership of its key.
N held(const N& map, const N& key) {
    return {"at", 0, {map, key, contains(map, key)}};
}

// A segment as the reader states it where its read function binds `binder`.
N segment(const N& length, std::size_t binder, N body) {
    N guarded{"within", 0, {lt(ref(binder), length), std::move(body)}};
    return {"segment", 0, {length, N{"lambda", 0, {N{"params", 0, {N{"natural"}}}, std::move(guarded)}}}};
}

N sequence_of(const N& element, std::vector<N> segments) {
    N term{"sequence_of", 0, {element}};
    for (auto& part : segments)
        term.parts.push_back(std::move(part));
    return term;
}

std::string law(const std::vector<N>& context, const std::vector<N>& given, N goal, N edge = N{"direct"}) {
    return a::encode_schema(
        {"law", 0, {N{"context", 0, context}, N{"given", 0, given}, std::move(goal), std::move(edge)}});
}

// The goal of a Law over `context` as the reader reads it.
std::expected<N, std::string> reading(const std::vector<N>& context, N goal) {
    auto result = a::expanded_schema(law(context, {}, std::move(goal)), {}, {});
    if (!result)
        return std::unexpected(result.error());
    return std::move(result->statement.parts[2]);
}

// A construction as the encoder writes it under `scope`.
N built(const char* name, const std::vector<a::TermOperand>& operands, a::TermScope scope) {
    const auto term = a::construction_term(name, operands, scope);
    CPPL_CHECK(term.has_value());
    return *term;
}

const N natural{"natural"}, boolean{"boolean"}, rigid{"rigid", 0}, sort{"sort"}, top{"top"};
const N elements{"seq", 0, {rigid}}, numbers{"seq", 0, {natural}};
const N naturals{"set", 0, {natural}}, table{"map", 0, {natural, natural}};
const N measure{"fn", 0, {rigid, natural}};

// `T`, two sequences of `T` at slots 1 and 2, two naturals at 3 and 4, a
// value of `T` at 5 and a function from `T` to the naturals at 6. A term
// that stands here binds slot 7.
const std::vector<N> sequences{sort, elements, elements, natural, natural, rigid, measure};

// Two sets of naturals at slots 0 and 1, two naturals at 2 and 3 and a
// Boolean function of a natural at 4. A term that stands here binds slot 5.
const std::vector<N> sets{naturals, naturals, natural, natural, N{"fn", 0, {natural, boolean}}};

// A map between naturals at slot 0 and three naturals at 1 to 3. A term
// that stands here binds slot 4.
const std::vector<N> maps{table, natural, natural, natural};

// The first sequence of `sequences` followed by the second, written where
// `guards` guards are in scope.
N concat(std::size_t guards) {
    return built("concat", {{ref(1), elements}, {ref(2), elements}}, {7, guards});
}
} // namespace

// COLLTERM-004. The size of a term is the sum of its segment lengths,
// nested to the right, and 0 for a term without a segment.
CPPL_TEST(the_size_of_a_sequence_term_is_the_sum_of_its_segment_lengths) {
    const N s = ref(1), t = ref(2), i = ref(3);
    const auto joined = reading(sequences, eq(size(concat(0)), i));
    CPPL_CHECK(joined && *joined == eq(add(size(s), size(t)), i));
    const auto longer = built("concat", {{concat(0), elements}, {s, elements}}, {7, 0});
    const auto three = reading(sequences, eq(size(longer), i));
    CPPL_CHECK(three && *three == eq(add(size(s), add(size(t), size(s))), i));
    const auto empty = a::sequence_term(rigid, {});
    CPPL_CHECK(empty.has_value());
    const auto none = reading(sequences, eq(size(*empty), i));
    CPPL_CHECK(none && *none == eq(lit(0), i));
    // A segment of one written element counts 1: only the length 0 is no
    // segment at all.
    const auto one = a::sequence_segment(lit(1), ref(5), {7, 0});
    CPPL_CHECK(one.has_value());
    const auto written = a::sequence_term(rigid, {*one, *one});
    CPPL_CHECK(written.has_value());
    const auto counted = reading(sequences, eq(size(*written), i));
    CPPL_CHECK(counted && *counted == eq(add(lit(1), lit(1)), i));
}

// COLLTERM-005. A read of a term of one segment is the read function of
// that segment at the index, under the bound the read was written with.
CPPL_TEST(a_read_of_one_segment_is_its_read_function_at_the_index) {
    const N s = ref(1), i = ref(3), j = ref(4), x = ref(5);
    const auto below = lt(i, size(s));
    const auto observed = [&](const char* name, const std::vector<a::TermOperand>& operands, const N& value) {
        const auto before = built(name, operands, {7, 0});
        const auto under = built(name, operands, {7, 1});
        return reading(sequences, imp(lt(i, size(before)), eq(read(under, i, 0), value)));
    };
    const auto mapped = observed("transform", {{s, elements}, {ref(6), measure}}, i);
    CPPL_CHECK(mapped && *mapped == imp(below, eq(call(6, at(s, i)), i)));
    const auto updated = observed("update", {{s, elements}, {j, natural}, {x, rigid}}, x);
    CPPL_CHECK(updated && *updated == imp(below, eq(choice(eq(i, j), x, at(s, i)), x)));
    // The element at `i` of a reversed sequence of `n` is its element at
    // `n - (i + 1)`, read under the bound that index has.
    const auto mirror = less(size(s), add(i, lit(1)));
    const auto reversed = observed("reverse", {{s, elements}}, x);
    CPPL_CHECK(reversed && *reversed == imp(below, eq(choice(lt(mirror, size(s)), at(s, mirror), at(s, i)), x)));
}

// COLLTERM-005. The comparison already supplies a bound for the
// segment. Only the mirrored arm opens another one.
CPPL_TEST(a_composed_segment_preserves_the_outer_and_mirrored_read_guards) {
    const N s = ref(1), i = ref(3), j = ref(4), x = ref(5);
    const a::TermScope scope{7, 2};
    const auto write = built("update", {{s, elements}, {j, natural}, {x, rigid}}, scope);
    const auto mirrored = built("reverse", {{write, elements}}, scope);
    const auto observed = a::read_single_segment(mirrored, i, scope);
    const auto k = less(size(s), add(i, lit(1)));
    const auto first = choice(eq(k, j), x, read(s, k, 3));
    const auto fallback = choice(eq(i, j), x, read(s, i, 2));
    CPPL_CHECK(observed && *observed == choice(lt(k, size(s)), first, fallback));
    CPPL_CHECK(!a::read_single_segment(concat(2), i, scope));
    CPPL_CHECK(!a::read_single_segment(sequence_of(rigid, {}), i, scope));
}

// COLLTERM-006. An atomic proposition about a read of two segments holds
// in each case of the index: below the first length it is about the first
// segment and beyond it about the second, at the index less that length.
CPPL_TEST(a_proposition_about_a_read_of_two_segments_is_its_two_cases) {
    const N s = ref(1), t = ref(2), i = ref(3), x = ref(5);
    const auto bound = lt(i, add(size(s), size(t)));
    const auto first = lt(i, size(s));
    const auto rest = less(i, size(s));
    const auto beyond = conj(negated(first), lt(rest, size(t)));
    const auto about = [&](const N& proposition) {
        return reading(sequences, imp(lt(i, size(concat(0))), proposition));
    };
    const auto lifted = about(eq(read(concat(1), i, 0), x));
    CPPL_CHECK(lifted && *lifted == imp(bound, conj(imp(first, eq(at(s, i), x)), imp(beyond, eq(at(t, rest), x)))));
    // The certificate a writer states without the term reads the same.
    const auto twin =
        reading(sequences, imp(bound, conj(imp(first, eq(read(s, i, 1), x)), imp(beyond, eq(read(t, rest, 3), x)))));
    CPPL_CHECK(twin && *twin == *lifted);
    // Every occurrence of the read is one value in each case.
    const auto twice = about(eq(read(concat(1), i, 0), read(concat(1), i, 0)));
    CPPL_CHECK(twice && *twice == imp(bound, conj(imp(first, eq(at(s, i), at(s, i))),
                                                  imp(beyond, eq(at(t, rest), at(t, rest))))));
    // The read is an operand of a call that is an operand of the atom.
    const auto measured = about(lt(call(6, read(concat(1), i, 0)), i));
    CPPL_CHECK(measured && *measured == imp(bound, conj(imp(first, lt(call(6, at(s, i)), i)),
                                                        imp(beyond, lt(call(6, at(t, rest)), i)))));
}

// COLLTERM-006. The read of the rest is lifted again, so a term of three
// segments takes two steps, each under the cases that lead to it.
CPPL_TEST(a_read_of_three_segments_takes_one_step_for_each_segment_but_the_last) {
    const N s = ref(1), t = ref(2), i = ref(3), x = ref(5);
    const auto longer = [&](std::size_t guards) {
        return built("concat", {{concat(guards), elements}, {s, elements}}, {7, guards});
    };
    const auto first = lt(i, size(s));
    const auto rest = less(i, size(s));
    const auto second = lt(rest, size(t));
    const auto last = less(rest, size(t));
    const auto tail =
        conj(imp(second, eq(at(t, rest), x)), imp(conj(negated(second), lt(last, size(s))), eq(at(s, last), x)));
    const auto lifted = reading(sequences, imp(lt(i, size(longer(0))), eq(read(longer(1), i, 0), x)));
    CPPL_CHECK(lifted && *lifted == imp(lt(i, add(size(s), add(size(t), size(s)))),
                                        conj(imp(first, eq(at(s, i), x)),
                                             imp(conj(negated(first), lt(rest, add(size(t), size(s)))), tail))));
}

// COLLTERM-006. A predicate applied to a read is itself the atomic
// proposition, where a call that returns a value is an operand of one.
CPPL_TEST(a_predicate_of_a_read_holds_in_each_case_of_the_index) {
    // T, two sequences of T, a natural and a predicate of T.
    const std::vector<N> context{sort, elements, elements, natural, N{"fn", 0, {rigid, N{"prop"}}}};
    const N s = ref(1), t = ref(2), i = ref(3);
    const auto joined = [&](std::size_t guards) {
        return built("concat", {{s, elements}, {t, elements}}, {5, guards});
    };
    const auto first = lt(i, size(s));
    const auto rest = less(i, size(s));
    const auto beyond = conj(negated(first), lt(rest, size(t)));
    const auto claimed = reading(context, imp(lt(i, size(joined(0))), call(4, read(joined(1), i, 0))));
    CPPL_CHECK(claimed && *claimed == imp(lt(i, add(size(s), size(t))),
                                          conj(imp(first, call(4, at(s, i))), imp(beyond, call(4, at(t, rest))))));
}

// COLLTERM-006. The index of an update counts from the start of the whole
// term, so in the second segment the length before it is added to the index
// in that segment.
CPPL_TEST(an_update_of_a_longer_term_counts_from_its_start) {
    const N s = ref(1), t = ref(2), i = ref(3), j = ref(4), x = ref(5);
    const auto updated = [&](std::size_t guards) {
        return built("update", {{concat(guards), elements}, {j, natural}, {x, rigid}}, {7, guards});
    };
    const auto first = lt(i, size(s));
    const auto rest = less(i, size(s));
    const auto beyond = conj(negated(first), lt(rest, size(t)));
    const auto lifted = reading(sequences, imp(lt(i, size(updated(0))), eq(read(updated(1), i, 0), x)));
    CPPL_CHECK(lifted && *lifted == imp(lt(i, add(size(s), size(t))),
                                        conj(imp(first, eq(choice(eq(i, j), x, at(s, i)), x)),
                                             imp(beyond, eq(choice(eq(add(size(s), rest), j), x, at(t, rest)), x)))));
}

// What replay reduces is the reading: a certificate with the term and the
// certificate stated without it give one kernel goal.
CPPL_TEST(a_certificate_with_a_term_reduces_to_the_goal_of_its_reading) {
    const N s = ref(1), t = ref(2), i = ref(3), x = ref(5);
    const auto first = lt(i, size(s));
    const auto rest = less(i, size(s));
    const auto beyond = conj(negated(first), lt(rest, size(t)));
    const auto with_term =
        a::reduce_schema(law(sequences, {}, imp(lt(i, size(concat(0))), eq(read(concat(1), i, 0), x))), {});
    const auto by_hand =
        a::reduce_schema(law(sequences, {},
                             imp(lt(i, add(size(s), size(t))),
                                 conj(imp(first, eq(read(s, i, 1), x)), imp(beyond, eq(read(t, rest, 3), x))))),
                         {});
    CPPL_CHECK(with_term.has_value());
    CPPL_CHECK(by_hand.has_value());
    CPPL_CHECK(with_term->goal == by_hand->goal);
}

// COLLTERM-007. A term is read in its normal form: a segment of length 0
// is dropped, a segment that reads a longer term in order is the segments
// of that term, and one segment that reads a sequence in order is that
// sequence.
CPPL_TEST(a_sequence_term_is_read_in_its_normal_form) {
    const N s = ref(1), t = ref(2), x = ref(5);
    const a::TermScope here{7, 0};
    const auto nothing = a::sequence_segment(lit(0), x, here);
    const auto whole = a::sequence_segment(size(s), read(s, ref(7), 0), here);
    CPPL_CHECK(nothing && whole);
    const auto padded = a::sequence_term(rigid, {*nothing, *whole, *nothing});
    // One segment that measures each read of `concat(s, t)`, which is
    // stated under the binder and the guard of that segment.
    const auto inner = a::restated(concat(0), here, 1);
    CPPL_CHECK(padded && inner);
    const auto nested = a::sequence_segment(add(size(s), size(t)), call(6, read(*inner, ref(7), 0)), here);
    CPPL_CHECK(nested.has_value());
    const auto unsplit = a::sequence_term(natural, {*nested});
    CPPL_CHECK(unsplit.has_value());
    const auto flat = built("transform", {{concat(0), elements}, {ref(6), measure}}, here);
    // One segment that also compares its index. That index counts from the
    // start of `concat(s, t)` and not from the start of either part, so the
    // segment is no segment of the parts and is kept whole. The term it
    // reads stands under two guards: that of the segment and that of the arm.
    const auto apart = a::restated(concat(0), here, 2);
    CPPL_CHECK(apart.has_value());
    const auto marked =
        a::sequence_segment(add(size(s), size(t)), choice(eq(ref(7), ref(3)), x, read(*apart, ref(7), 0)), here);
    CPPL_CHECK(marked.has_value());
    const auto compared = a::sequence_term(rigid, {*marked});
    CPPL_CHECK(compared.has_value());
    const auto result = a::expanded_schema(law(sequences, {}, top), {}, {*padded, *unsplit, flat, *compared});
    CPPL_CHECK(result);
    CPPL_CHECK(result->terms.size() == 4);
    CPPL_CHECK(result->types.size() == 4);
    CPPL_CHECK(result->terms[0] == s && result->types[0] == elements);
    const auto image = [](const N& sequence) {
        return segment(size(sequence), 7, call(6, at(sequence, ref(7))));
    };
    CPPL_CHECK(result->terms[1] == sequence_of(natural, {image(s), image(t)}));
    CPPL_CHECK(result->terms[2] == result->terms[1]);
    CPPL_CHECK(result->types[1] == numbers && result->types[2] == numbers);
    const auto view = [](const N& sequence) {
        return segment(size(sequence), 8, at(sequence, ref(8)));
    };
    const auto parts = sequence_of(rigid, {view(s), view(t)});
    const auto kept = segment(add(size(s), size(t)), 7, choice(eq(ref(7), ref(3)), x, at(parts, ref(7))));
    CPPL_CHECK(result->terms[3] == sequence_of(rigid, {kept}) && result->types[3] == elements);
}

// COLLTERM-007. A segment that reads all of a sequence of fixed length is
// not that sequence: the term is a `(seq 0 T)` and keeps its type.
CPPL_TEST(a_view_of_a_sequence_of_fixed_length_stays_a_term) {
    const std::vector<N> context{sort, N{"sized", 0, {rigid, lit(3)}}};
    const N v = ref(1);
    const auto whole = a::sequence_segment(size(v), read(v, ref(2), 0), {2, 0});
    CPPL_CHECK(whole.has_value());
    const auto term = a::sequence_term(rigid, {*whole});
    CPPL_CHECK(term.has_value());
    const auto result = a::expanded_schema(law(context, {}, top), {}, {*term});
    CPPL_CHECK(result);
    CPPL_CHECK(result->terms.size() == 1);
    CPPL_CHECK(result->types.size() == 1);
    CPPL_CHECK(result->terms[0] == sequence_of(rigid, {segment(size(v), 2, at(v, ref(2)))}));
    CPPL_CHECK(result->types[0] == elements);
}

// COLLTERM-012. A read that does not compute where it stands keeps its
// term and takes the witness of the typing judgment. Here it stands in the
// arm of a choice, which is evaluated only under the guard of that choice.
CPPL_TEST(a_read_that_stays_takes_the_witness_of_its_typing_judgment) {
    const N s = ref(1), t = ref(2), i = ref(3), x = ref(5);
    const auto kept =
        reading(sequences, imp(lt(i, size(concat(0))), eq(choice(lt(i, size(s)), read(concat(2), i, 0), x), x)));
    const auto view = [](const N& sequence) {
        return segment(size(sequence), 7, at(sequence, ref(7)));
    };
    const auto whole = sequence_of(rigid, {view(s), view(t)});
    CPPL_CHECK(kept && *kept == imp(lt(i, add(size(s), size(t))), eq(choice(lt(i, size(s)), at(whole, i), x), x)));
}

// COLLTERM-008. Membership in a set term is its predicate at the key.
CPPL_TEST(membership_in_a_set_term_is_its_predicate_at_the_key) {
    const N p = ref(0), q = ref(1), k = ref(2), e = ref(3);
    const a::TermOperand left{p, naturals}, right{q, naturals}, element{e, natural};
    const auto member = [&](const char* name, const std::vector<a::TermOperand>& operands) {
        return reading(sets, contains(built(name, operands, {5, 0}), k));
    };
    const auto in_p = contains(p, k), in_q = contains(q, k);
    const auto joined = member("set_union", {left, right});
    CPPL_CHECK(joined && *joined == disj(in_p, in_q));
    const auto common = member("set_intersection", {left, right});
    CPPL_CHECK(common && *common == conj(in_p, in_q));
    const auto removed = member("set_difference", {left, right});
    CPPL_CHECK(removed && *removed == conj(in_p, negated(in_q)));
    const auto inserted = member("insert", {left, element});
    CPPL_CHECK(inserted && *inserted == disj(eq(k, e), in_p));
    const auto erased = member("erase", {left, element});
    CPPL_CHECK(erased && *erased == conj(negated(eq(k, e)), in_p));
    const auto kept = member("filter", {left, {ref(4), sets[4]}});
    CPPL_CHECK(kept && *kept == conj(in_p, holds(call(4, k))));
}

// SCHEMA-028. A set term over a rigid element type decides its membership
// through the reflected equality of that type, exactly as the guard of a
// choice does.
CPPL_TEST(a_set_term_over_a_rigid_type_reads_under_its_reflected_equality) {
    const N members{"set", 0, {rigid}};
    const std::vector<N> context{sort, members, members, N{"fn", 0, {rigid, rigid, boolean}}, rigid};
    const N p = ref(1), q = ref(2), x = ref(4);
    const N same{"call", 3, {ref(5), ref(6)}};
    const auto reflected = all(rigid, all(rigid, two("iff", holds(same), eq(ref(5), ref(6)))));
    const auto joined = built("set_union", {{p, members}, {q, members}}, {5, 0});
    const auto result = a::expanded_schema(law(context, {reflected}, contains(joined, x)), {}, {});
    CPPL_CHECK(result && result->statement.parts[2] == disj(contains(p, x), contains(q, x)));
}

// COLLTERM-009. Equality with a set term is equal membership at every key.
CPPL_TEST(equality_with_a_set_term_is_equal_membership) {
    const N p = ref(0), q = ref(1), key = ref(5);
    const auto joined = [&](const N& one, const N& other) {
        return built("set_union", {{one, naturals}, {other, naturals}}, {5, 0});
    };
    const auto in_p = contains(p, key), in_q = contains(q, key);
    const auto commuted = reading(sets, eq(joined(p, q), joined(q, p)));
    CPPL_CHECK(commuted && *commuted == all(natural, two("iff", disj(in_p, in_q), disj(in_q, in_p))));
    const auto absorbed = reading(sets, eq(joined(p, q), p));
    CPPL_CHECK(absorbed && *absorbed == all(natural, two("iff", disj(in_p, in_q), in_p)));
}

// COLLTERM-009. Equality with a sequence term is equal size and equal
// reads below both sizes. The read of the term then computes as any other.
CPPL_TEST(equality_with_a_sequence_term_is_equal_size_and_equal_reads) {
    const N s = ref(1), t = ref(2), key = ref(7);
    const auto first = lt(key, size(s));
    const auto rest = less(key, size(s));
    const auto equal = reading(sequences, eq(concat(0), s));
    const auto reads = conj(imp(first, eq(at(s, key), at(s, key))),
                            imp(conj(negated(first), lt(rest, size(t))), eq(at(t, rest), at(s, key))));
    CPPL_CHECK(equal && *equal == conj(eq(add(size(s), size(t)), size(s)),
                                       all(natural, imp(conj(lt(key, add(size(s), size(t))), first), reads))));
}

// COLLTERM-010, COLLTERM-011. Membership in a map term is its domain at
// the key and a read under that domain is its value function at the key.
CPPL_TEST(membership_in_and_a_read_of_a_map_term_are_its_domain_and_its_value) {
    const N m = ref(0), k = ref(1), v = ref(2), q = ref(3);
    const auto put = [&](std::size_t guards) {
        return built("put", {{m, table}, {k, natural}, {v, natural}}, {4, guards});
    };
    const auto erase = [&](std::size_t guards) {
        return built("erase", {{m, table}, {k, natural}}, {4, guards});
    };
    const auto stored = disj(eq(q, k), contains(m, q));
    const auto member = reading(maps, contains(put(0), q));
    CPPL_CHECK(member && *member == stored);
    // The value is `v` at `k` and what `m` holds at any other key of it.
    const auto value = reading(maps, imp(contains(put(0), q), eq(read(put(1), q, 0), v)));
    CPPL_CHECK(value && *value == imp(stored, eq(choice(eq(q, k), v, choice(contains(m, q), held(m, q), v)), v)));
    const auto left = conj(negated(eq(q, k)), contains(m, q));
    const auto rest = reading(maps, imp(contains(erase(0), q), eq(read(erase(1), q, 0), v)));
    CPPL_CHECK(rest && *rest == imp(left, eq(held(m, q), v)));
    const auto keys = reading(maps, contains(built("keys", {{m, table}}, {4, 0}), q));
    CPPL_CHECK(keys && *keys == contains(m, q));
}

// COLLTERM-009. Equality with a map term is equal membership and an equal
// value at every key of both.
CPPL_TEST(equality_with_a_map_term_is_equal_domain_and_equal_values) {
    const N m = ref(0), k = ref(1), v = ref(2), key = ref(4);
    const auto put = built("put", {{m, table}, {k, natural}, {v, natural}}, {4, 0});
    const auto stored = disj(eq(key, k), contains(m, key));
    const auto value = choice(eq(key, k), v, choice(contains(m, key), held(m, key), v));
    const auto equal = reading(maps, eq(put, m));
    CPPL_CHECK(equal && *equal == all(natural, conj(two("iff", stored, contains(m, key)),
                                                    imp(conj(stored, contains(m, key)), eq(value, held(m, key))))));
}

// COLLTERM-001 to COLLTERM-003. Every construction the encoder writes is
// one of the three forms and passes the typing judgment of its form.
CPPL_TEST(the_encoder_writes_terms_the_reader_types) {
    const a::TermOperand s{ref(1), elements}, t{ref(2), elements};
    const auto ordered = a::expanded_schema(
        law(sequences, {}, top), {},
        {built("concat", {s, t}, {7, 0}), built("update", {s, {ref(3), natural}, {ref(5), rigid}}, {7, 0}),
         built("reverse", {s}, {7, 0}), built("transform", {s, {ref(6), measure}}, {7, 0})});
    CPPL_CHECK(ordered && ordered->types == std::vector<N>({elements, elements, elements, numbers}));
    const a::TermOperand p{ref(0), naturals}, q{ref(1), naturals}, e{ref(3), natural};
    const auto finite =
        a::expanded_schema(law(sets, {}, top), {},
                           {built("set_union", {p, q}, {5, 0}), built("set_intersection", {p, q}, {5, 0}),
                            built("set_difference", {p, q}, {5, 0}), built("insert", {p, e}, {5, 0}),
                            built("erase", {p, e}, {5, 0}), built("filter", {p, {ref(4), sets[4]}}, {5, 0})});
    CPPL_CHECK(finite && finite->types == std::vector<N>(6, naturals));
    const a::TermOperand m{ref(0), table}, k{ref(1), natural}, v{ref(2), natural};
    const auto keyed = a::expanded_schema(
        law(maps, {}, top), {},
        {built("put", {m, k, v}, {4, 0}), built("erase", {m, k}, {4, 0}), built("keys", {m}, {4, 0})});
    CPPL_CHECK(keyed && keyed->types == std::vector<N>({table, table, naturals}));
}

// SCHEMA-077 with COLLTERM-007. A Law about a sequence parameter is applied
// at a term. The instance computes like any other statement: the segment
// that read the parameter is the segments of the term it now reads.
CPPL_TEST(a_law_about_a_sequence_is_applied_at_a_term) {
    const N predicate{"fn", 0, {elements, boolean}};
    const auto joined = [](const N& one, const N& other, a::TermScope scope) {
        return built("concat", {{one, elements}, {other, elements}}, scope);
    };
    const auto accepts = [](std::size_t function, N term) {
        return holds(call(function, std::move(term)));
    };
    // T, two sequences of T and a Boolean function of a sequence of T.
    const std::vector<N> formals{sort, elements, elements, predicate};
    const auto general = a::reduce_schema(
        law(formals, {}, imp(accepts(3, joined(ref(1), ref(2), {4, 0})), accepts(3, joined(ref(1), ref(2), {4, 1})))),
        {});
    CPPL_CHECK(general.has_value());
    // T, three sequences of T and such a function: the Law at the first
    // sequence followed by the second, at the third and at the function.
    const std::vector<N> actuals{sort, elements, elements, elements, predicate};
    const auto front = [&](std::size_t guards) {
        return joined(ref(1), ref(2), {5, guards});
    };
    const auto whole = [&](std::size_t guards) {
        return joined(front(guards), ref(3), {5, guards});
    };
    const N edge{"forall_elim", 0, {N{"d" + general->identity}, front(0), ref(3), ref(4)}};
    const auto instance =
        a::reduce_schema(law(actuals, {}, imp(accepts(4, whole(0)), accepts(4, whole(1))), edge), {*general});
    CPPL_CHECK(instance.has_value());
    // The same request about the two sequences in the other order.
    const auto turned = [&](std::size_t guards) {
        return joined(joined(ref(2), ref(1), {5, guards}), ref(3), {5, guards});
    };
    const auto swapped =
        a::reduce_schema(law(actuals, {}, imp(accepts(4, turned(0)), accepts(4, turned(1))), edge), {*general});
    CPPL_CHECK(!swapped);
    CPPL_CHECK(swapped.error() == "instantiated result differs from the requested goal");
}

// SCHEMA-074, SCHEMA-091. A premise about every sequence is instantiated at
// a term. What it observes of the sequence computes there, so the instance
// is the goal that a writer states without the term.
CPPL_TEST(a_premise_about_a_sequence_is_instantiated_at_a_term) {
    // T, two sequences of T, a natural, a function from a sequence of T to
    // the naturals and one from T to them. The premise binds slot 6.
    const std::vector<N> context{sort, elements, elements, natural, N{"fn", 0, {elements, natural}}, measure};
    const N s = ref(1), t = ref(2), i = ref(3), x = ref(6);
    const auto joined = [](const N& one, const N& other) {
        return built("concat", {{one, elements}, {other, elements}}, {6, 0});
    };
    const auto claimed = [&](const N& premise, const N& goal, const N& term) {
        const auto claim = a::reduce_schema(law(context, {premise}, goal, N{"instance", 0, {term}}), {});
        return claim ? std::string{"closed"} : claim.error();
    };
    const auto whole = joined(s, t);
    // Every value of `f` is the size of its sequence.
    const auto sizes = all(elements, eq(call(4, x), size(x)));
    CPPL_CHECK(claimed(sizes, eq(call(4, whole), add(size(s), size(t))), whole) == "closed");
    CPPL_CHECK(claimed(sizes, eq(call(4, whole), size(whole)), whole) == "closed");
    CPPL_CHECK(claimed(sizes, eq(call(4, whole), add(size(t), size(s))), whole) ==
               "premise instance differs from the goal");
    CPPL_CHECK(claimed(sizes, eq(call(4, whole), add(size(s), size(t))), joined(t, s)) ==
               "premise instance differs from the goal");
    // Every element at `i` measures `i`: the read is lifted into its cases.
    const auto reads = all(elements, imp(lt(i, size(x)), eq(call(5, read(x, i, 0)), i)));
    const auto first = lt(i, size(s));
    const auto rest = less(i, size(s));
    const auto beyond = conj(negated(first), lt(rest, size(t)));
    const auto cases = imp(lt(i, add(size(s), size(t))), conj(imp(first, eq(call(5, read(s, i, 1)), i)),
                                                              imp(beyond, eq(call(5, read(t, rest, 3)), i))));
    CPPL_CHECK(claimed(reads, cases, whole) == "closed");
    CPPL_CHECK(claimed(reads, cases, joined(t, s)) == "premise instance differs from the goal");
}

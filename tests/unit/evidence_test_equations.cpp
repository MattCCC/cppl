// SPEC: SCHEMA-029, SCHEMA-060, CXXTYPE-016.
// The structural reading proves the equality of two sequences from equal
// sizes and equal reads below both sizes, and requires an equation that an
// assumption in force can give as itself or as what implies it.
#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <utility>
#include <vector>

namespace {
namespace a = cppl::artifact;
namespace k = cppl::kernel;
using N = a::SchemaNode;
using P = k::Proposition;

const N natural{"natural"}, rigid{"rigid", 0}, sort{"sort"}, prop{"prop"};

N ref(std::size_t slot) {
    return {"ref", slot};
}

N pair(const char* tag, N a, N b) {
    return {tag, 0, {std::move(a), std::move(b)}};
}

N eq(N a, N b) {
    return pair("eq", std::move(a), std::move(b));
}

N size(N sequence) {
    return {"size", 0, {std::move(sequence)}};
}

// The kernel's goal for a direct structural Law, none where the reader refuses it.
std::optional<P> structural(std::vector<N> context, std::vector<N> given, N goal, std::size_t mode = 0) {
    const N law{"law",
                mode,
                {N{"context", 0, std::move(context)}, N{"given", 0, std::move(given)}, std::move(goal), N{"direct"}}};
    auto claim = a::reduce_schema(a::encode_schema(law), {});
    if (!claim)
        return {};
    return std::move(claim->goal);
}

// `p : @Prop` at slot 1, `s, t, u : seq<T>` at slots 2 to 4 and `n : @N` at 5.
// The index of a universal premise is slot 6.
const std::vector<N> sequences{sort, prop, N{"seq", 0, {rigid}}, N{"seq", 0, {rigid}}, N{"seq", 0, {rigid}}, natural};
constexpr std::size_t p = 1, s = 2, t = 3, u = 4, n = 5;

N below(std::size_t sequence, std::size_t index = 6) {
    return pair("lt", ref(index), size(ref(sequence)));
}

// The witness of a read is the number of a guard that the read stands under.
N at(std::size_t sequence, std::size_t guard, std::size_t index = 6) {
    return {"at", 0, {ref(sequence), ref(index), N{"guard_witness", guard}}};
}

N every(N body) {
    return pair("all", natural, std::move(body));
}

N reads(std::size_t left, std::size_t right, std::size_t guard = 0) {
    return every(pair("imp", pair("and", below(left), below(right)), eq(at(left, guard), at(right, guard + 1))));
}

// `f, g : @Fn<T, T>` at slots 1 and 2, `q : @Prop` at 3, `x, y : T` at 4 and 5.
const std::vector<N> calls{sort, N{"fn", 0, {rigid, rigid}}, N{"fn", 0, {rigid, rigid}}, prop, rigid, rigid};
constexpr std::size_t f = 1, g = 2, q = 3, x = 4, y = 5;

N same(std::size_t function, std::size_t left, std::size_t right) {
    return eq(N{"call", function, {ref(left)}}, N{"call", function, {ref(right)}});
}

// The `slot`-th token of a claim, and a goal over `count` tokens.
P atom(std::uint32_t slot) {
    return P::equality(k::Type::value("cppl:typed-law-atom"), k::Term::variable({slot}), k::Term::variable({0}));
}

P over(std::size_t count, P goal) {
    for (std::size_t i = 0; i <= count; ++i)
        goal = P::for_all(k::Type::value("cppl:typed-law-atom"), std::move(goal));
    return goal;
}

// `token 3 ==> token 2` and token 3 in force. Token 2 is the equation that the
// first of them gives, and token 1 what implies it.
const P stated_or_implied = over(
    3, P::implication(P::implication(atom(3), atom(2)), P::implication(atom(3), P::disjunction(atom(2), atom(1)))));
} // namespace

CPPL_TEST(equal_sizes_and_equal_reads_below_both_sizes_make_two_sequences_equal) {
    const N sizes = eq(size(ref(s)), size(ref(t)));
    // What proves the equality is the two premises themselves.
    const auto proven = [&](const auto& fact, const N& goal) {
        const auto both = structural(sequences, {sizes, fact(0)}, pair("and", sizes, fact(1)));
        return both && structural(sequences, {sizes, fact(0)}, goal) == both;
    };
    const auto ordered = [](std::size_t guard) {
        return reads(s, t, guard);
    };
    CPPL_CHECK(proven(ordered, eq(ref(s), ref(t))));
    CPPL_CHECK(proven(ordered, eq(ref(t), ref(s))));
    // The bounds in the other order, and the equation of the reads turned.
    const auto turned = [](std::size_t guard) {
        return reads(t, s, guard);
    };
    CPPL_CHECK(proven(turned, eq(ref(s), ref(t))));
    const auto crossed = [](std::size_t guard) {
        return every(pair("imp", pair("and", below(t), below(s)), eq(at(s, guard + 1), at(t, guard))));
    };
    CPPL_CHECK(proven(crossed, eq(ref(s), ref(t))));
    // The premise as one part of a universal conjunction.
    const auto part = [](std::size_t guard) {
        return every(pair("and", pair("le", ref(6), ref(6)), reads(s, t, guard + 1).parts[1]));
    };
    CPPL_CHECK(proven(part, eq(ref(s), ref(t))));
    // Sequences of one sized type have equal sizes by their type, so the whole
    // premise is required alone. It is token 1, its instances at `m` and at
    // zero have tokens 2 to 7, and the sizes that the type states 8 and 9.
    const N sized{"sized", 0, {rigid, ref(1)}};
    const std::vector<N> vectors{sort, natural, sized, sized};
    const N same_reads = every(pair("imp", pair("and", below(2, 4), below(3, 4)), eq(at(2, 0, 4), at(3, 1, 4))));
    const auto instance = [](std::uint32_t first) {
        return P::implication(P::conjunction(atom(first), atom(first + 1)), atom(first + 2));
    };
    const P premise = P::conjunction(P::conjunction(atom(1), instance(2)), instance(5));
    CPPL_CHECK(structural(vectors, {same_reads}, N{"heq", 0, {ref(2), ref(3)}}) ==
               over(9, P::implication(atom(9), P::implication(atom(8), P::implication(premise, atom(1))))));
}

CPPL_TEST(equal_reads_alone_or_of_other_sequences_make_no_sequences_equal) {
    const N sizes = eq(size(ref(s)), size(ref(t)));
    const N goal = eq(ref(s), ref(t));
    // The reader leaves the goal as the token of `s == t`, which no premise
    // gives: the same goal as for an equation that no premise is about.
    const auto open = [&](const std::vector<N>& given, const std::vector<N>& context = sequences) {
        const auto left = structural(context, given, goal);
        return left && left == structural(context, given, eq(ref(s), ref(u)));
    };
    // The two bounds of `s` and `t` before a statement of their reads.
    const auto both = [](N statement) {
        return every(pair("imp", pair("and", below(s), below(t)), std::move(statement)));
    };
    CPPL_CHECK(open({reads(s, t)}));
    CPPL_CHECK(open({sizes}));
    CPPL_CHECK(open({eq(size(ref(s)), size(ref(u))), reads(s, t)}));
    CPPL_CHECK(open({sizes, reads(s, u)}));
    CPPL_CHECK(open({sizes, reads(s, s)}));
    CPPL_CHECK(open({sizes, both(eq(at(s, 0), at(s, 0)))}));
    CPPL_CHECK(open({sizes, both(eq(at(t, 1), at(t, 1)))}));
    // A further condition, a fixed index, and one bound of the two.
    const N conditional =
        every(pair("imp", pair("and", pair("and", below(s), below(t)), ref(p)), eq(at(s, 0), at(t, 1))));
    CPPL_CHECK(open({sizes, conditional}));
    const N fixed = every(pair("imp", pair("and", below(s, n), below(t, n)), eq(at(s, 0, n), at(t, 1, n))));
    CPPL_CHECK(open({sizes, fixed}));
    const N half = every(pair("imp", pair("and", below(s), below(s)), eq(at(s, 0), at(s, 1))));
    CPPL_CHECK(open({sizes, half}));
    // The reads are equal or something else holds, or they are ordered.
    CPPL_CHECK(open({sizes, both(pair("or", eq(at(s, 0), at(t, 1)), ref(p)))}));
    const N numbers{"seq", 0, {natural}};
    CPPL_CHECK(open({sizes, both(pair("le", at(s, 0), at(t, 1)))}, {sort, prop, numbers, numbers, numbers, natural}));
    // The bound of the other sequence is no witness of a read.
    CPPL_CHECK(!structural(sequences, {sizes, both(eq(at(s, 1), at(t, 0)))}, goal));
}

CPPL_TEST(an_equation_that_a_premise_can_give_is_required_as_itself_or_by_congruence) {
    const N goal = same(f, x, y);
    // `q ==> f(x) == f(y)` and `q` in force: what implies the goal is `x == y`.
    CPPL_CHECK(structural(calls, {pair("imp", ref(q), goal), ref(q)}, goal) == stated_or_implied);
    CPPL_CHECK(structural(calls, {pair("imp", ref(q), same(f, y, x)), ref(q)}, goal) == stated_or_implied);
    // No premise gives the equation of another function, and an antecedent
    // gives nothing: the arguments have to be equal as before.
    const auto unrelated = structural(calls, {pair("imp", ref(q), same(g, x, y)), ref(q)}, goal);
    CPPL_CHECK(unrelated ==
               over(3, P::implication(P::implication(atom(2), atom(3)), P::implication(atom(2), atom(1)))));
    const auto asked = structural(calls, {pair("imp", goal, ref(q)), ref(q)}, goal);
    CPPL_CHECK(asked == over(3, P::implication(P::implication(atom(3), atom(2)), P::implication(atom(2), atom(1)))));
    // A case and either side of an equivalence give their equations.
    const auto cases = structural(calls, {pair("or", goal, ref(q))}, goal);
    CPPL_CHECK(cases == over(3, P::implication(P::disjunction(atom(2), atom(3)), P::disjunction(atom(2), atom(1)))));
    const auto sides = structural(calls, {pair("iff", ref(q), goal)}, goal);
    const P equivalence = P::conjunction(P::implication(atom(3), atom(2)), P::implication(atom(2), atom(3)));
    CPPL_CHECK(sides == over(3, P::implication(equivalence, P::disjunction(atom(2), atom(1)))));
    // So does the type of a variable: `b : {z | q ==> f(z) == f(x)}` at slot 5.
    const auto like = [](N argument) {
        return eq(N{"call", f, {std::move(argument)}}, N{"call", f, {ref(x)}});
    };
    const N restricted{"subtype", 0, {rigid, pair("imp", ref(q), like(N{"local", 0}))}};
    const std::vector<N> values{sort, calls[f], calls[g], prop, rigid, restricted};
    CPPL_CHECK(structural(values, {ref(q)}, like(N{"value", 0, {ref(5)}})) == stated_or_implied);
}

CPPL_TEST(an_antecedent_gives_its_equations_to_its_own_conclusion_alone) {
    const N goal = same(f, x, y);
    const N conditional = pair("imp", ref(q), goal);
    // As the whole goal its antecedents are premises.
    CPPL_CHECK(structural(calls, {}, pair("imp", conditional, conditional)) == stated_or_implied);
    // `((q ==> f(x) == f(y)) ==> q ==> f(x) == f(y)) || q`: `q` is token 1.
    const P by_itself =
        P::implication(P::implication(atom(1), atom(2)), P::implication(atom(1), P::disjunction(atom(2), atom(3))));
    CPPL_CHECK(structural(calls, {}, pair("or", pair("imp", conditional, conditional), ref(q))) ==
               over(3, P::disjunction(by_itself, atom(1))));
    // Each side of `<==>` is in force for the other.
    const P side = P::implication(atom(1), P::disjunction(atom(1), atom(2)));
    CPPL_CHECK(structural(calls, {}, pair("iff", goal, goal)) == over(2, P::conjunction(side, side)));
    // The second conjunct does not stand under the antecedent of the first.
    const N first = pair("imp", pair("or", goal, ref(q)), ref(q));
    CPPL_CHECK(structural(calls, {}, pair("and", first, goal)) ==
               over(3, P::conjunction(P::implication(P::disjunction(atom(1), atom(2)), atom(2)), atom(3))));
}

CPPL_TEST(sizes_reads_and_chosen_values_are_required_as_a_premise_states_them) {
    const auto conditional = [](const std::vector<N>& context, const N& goal, std::size_t mode = 0) {
        return structural(context, {pair("imp", ref(p), goal), ref(p)}, goal, mode);
    };
    CPPL_CHECK(conditional(sequences, eq(size(ref(s)), size(ref(t)))) == stated_or_implied);
    // An equation that nothing reduces is its own token, once.
    const P itself = P::implication(P::implication(atom(2), atom(1)), P::implication(atom(2), atom(1)));
    CPPL_CHECK(conditional(sequences, eq(ref(s), ref(t))) == over(2, itself));
    // `s[i] == s[j]` for `i` and `j` at slots 3 and 4: token 1 is `i == j`,
    // token 2 the equation of the reads, then `p` and the two bounds.
    const std::vector<N> indices{sort, prop, N{"seq", 0, {rigid}}, natural, natural};
    const auto bounded = [&](const N& fact, const N& goal) {
        const N first{"named", 0, {below(s, 3)}}, second{"named", 0, {below(s, 4)}};
        return structural(indices, {first, second, pair("imp", ref(p), fact), ref(p)}, goal);
    };
    const N same_read =
        eq(N{"at", 0, {ref(s), ref(3), N{"witness", 0}}}, N{"at", 0, {ref(s), ref(4), N{"witness", 1}}});
    const P by_index = P::conjunction(P::implication(P::falsity(), P::falsity()), atom(1));
    const auto under = [](std::uint32_t first, const P& fact, const P& goal) {
        const P given = P::implication(P::implication(atom(first), fact), P::implication(atom(first), goal));
        return over(first + 2, P::implication(atom(first + 2), P::implication(atom(first + 1), given)));
    };
    CPPL_CHECK(bounded(same_read, same_read) == under(3, atom(2), P::disjunction(atom(2), by_index)));
    CPPL_CHECK(bounded(eq(ref(3), ref(4)), same_read) == under(2, atom(1), by_index));
    // The arms of a chosen value are compared under its condition.
    const std::vector<N> flags{sort, prop, rigid, rigid, rigid, N{"boolean"}};
    const N chosen{"choice", 0, {N{"holds", 0, {ref(5)}}, ref(2), ref(3)}};
    const P arms = P::conjunction(P::implication(atom(1), atom(2)),
                                  P::implication(P::implication(atom(1), P::falsity()), atom(3)));
    CPPL_CHECK(structural(flags, {}, eq(chosen, ref(4)), 1) == over(3, arms));
    CPPL_CHECK(conditional(flags, eq(chosen, ref(4)), 1) ==
               over(5, P::implication(P::implication(atom(5), atom(4)),
                                      P::implication(atom(5), P::disjunction(atom(4), arms)))));
}

// SPEC: SCHEMA-007, SCHEMA-010, SCHEMA-029, SCHEMA-031, SCHEMA-076.
// Structural reading of typed Laws: the propositional skeleton the kernel
// proves is checked here by evaluating it at every valuation of its tokens.
#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <cstdint>
#include <expected>
#include <string>
#include <string_view>
#include <utility>
#include <variant>

namespace {
namespace a = cppl::artifact;
namespace k = cppl::kernel;
using N = a::SchemaNode;

const N nat{"natural"};

std::expected<a::SchemaClaim, std::string> structural(N context, N given, N goal) {
    return a::reduce_schema(
        a::encode_schema({"law", 0, {std::move(context), std::move(given), std::move(goal), N{"direct"}}}), {});
}

bool refused(const std::expected<a::SchemaClaim, std::string>& claim, std::string_view reason) {
    return !claim.has_value() && claim.error() == reason;
}

N value(N term) {
    return {"value", 0, {std::move(term)}};
}

N eq(N lhs, N rhs) {
    return {"eq", 0, {std::move(lhs), std::move(rhs)}};
}

// A token is `variable(k) = variable(0)` under the leading binders.
bool holds(const k::Proposition& p, std::uint32_t valuation) {
    if (const auto* equation = std::get_if<k::Eq>(&p.node)) {
        const auto& token = std::get<k::Var>(equation->lhs.node);
        return (valuation >> token.index.value & 1U) != 0;
    }
    if (const auto* arrow = std::get_if<k::Implies>(&p.node))
        return !holds(*arrow->premise, valuation) || holds(*arrow->conclusion, valuation);
    if (const auto* both = std::get_if<k::And>(&p.node))
        return holds(*both->left, valuation) && holds(*both->right, valuation);
    if (const auto* either = std::get_if<k::Or>(&p.node))
        return holds(*either->left, valuation) || holds(*either->right, valuation);
    return false;
}

// True exactly when the skeleton holds for every meaning of its tokens.
bool proven(const std::expected<a::SchemaClaim, std::string>& claim) {
    if (!claim)
        return false;
    const auto* body = &claim->goal;
    std::size_t tokens = 0;
    while (const auto* all = std::get_if<k::Forall>(&body->node)) {
        body = &*all->body;
        ++tokens;
    }
    CPPL_CHECK(tokens <= 16);
    for (std::uint32_t valuation = 0; valuation < (1U << tokens); ++valuation)
        if (!holds(*body, valuation))
            return false;
    return true;
}

const N bound{"ref", 0};
const N fin{"fin", 0, {bound}};
const N i{"ref", 3}, j{"ref", 4}, m{"ref", 5};
// n, f : Fin<n> -> N, p : Fin<n> -> Prop, i, j, k : Fin<n>
const N context{"context", 0, {nat, N{"fn", 0, {fin, nat}}, N{"fn", 0, {fin, N{"prop"}}}, fin, fin, fin}};

N f(N index) {
    return {"call", 1, {std::move(index)}};
}

N p(N index) {
    return {"call", 2, {std::move(index)}};
}
} // namespace

// SCHEMA-029. Equal values of two indices of one finite type make them
// interchangeable as arguments, in a function and in a predicate.
CPPL_TEST(typed_finite_indices_with_equal_values_are_interchangeable) {
    const N same{"given", 0, {eq(value(i), value(j))}};
    CPPL_CHECK(proven(structural(context, same, eq(f(i), f(j)))));
    CPPL_CHECK(proven(structural(context, same, eq(f(j), f(i)))));
    CPPL_CHECK(proven(structural(context, N{"given", 0, {eq(value(i), value(j)), p(i)}}, p(j))));
    CPPL_CHECK(proven(structural(context, N{"given", 0, {eq(value(j), value(i)), p(i)}}, p(j))));
    CPPL_CHECK(proven(structural(context, same, eq(value(j), value(i)))));
    // An index is compared only through its value.
    CPPL_CHECK(refused(structural(context, N{"given"}, eq(i, j)), "compare projected values only"));
}

// The identity of two indices and the equation of their values are one
// token: both orders of the premise give the same kernel goal.
CPPL_TEST(typed_finite_index_equation_has_one_token_for_both_orders) {
    const auto forward = structural(context, N{"given", 0, {eq(value(i), value(j))}}, eq(f(i), f(j)));
    const auto backward = structural(context, N{"given", 0, {eq(value(j), value(i))}}, eq(f(i), f(j)));
    CPPL_CHECK(forward && backward && forward->goal == backward->goal);
    const auto values = structural(context, N{"given", 0, {eq(value(i), value(j))}}, eq(value(j), value(i)));
    CPPL_CHECK(values && std::get_if<k::Forall>(&values->goal.node));
}

// A chain passes through the indices, and the values of an index of
// another bound still link two indices of the first one.
CPPL_TEST(typed_finite_index_chains_pass_through_values) {
    const N mixed{"given", 0, {eq(value(i), value(j)), eq(value(j), value(m))}};
    CPPL_CHECK(proven(structural(context, mixed, eq(f(i), f(m)))));
    CPPL_CHECK(proven(structural(context, mixed, eq(value(m), value(i)))));
    CPPL_CHECK(
        proven(structural(context, N{"given", 0, {eq(value(i), value(j)), eq(value(j), value(m)), p(m)}}, p(i))));
    const N other{"fin", 0, {N{"ref", 1}}};
    const N wider{"context", 0, {nat, nat, N{"fn", 0, {fin, nat}}, fin, other, fin}};
    const N x{"ref", 3}, y{"ref", 4}, z{"ref", 5};
    const auto h = [](N index) {
        return N{"call", 2, {std::move(index)}};
    };
    const N across{"given", 0, {eq(value(x), value(y)), eq(value(y), value(z))}};
    CPPL_CHECK(proven(structural(wider, across, eq(h(x), h(z)))));
    CPPL_CHECK(!proven(structural(wider, N{"given", 0, {eq(value(x), value(y))}}, eq(h(x), h(z)))));
}

// Nothing is identified without the equation of exactly these indices.
CPPL_TEST(typed_finite_index_identity_needs_the_actual_equation) {
    CPPL_CHECK(!proven(structural(context, N{"given", 0, {eq(value(i), value(m))}}, eq(f(i), f(j)))));
    CPPL_CHECK(!proven(structural(context, N{"given"}, eq(f(i), f(j)))));
    CPPL_CHECK(!proven(structural(context, N{"given", 0, {eq(value(i), value(j))}}, p(m))));
    CPPL_CHECK(!proven(structural(context, N{"given", 0, {eq(value(i), value(j))}}, eq(value(i), value(m)))));
    // Equal values do not identify two calls of different functions.
    const N two{"context", 0, {nat, N{"fn", 0, {fin, nat}}, N{"fn", 0, {fin, nat}}, fin, fin}};
    const N x{"ref", 3}, y{"ref", 4};
    CPPL_CHECK(
        !proven(structural(two, N{"given", 0, {eq(value(x), value(y))}}, eq(N{"call", 1, {x}}, N{"call", 2, {y}}))));
    // A hypothesis about the equation does not become the equation.
    const N unequal{"imp", 0, {eq(value(i), value(j)), N{"bottom"}}};
    CPPL_CHECK(!proven(structural(context, N{"given", 0, {unequal}}, eq(f(i), f(j)))));
}

// SCHEMA-031, SCHEMA-029. The value of a subtype of finite indices is an
// index of that bound, identified by its own value. A subtype value
// itself is compared only through its value.
CPPL_TEST(typed_subtype_of_finite_indices_identifies_its_values) {
    const N indices{"subtype", 0, {fin, N{"top"}}};
    const N nested{"context", 0, {nat, N{"fn", 0, {fin, nat}}, indices, indices, indices}};
    const N u{"ref", 2}, w{"ref", 3}, z{"ref", 4};
    const N g{"fn", 0, {fin, nat}};
    const N same{"given", 0, {eq(value(value(u)), value(value(w)))}};
    CPPL_CHECK(proven(structural(nested, same, eq(N{"call", 1, {value(u)}}, N{"call", 1, {value(w)}}))));
    CPPL_CHECK(!proven(structural(nested, same, eq(N{"call", 1, {value(u)}}, N{"call", 1, {value(z)}}))));
    CPPL_CHECK(!proven(structural(nested, N{"given"}, eq(N{"call", 1, {value(u)}}, N{"call", 1, {value(w)}}))));
    CPPL_CHECK(refused(structural(nested, N{"given"}, eq(u, w)), "compare projected values only"));
    const N predicate{"fn", 0, {nat, N{"prop"}}};
    const N carrier{"subtype", 0, {nat, N{"call", 0, {N{"local", 0}}}}};
    const auto function = structural(N{"context", 0, {predicate, N{"fn", 0, {carrier, nat}}}}, N{"given"}, N{"top"});
    CPPL_CHECK(!function);
    CPPL_CHECK(proven(structural(N{"context", 0, {nat, g}}, N{"given"}, N{"top"})));
}

// SCHEMA-076. A read takes its bound from a guard in scope exactly as
// `guard_reads_sound` in TypedLawReplay.v scopes it: the first operand of
// `==>`/`&&`, the negation of the first operand of `||`, the condition of
// a choice and its negation, never a sibling or a later operand.
CPPL_TEST(typed_guard_witnesses_follow_short_circuit_scope) {
    const N s{"ref", 1}, at_i{"ref", 2}, x{"ref", 3};
    const N sequence{"context", 0, {N{"sort"}, N{"seq", 0, {N{"rigid", 0}}}, nat, N{"rigid", 0}}};
    const N limit{"lt", 0, {at_i, N{"size", 0, {s}}}};
    const auto read = [&](std::size_t witness) {
        return eq(N{"at", 0, {s, at_i, N{"guard_witness", witness}}}, x);
    };
    const auto imp = [](N a, N b) {
        return N{"imp", 0, {std::move(a), std::move(b)}};
    };
    const N none{"given"};
    const N negated = imp(limit, N{"bottom"});
    CPPL_CHECK(structural(sequence, none, imp(limit, read(0))).has_value());
    CPPL_CHECK(structural(sequence, none, N{"or", 0, {negated, read(0)}}).has_value());
    CPPL_CHECK(structural(sequence, none, N{"and", 0, {limit, read(0)}}).has_value());
    const N chosen{"eq", 0, {N{"choice", 0, {limit, N{"at", 0, {s, at_i, N{"guard_witness", 0}}}, x}}, x}};
    CPPL_CHECK(structural(sequence, none, chosen).has_value());
    // A guard index beyond the guards in scope.
    CPPL_CHECK(refused(structural(sequence, none, imp(limit, read(1))), "missing lexical witness"));
    // The guard of a sibling operand.
    CPPL_CHECK(refused(structural(sequence, none, N{"and", 0, {imp(limit, N{"top"}), imp(N{"top"}, read(0))}}),
                       "missing or mismatched index proof"));
    // A guard taken from the second operand inside the first.
    CPPL_CHECK(refused(structural(sequence, none, imp(read(0), limit)), "missing lexical witness"));
    CPPL_CHECK(refused(structural(sequence, none, imp(imp(read(0), N{"top"}), limit)), "missing lexical witness"));
    // The first operand of `||` guards only in negation.
    CPPL_CHECK(refused(structural(sequence, none, N{"or", 0, {limit, read(0)}}), "missing or mismatched index proof"));
    // The else arm of a choice reads under the negated condition.
    const N otherwise{"eq", 0, {N{"choice", 0, {limit, x, N{"at", 0, {s, at_i, N{"guard_witness", 0}}}}}, x}};
    CPPL_CHECK(refused(structural(sequence, none, otherwise), "missing or mismatched index proof"));
}

// SCHEMA-007. A `cases` request splits a Boolean parameter into the
// decisions of True and of False, and a claim needs both of them.
CPPL_TEST(typed_boolean_parameter_splits_into_its_two_values) {
    const N boolean{"boolean"};
    const N truth{"decide", 0, {N{"top"}}}, falsity{"decide", 0, {N{"bottom"}}};
    const N b{"ref", 1}, c{"ref", 2};
    const auto split = [](N telescope, N given, N goal) {
        return a::reduce_schema(
            a::encode_schema({"law", 0, {std::move(telescope), std::move(given), std::move(goal), N{"cases"}}}), {});
    };
    const auto at = [](N argument) {
        return N{"call", 0, {std::move(argument)}};
    };
    const N one{"context", 0, {N{"fn", 0, {boolean, N{"prop"}}}, boolean}};
    const N both{"given", 0, {at(truth), at(falsity)}};
    CPPL_CHECK(proven(split(one, both, at(b))));
    CPPL_CHECK(!proven(structural(one, both, at(b))));
    CPPL_CHECK(!proven(split(one, N{"given", 0, {at(truth)}}, at(b))));
    CPPL_CHECK(!proven(split(one, N{"given", 0, {at(falsity)}}, at(b))));
    // Two parameters need all four combinations.
    const auto pair = [](N x, N y) {
        return N{"call", 0, {std::move(x), std::move(y)}};
    };
    const N two{"context", 0, {N{"fn", 0, {boolean, boolean, N{"prop"}}}, boolean, boolean}};
    const N all{"given", 0, {pair(truth, truth), pair(truth, falsity), pair(falsity, truth), pair(falsity, falsity)}};
    CPPL_CHECK(proven(split(two, all, pair(b, c))));
    const N three{"given", 0, {pair(truth, truth), pair(truth, falsity), pair(falsity, truth)}};
    CPPL_CHECK(!proven(split(two, three, pair(b, c))));
    // A claim that does not mention the parameter has nothing to split.
    CPPL_CHECK(refused(split(one, both, N{"top"}), "missing constructor case subject"));
}

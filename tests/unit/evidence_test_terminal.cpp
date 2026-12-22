// SPEC: SCHEMA-074, SCHEMA-089, SCHEMA-091.
// The reader's two terminal edges: `induction` over a chain inductive type
// or @N, and `instance` of a universal premise in force at written terms.
#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <expected>
#include <string>
#include <utility>
#include <vector>

namespace {
namespace a = cppl::artifact;
using N = a::SchemaNode;
using P = cppl::kernel::Proposition;
using Claims = std::vector<a::SchemaClaim>;

const N natural{"natural"}, prop{"prop"}, direct{"direct"}, induction{"induction"};
const N chain{"data", 0, {N{"name_Peano"}, N{"variant", 0, {N{"name_Zero"}}}, N{"variant", 1, {N{"name_Next"}}}}};
const N bits{"data", 0, {N{"name_Bit"}, N{"variant", 0, {N{"name_Low"}}}, N{"variant", 0, {N{"name_High"}}}}};
const N lit0{"nat_lit", 0}, lit1{"nat_lit", 1};

N ref(std::size_t slot) {
    return {"ref", slot};
}

N call(std::size_t slot, std::vector<N> arguments) {
    return {"call", slot, std::move(arguments)};
}

N all(N type, N body) {
    return {"all", 0, {std::move(type), std::move(body)}};
}

N imp(N a, N b) {
    return {"imp", 0, {std::move(a), std::move(b)}};
}

N both(N a, N b) {
    return {"and", 0, {std::move(a), std::move(b)}};
}

N successor(N value) {
    return {"add", 0, {std::move(value), lit1}};
}

N law(std::vector<N> context, std::vector<N> given, N goal, N edge) {
    return {"law",
            0,
            {N{"context", 0, std::move(context)}, N{"given", 0, std::move(given)}, std::move(goal), std::move(edge)}};
}

std::expected<a::SchemaClaim, std::string> reduce(const N& statement, const Claims& prefix = {}) {
    return a::reduce_schema(a::encode_schema(statement), prefix);
}

std::string verdict(const N& statement, const Claims& prefix = {}) {
    const auto claim = reduce(statement, prefix);
    if (!claim)
        return claim.error();
    return claim->goal == P::implication(P::falsity(), P::falsity()) ? "closed" : "open";
}

N lemma(const Claims& prefix, std::size_t position) {
    return {"lemma", position, {N{"d" + prefix.at(position).identity}}};
}

// One predicate `p` of slot 0 over @N: the motive is `p(x)` at `x = ref<1>`.
const std::vector<N> over_natural{N{"fn", 0, {natural, prop}}};
const N motive = call(0, {ref(1)});
const N base = call(0, {lit0});
const N step = all(natural, imp(call(0, {ref(1)}), call(0, {successor(ref(1))})));
const N goal = all(natural, motive);
} // namespace

CPPL_TEST(induction_over_naturals_closes_a_goal_from_its_base_and_step_in_force) {
    CPPL_CHECK(verdict(law(over_natural, {base, step}, goal, induction)) == "closed");
    CPPL_CHECK(verdict(law(over_natural, {step, base}, goal, induction)) == "closed");
    // As the driver writes it: both sub-claims come in through lemma steps.
    const N trivial = imp(motive, motive);
    const N trivial_base = imp(base, base);
    const N trivial_step = all(natural, imp(trivial, imp(call(0, {successor(ref(1))}), call(0, {successor(ref(1))}))));
    Claims claims;
    claims.push_back(reduce(law(over_natural, {}, trivial_base, direct)).value());
    // Each lemma is stated over the premises in force at its step.
    claims.push_back(reduce(law(over_natural, {trivial_base}, trivial_step, direct)).value());
    N cut{"cut", 0, {induction, lemma(claims, 0), lemma(claims, 1)}};
    const auto claim = reduce(law(over_natural, {}, all(natural, trivial), cut), claims);
    CPPL_CHECK(claim && claim->goal == P::implication(P::falsity(), P::falsity()));
    // The claim that later Laws apply is the declared statement.
    CPPL_CHECK(claim && claim->statement.parts.at(2) == all(natural, trivial));
    CPPL_CHECK(claim && claim->statement.parts.at(1).parts.empty());
}

CPPL_TEST(induction_over_a_chain_inductive_type_uses_its_constant_and_its_successor) {
    const std::vector<N> context{N{"fn", 0, {chain, prop}}};
    const N zero{"ctor", 0, {chain}};
    const N next{"ctor", 1, {chain, ref(1)}};
    const N chain_base = call(0, {zero});
    const N chain_step = all(chain, imp(call(0, {ref(1)}), call(0, {next})));
    CPPL_CHECK(verdict(law(context, {chain_base, chain_step}, all(chain, call(0, {ref(1)})), induction)) == "closed");
    // A step to the constant constructor is not the successor step.
    const N to_zero = all(chain, imp(call(0, {ref(1)}), call(0, {zero})));
    CPPL_CHECK(verdict(law(context, {chain_base, to_zero}, all(chain, call(0, {ref(1)})), induction)) ==
               "induction step is not among the premises");
    // A motive that matches on its binder is compared after the expansion
    // that reads the premises: `p(match x { Zero => Zero, Next(k) => k })`.
    const N predecessor{
        "match", 0, {ref(1), N{"arm", 0, {N{"name_Zero"}, zero}}, N{"step", 1, {N{"name_Next"}, ref(2)}}}};
    const N reduced_base = call(0, {zero});
    const N reduced_step = all(chain, imp(call(0, {predecessor}), call(0, {ref(1)})));
    CPPL_CHECK(verdict(law(context, {reduced_base, reduced_step}, all(chain, call(0, {predecessor})), induction)) ==
               "closed");
}

CPPL_TEST(induction_keeps_the_binders_inside_the_motive_in_place) {
    // `forall y. q(x, y)` with `x = ref<1>` and its own binder `y = ref<2>`.
    const std::vector<N> context{N{"fn", 0, {natural, natural, prop}}};
    const N inner = all(natural, call(0, {ref(1), ref(2)}));
    const N inner_base = all(natural, call(0, {lit0, ref(1)}));
    const N inner_step = all(natural, imp(inner, all(natural, call(0, {successor(ref(1)), ref(2)}))));
    CPPL_CHECK(verdict(law(context, {inner_base, inner_step}, all(natural, inner), induction)) == "closed");
    // A step that moves the inner binder states another proposition.
    const N moved = all(natural, imp(inner, all(natural, call(0, {successor(ref(2)), ref(1)}))));
    CPPL_CHECK(verdict(law(context, {inner_base, moved}, all(natural, inner), induction)) ==
               "induction step is not among the premises");
}

CPPL_TEST(induction_is_refused_unless_its_edge_goal_type_base_and_step_are_exact) {
    const auto refused = [](std::vector<N> given, N claim, N edge = induction, std::vector<N> context = over_natural) {
        return verdict(law(std::move(context), std::move(given), std::move(claim), std::move(edge)));
    };
    CPPL_CHECK(refused({base, step}, goal, N{"induction", 1}) == "malformed induction edge");
    CPPL_CHECK(refused({base, step}, goal, N{"induction", 0, {lit0}}) == "malformed induction edge");
    CPPL_CHECK(refused({base, step}, base) == "induction needs a universally quantified goal");
    CPPL_CHECK(refused({base, step}, both(base, base)) == "induction needs a universally quantified goal");
    const std::vector<N> over_bits{N{"fn", 0, {bits, prop}}};
    CPPL_CHECK(refused({}, all(bits, call(0, {ref(1)})), induction, over_bits) ==
               "induction over a type that is neither a chain inductive type nor @N");
    const std::vector<N> over_sort{N{"sort"}, N{"fn", 0, {N{"rigid", 0}, prop}}};
    CPPL_CHECK(refused({}, all(N{"rigid", 0}, call(1, {ref(2)})), induction, over_sort) ==
               "induction over a type that is neither a chain inductive type nor @N");
    CPPL_CHECK(refused({step}, goal) == "induction base case is not among the premises");
    CPPL_CHECK(refused({call(0, {lit1}), step}, goal) == "induction base case is not among the premises");
    CPPL_CHECK(refused({base}, goal) == "induction step is not among the premises");
    // The step at the converse implication, or from the base alone.
    const N converse = all(natural, imp(call(0, {successor(ref(1))}), call(0, {ref(1)})));
    CPPL_CHECK(refused({base, converse}, goal) == "induction step is not among the premises");
    const N from_base = all(natural, imp(base, call(0, {successor(ref(1))})));
    CPPL_CHECK(refused({base, from_base}, goal) == "induction step is not among the premises");
    // A step for another motive.
    const std::vector<N> two{N{"fn", 0, {natural, prop}}, N{"fn", 0, {natural, prop}}};
    const N other = all(natural, imp(call(1, {ref(2)}), call(1, {successor(ref(2))})));
    CPPL_CHECK(refused({base, other}, all(natural, call(0, {ref(2)})), induction, two) ==
               "induction step is not among the premises");
}

namespace {
// `T`, `r : T T -> Prop`, `j : T T -> T`, `a b c : T`, `n : @N`, and
// `h : forall x y z. r(x, y) && (r(x, z) ==> r(j(x, y), z))`.
const N carrier{"rigid", 0};
const std::vector<N> three{
    N{"sort"}, N{"fn", 0, {carrier, carrier, prop}}, N{"fn", 0, {carrier, carrier, carrier}}, carrier, carrier, carrier,
    natural};
N r(N x, N y) {
    return call(1, {std::move(x), std::move(y)});
}
N j(N x, N y) {
    return call(2, {std::move(x), std::move(y)});
}
N stated(const N& x, const N& y, const N& z) {
    return both(r(x, y), imp(r(x, z), r(j(x, y), z)));
}
const N fact = all(carrier, all(carrier, all(carrier, stated(ref(7), ref(8), ref(9)))));
N instance(std::vector<N> terms, std::size_t premise = 0) {
    return {"instance", premise, std::move(terms)};
}
} // namespace

CPPL_TEST(a_premise_instance_closes_a_goal_that_is_the_premise_at_the_written_terms) {
    const N a = ref(3), b = ref(4), c = ref(5);
    CPPL_CHECK(verdict(law(three, {fact}, stated(a, b, c), instance({a, b, c}))) == "closed");
    // Terms of any form: an application stands for a binder.
    CPPL_CHECK(verdict(law(three, {fact}, stated(j(a, b), a, c), instance({j(a, b), a, c}))) == "closed");
    // Fewer terms than binders leave the rest of the premise quantified.
    CPPL_CHECK(verdict(law(three, {fact}, all(carrier, stated(a, b, ref(7))), instance({a, b}))) == "closed");
    // The premise is named by its position among the premises in force.
    CPPL_CHECK(verdict(law(three, {r(a, a), N{"named", 0, {fact}}}, stated(a, b, c), instance({a, b, c}, 1))) ==
               "closed");
    // Inside a cut, after the steps.
    const N cut{"cut", 0, {instance({a, b, c}), N{"intro"}}};
    CPPL_CHECK(verdict(law(three, {fact}, imp(r(a, a), stated(a, b, c)), cut)) == "closed");
}

CPPL_TEST(a_premise_instance_is_compared_after_the_expansion_that_reads_the_goal) {
    // `p : Peano -> Prop`, `y : Peano` and the premise
    // `forall x. p(match x { Zero => Zero, Next(k) => k })`.
    const std::vector<N> context{N{"fn", 0, {chain, prop}}, chain};
    const N y = ref(1);
    const N zero{"ctor", 0, {chain}};
    const N next{"ctor", 1, {chain, y}};
    const N predecessor{
        "match", 0, {ref(2), N{"arm", 0, {N{"name_Zero"}, zero}}, N{"step", 1, {N{"name_Next"}, ref(3)}}}};
    const N every = all(chain, call(0, {predecessor}));
    const auto claimed = [&](const N& claim, const N& term) {
        return verdict(law(context, {every}, claim, instance({term})));
    };
    // The match computes at the constructor that takes the binder's place.
    CPPL_CHECK(claimed(call(0, {y}), next) == "closed");
    CPPL_CHECK(claimed(call(0, {zero}), zero) == "closed");
    // What it computes to is the only goal the instance closes.
    CPPL_CHECK(claimed(call(0, {next}), next) == "premise instance differs from the goal");
    CPPL_CHECK(claimed(call(0, {y}), zero) == "premise instance differs from the goal");
    CPPL_CHECK(claimed(call(0, {y}), y) == "premise instance differs from the goal");
}

CPPL_TEST(a_premise_instance_is_refused_unless_each_term_fits_its_binder_and_the_goal) {
    const N a = ref(3), b = ref(4), c = ref(5);
    const auto refused = [&](N edge, N claim, std::vector<N> given) {
        return verdict(law(three, std::move(given), std::move(claim), std::move(edge)));
    };
    CPPL_CHECK(refused(instance({}), stated(a, b, c), {fact}) == "malformed premise instance");
    CPPL_CHECK(refused(instance({a, b, c}, 1), stated(a, b, c), {fact}) ==
               "premise instance names no premise in force");
    CPPL_CHECK(refused(instance({a, b, c, a}), stated(a, b, c), {fact}) ==
               "premise instance has more terms than its premise has binders");
    CPPL_CHECK(refused(instance({a, b, c}), stated(a, b, c), {stated(a, b, c)}) ==
               "premise instance has more terms than its premise has binders");
    // A natural where the premise quantifies over `T`.
    CPPL_CHECK(refused(instance({a, ref(6), c}), stated(a, b, c), {fact}) ==
               "premise instance term has another type than its binder");
    CPPL_CHECK(refused(instance({a, c, b}), stated(a, b, c), {fact}) == "premise instance differs from the goal");
    CPPL_CHECK(refused(instance({a, b}), stated(a, b, c), {fact}) == "premise instance differs from the goal");
    // A term outside the sequent.
    CPPL_CHECK(refused(instance({a, b, ref(7)}), stated(a, b, c), {fact}) != "closed");
}

CPPL_TEST(a_premise_instance_term_that_reads_a_sequence_needs_its_witness) {
    // `s : seq<T>`, `i : @N`, `p : T -> Prop`, `forall x. p(x)`, and a
    // read `s[i]` whose witness is the named premise `i < size(s)`.
    const std::vector<N> context{N{"sort"}, N{"seq", 0, {carrier}}, natural, N{"fn", 0, {carrier, prop}}};
    const N universal = all(carrier, call(3, {ref(4)}));
    const N bound{"lt", 0, {ref(2), N{"size", 0, {ref(1)}}}};
    const auto read = [&](std::size_t witness) {
        return N{"at", 0, {ref(1), ref(2), N{"witness", witness}}};
    };
    const N given_bound{"named", 0, {bound}};
    CPPL_CHECK(verdict(law(context, {universal, given_bound}, call(3, {read(1)}), instance({read(1)}))) == "closed");
    // A witness that names no premise, or a premise that is not named, is
    // refused in the term itself.
    CPPL_CHECK(verdict(law(context, {universal, given_bound}, call(3, {read(1)}), instance({read(2)}))) ==
               "missing lexical witness");
    CPPL_CHECK(verdict(law(context, {universal, given_bound}, call(3, {read(1)}), instance({read(0)}))) ==
               "missing lexical witness");
}

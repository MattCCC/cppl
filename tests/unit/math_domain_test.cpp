// SPEC: SCHEMA-010, SCHEMA-029, SCHEMA-030, SCHEMA-031.
// Domains of mathematical Laws: identity of finite indices through their
// values and subtypes over every ordinary carrier, checked at the reader.
#include "cppl/artifact/evidence.hpp"
#include "cppl/testing/test.hpp"

#include <expected>
#include <string>
#include <string_view>
#include <utility>

namespace {
using N = cppl::artifact::SchemaNode;
namespace a = cppl::artifact;

const N nat{"natural"};

auto numeric(N context, N given, N goal) {
    return a::reduce_schema(
        a::encode_schema({"numeric", 0, {std::move(context), std::move(given), std::move(goal), N{"direct"}}}), {});
}

auto theorem(N types, N given, N goal) {
    const N claim{"theorem", 0, {std::move(types), std::move(given), std::move(goal), N{"direct"}}};
    return a::reduce_schema(a::encode_schema({"scalar", 0, {N{"name_expected"}, claim}}), {});
}

auto structural(N context, N given, N goal) {
    return a::reduce_schema(
        a::encode_schema({"law", 0, {std::move(context), std::move(given), std::move(goal), N{"direct"}}}), {});
}

N value(N term) {
    return {"value", 0, {std::move(term)}};
}

bool refused(const std::expected<a::SchemaClaim, std::string>& claim, std::string_view reason) {
    return !claim.has_value() && claim.error() == reason;
}
} // namespace

// SCHEMA-029. Two calls at finite indices with equal values have equal
// results. The reader adds that implication and nothing stronger.
CPPL_TEST(math_finite_indices_with_equal_values_are_congruent) {
    const N fin{"fin", 0, {N{"ref", 0}}};
    const N i{"ref", 2}, j{"ref", 3};
    const N context{"context", 0, {nat, N{"fn", 0, {fin, nat}}, fin, fin}};
    const N same{"eq", 0, {value(i), value(j)}};
    const N goal{"le", 0, {N{"call", 1, {i}}, N{"call", 1, {j}}}};
    const auto claim = numeric(context, N{"given", 0, {same}}, goal);
    const N vi{"ref", 0}, n{"ref", 1}, vj{"ref", 2}, fi{"ref", 3}, fj{"ref", 4};
    const N types{"context", 0, {nat, nat, nat, nat, nat}};
    const N congruent{"imp", 0, {N{"eq", 0, {vi, vj}}, N{"eq", 0, {fi, fj}}}};
    const auto expected =
        theorem(types, N{"given", 0, {N{"lt", 0, {vi, n}}, N{"lt", 0, {vj, n}}, N{"eq", 0, {vi, vj}}, congruent}},
                N{"le", 0, {fi, fj}});
    CPPL_CHECK(claim && expected && claim->goal == expected->goal);

    // The premise is not assumed by the congruence itself.
    const auto open = numeric(context, N{"given"}, goal);
    const auto unproved =
        theorem(types, N{"given", 0, {N{"lt", 0, {vi, n}}, N{"lt", 0, {vj, n}}, congruent}}, N{"le", 0, {fi, fj}});
    CPPL_CHECK(open && unproved && open->goal == unproved->goal);
    CPPL_CHECK(open->goal != claim->goal);
}

CPPL_TEST(math_finite_congruence_requires_the_same_function) {
    const N fin{"fin", 0, {N{"ref", 0}}};
    const N i{"ref", 3}, j{"ref", 4};
    const N context{"context", 0, {nat, N{"fn", 0, {fin, nat}}, N{"fn", 0, {fin, nat}}, fin, fin}};
    const N same{"eq", 0, {value(i), value(j)}};
    const auto claim = numeric(context, N{"given", 0, {same}}, N{"le", 0, {N{"call", 1, {i}}, N{"call", 2, {j}}}});
    const N vi{"ref", 0}, n{"ref", 1}, vj{"ref", 2}, fi{"ref", 3}, gj{"ref", 4};
    const auto expected =
        theorem(N{"context", 0, {nat, nat, nat, nat, nat}},
                N{"given", 0, {N{"lt", 0, {vi, n}}, N{"lt", 0, {vj, n}}, N{"eq", 0, {vi, vj}}}}, N{"le", 0, {fi, gj}});
    CPPL_CHECK(claim && expected && claim->goal == expected->goal);
}

// An index returned by a call is compared through its own value, with
// the bound of its result type, never through its argument.
CPPL_TEST(math_finite_congruence_observes_a_returned_index) {
    const N fin{"fin", 0, {N{"ref", 0}}};
    const N k{"ref", 3}, j{"ref", 4};
    const N context{"context", 0, {nat, N{"fn", 0, {fin, fin}}, N{"fn", 0, {fin, nat}}, fin, fin}};
    const N returned{"call", 1, {k}};
    const N same{"eq", 0, {value(returned), value(j)}};
    const auto claim =
        numeric(context, N{"given", 0, {same}}, N{"le", 0, {N{"call", 2, {returned}}, N{"call", 2, {j}}}});
    CPPL_CHECK(claim.has_value());
    const auto swapped = numeric(context, N{"given", 0, {N{"eq", 0, {value(k), value(j)}}}},
                                 N{"le", 0, {N{"call", 2, {returned}}, N{"call", 2, {j}}}});
    CPPL_CHECK(swapped && swapped->goal != claim->goal);
}

// SCHEMA-031. A subtype binder takes an ordinary value type or a rigid
// type. Propositions, functions and universes are not carriers.
CPPL_TEST(math_subtypes_accept_exactly_the_ordinary_carriers) {
    const N sort{"sort"}, rigid{"rigid", 0};
    const N predicate{"fn", 0, {rigid, N{"prop"}}};
    const N carrier{"subtype", 0, {rigid, N{"call", 1, {N{"local", 0}}}}};
    const auto accepted =
        structural(N{"context", 0, {sort, predicate, carrier}}, N{"given"}, N{"call", 1, {value(N{"ref", 2})}});
    CPPL_CHECK(accepted.has_value());
    for (const auto& base : {N{"seq", 0, {rigid}}, N{"fin", 0, {N{"nat_lit", 3}}}, nat, N{"boolean"}}) {
        const N other{"subtype", 0, {base, N{"top"}}};
        CPPL_CHECK(structural(N{"context", 0, {sort, other}}, N{"given"}, N{"top"}).has_value());
    }
    for (const auto& base : {N{"prop"}, N{"fn", 0, {nat, nat}}}) {
        const N bad{"subtype", 0, {base, N{"top"}}};
        CPPL_CHECK(refused(structural(N{"context", 0, {sort, bad}}, N{"given"}, N{"top"}),
                           "expected an ordinary subtype carrier"));
    }
    for (const auto& base : {sort, N{"sigma", 0, {nat, nat}}, N{"subtype", 0, {nat, N{"top"}}}}) {
        const N bad{"subtype", 0, {base, N{"top"}}};
        CPPL_CHECK(!structural(N{"context", 0, {sort, bad}}, N{"given"}, N{"top"}));
    }
}

// SCHEMA-029. Subtype values over a rigid carrier are compared only
// through their projections, and each keeps its own predicate.
CPPL_TEST(math_rigid_subtypes_keep_projection_only_equality) {
    const N sort{"sort"}, rigid{"rigid", 0};
    const N predicate{"fn", 0, {rigid, N{"prop"}}};
    const N carrier{"subtype", 0, {rigid, N{"call", 1, {N{"local", 0}}}}};
    const N context{"context", 0, {sort, predicate, carrier, carrier}};
    const N x{"ref", 2}, y{"ref", 3};
    CPPL_CHECK(refused(structural(context, N{"given"}, N{"eq", 0, {x, y}}), "compare projected values only"));
    CPPL_CHECK(structural(context, N{"given"}, N{"eq", 0, {value(x), value(y)}}).has_value());
    const auto escaped =
        structural(N{"context", 0, {sort, N{"subtype", 0, {rigid, N{"call", 1, {N{"local", 0}}}}}, predicate}},
                   N{"given"}, N{"top"});
    CPPL_CHECK(!escaped);
}

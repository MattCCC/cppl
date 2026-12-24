// SPEC: SCHEMA-031, SCHEMA-077, SCHEMA-086, SCHEMA-087, SCHEMA-088 (RFC 0064).
// Quotients of typed Law units at the reader: a Law over a quotient is read
// over its carrier, equality at the quotient is its relation, and the
// reader admits the quotient and its lifts only after the claims that make
// the reading sound.
#include "cppl/artifact/evidence.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <expected>
#include <set>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace {
using N = cppl::artifact::SchemaNode;
namespace a = cppl::artifact;
using Prefix = std::vector<a::SchemaClaim>;

const N integer{"integer"};
const N carrier{"sigma", 0, {integer, integer}};
const N quot{"quot", 0};

N ref(std::size_t slot) {
    return {"ref", slot};
}

// Differences of integers: (a, b) and (c, d) are related when a + d == c + b.
N related(std::size_t x, std::size_t y) {
    return {"eq",
            0,
            {N{"add", 0, {N{"fst", 0, {ref(x)}}, N{"snd", 0, {ref(y)}}}},
             N{"add", 0, {N{"fst", 0, {ref(y)}}, N{"snd", 0, {ref(x)}}}}}};
}

N quotient() {
    return {"quotient", 0, {N{"name_Diff"}, N{"context"}, carrier, related(0, 1)}};
}

// The lift `value(Diff p) : @Z = fst(p) - snd(p)`.
N value_lift() {
    return {"definition",
            0,
            {N{"name_value"}, N{"context", 0, {quot}}, integer,
             N{"sub", 0, {N{"fst", 0, {ref(0)}}, N{"snd", 0, {ref(0)}}}}}};
}

N law(std::vector<N> context, std::vector<N> given, N goal, std::vector<N> definitions = {}) {
    N statement{
        "law", 0, {N{"context", 0, std::move(context)}, N{"given", 0, std::move(given)}, std::move(goal), N{"direct"}}};
    if (!definitions.empty())
        statement.parts.push_back({"definitions", 0, std::move(definitions)});
    return statement;
}

std::expected<a::SchemaClaim, std::string> reduce(const N& statement, const Prefix& prefix) {
    return a::reduce_schema(a::encode_schema(statement), prefix);
}

// SCHEMA-039 over the carrier: reflexive, symmetric, transitive.
Prefix equivalence() {
    Prefix prefix;
    for (const auto& claim :
         {law({carrier}, {}, related(0, 0)), law({carrier, carrier}, {related(0, 1)}, related(1, 0)),
          law({carrier, carrier, carrier}, {related(0, 1), related(1, 2)}, related(0, 2))}) {
        auto read = reduce(claim, prefix);
        if (read)
            prefix.push_back(std::move(*read));
    }
    return prefix;
}

template <class T> bool refused(const std::expected<T, std::string>& result, std::string_view reason) {
    return !result.has_value() && result.error() == reason;
}

const N symmetric = law({quot, quot}, {N{"eq", 0, {ref(0), ref(1)}}}, N{"eq", 0, {ref(1), ref(0)}}, {quotient()});
constexpr std::string_view places =
    "a quotient type is admitted only as the type of a Law or lift parameter, of a variable quantified in a Law's "
    "statement and of a definition result (SCHEMA-086)";
} // namespace

// SCHEMA-086. Equality at the quotient reads as its relation over the
// carrier, once the equivalence claims precede the Law.
CPPL_TEST(quotient_equality_reads_as_the_relation_over_the_carrier) {
    const auto prefix = equivalence();
    CPPL_CHECK(prefix.size() == 3);
    const auto claim = reduce(symmetric, prefix);
    CPPL_CHECK(claim.has_value());
    if (!claim)
        return;
    CPPL_CHECK(claim->statement.parts[0] == (N{"context", 0, {carrier, carrier}}));
    CPPL_CHECK(claim->statement.parts[1] == (N{"given", 0, {related(0, 1)}}));
    CPPL_CHECK(claim->statement.parts[2] == related(1, 0));
}

// SCHEMA-086. Without any one of the equivalence claims the quotient is
// unusable, whatever the Law states.
CPPL_TEST(quotient_needs_every_equivalence_claim) {
    const auto all = equivalence();
    const std::string_view reason = "a quotient is used before proven Laws state that its relation is reflexive, "
                                    "symmetric and transitive (SCHEMA-086)";
    CPPL_CHECK(refused(reduce(symmetric, {}), reason));
    for (std::size_t missing = 0; missing < all.size(); ++missing) {
        Prefix partial;
        for (std::size_t i = 0; i < all.size(); ++i)
            if (i != missing)
                partial.push_back(all[i]);
        CPPL_CHECK(refused(reduce(symmetric, partial), reason));
    }
    // A claim of another relation does not count.
    Prefix other;
    other.push_back(*reduce(law({carrier}, {}, N{"eq", 0, {N{"fst", 0, {ref(0)}}, N{"fst", 0, {ref(0)}}}}), {}));
    other.push_back(all[1]);
    other.push_back(all[2]);
    CPPL_CHECK(refused(reduce(symmetric, other), reason));
}

// SCHEMA-086. A representative is observed by nothing but equality and lifts.
CPPL_TEST(quotient_values_are_observed_only_by_equality_and_lifts) {
    const auto prefix = equivalence();
    const auto leak = law({quot, quot}, {N{"eq", 0, {ref(0), ref(1)}}},
                          N{"eq", 0, {N{"fst", 0, {ref(0)}}, N{"fst", 0, {ref(1)}}}}, {quotient()});
    CPPL_CHECK(refused(reduce(leak, prefix),
                       "a value of a quotient is observed only by its lifts and by equality (SCHEMA-086)"));
    const auto mixed = law({quot, carrier}, {}, N{"eq", 0, {ref(0), ref(1)}}, {quotient()});
    CPPL_CHECK(
        refused(reduce(mixed, prefix), "an equality at a quotient compares two values of that quotient (SCHEMA-086)"));
    const auto heterogeneous = law({quot, quot}, {}, N{"heq", 0, {ref(0), ref(1)}}, {quotient()});
    CPPL_CHECK(refused(reduce(heterogeneous, prefix),
                       "an equality at a quotient compares two values of that quotient (SCHEMA-086)"));
}

// SCHEMA-086. Whatever a value of the quotient stands in, it is not called,
// matched on, taken from a match or a function, or named in the type of a
// binder. A certificate that does so is refused before it is typed.
CPPL_TEST(quotient_values_stand_in_no_call_match_function_or_type) {
    const auto prefix = equivalence();
    const auto stated = [&](const N& term) {
        return reduce(law({quot, integer}, {}, N{"eq", 0, {term, term}}, {quotient()}), prefix);
    };
    const auto arm = [](const char* tag, std::size_t body) {
        return N{tag, 0, {N{"name_Arm"}, ref(body)}};
    };
    const auto function = [](const N& parameter, std::size_t body) {
        return N{"lambda", 0, {N{"params", 0, {parameter}}, ref(body)}};
    };
    const std::string_view observed = "a value of a quotient is observed only by its lifts and by equality "
                                      "(SCHEMA-086)";
    CPPL_CHECK(refused(stated(N{"call", 0, {ref(1)}}), observed));
    CPPL_CHECK(refused(stated(N{"match", 0, {ref(0), arm("arm", 1)}}), observed));
    CPPL_CHECK(refused(stated(N{"match", 0, {ref(1), arm("arm", 1), arm("arm", 0)}}), observed));
    CPPL_CHECK(refused(stated(N{"match", 0, {ref(1), arm("step", 0)}}), observed));
    CPPL_CHECK(refused(stated(function(integer, 0)), observed));
    const std::string_view named = "the type of a binder names no value of a quotient (SCHEMA-086)";
    for (const auto& bound : {N{"size", 0, {ref(0)}}, N{"call", 0, {ref(1)}}, N{"use", 0, {ref(0)}}}) {
        const N index{"fin", 0, {bound}};
        CPPL_CHECK(refused(reduce(law({quot, integer, index}, {}, N{"top"}, {quotient()}), prefix), named));
        CPPL_CHECK(refused(stated(function(index, 1)), named));
        for (const auto* quantifier : {"all", "some"}) {
            const N statement{quantifier, 0, {index, N{"top"}}};
            CPPL_CHECK(refused(reduce(law({quot, integer}, {}, statement, {quotient()}), prefix), named));
        }
    }
}

// SCHEMA-077, SCHEMA-086. A writer gives the reader back what a reading
// computed: propositions over the carrier, at the places it names, beside
// propositions of the source. A certificate names no such place.
CPPL_TEST(quotient_reading_takes_back_only_the_propositions_that_a_writer_names) {
    const auto prefix = equivalence();
    const N equal{"eq", 0, {ref(0), ref(1)}};
    const auto statement = law({quot, quot}, {equal, related(1, 0), equal}, related(0, 1), {quotient()});
    const auto read = [&](std::set<std::size_t> computed) {
        return a::expanded_schema(a::encode_schema(statement), prefix, {}, {}, std::move(computed));
    };
    const auto reading = read({1, 3});
    CPPL_CHECK(reading.has_value());
    if (!reading)
        return;
    CPPL_CHECK(reading->statement.parts[0] == (N{"context", 0, {carrier, carrier}}));
    CPPL_CHECK(reading->statement.parts[1] == (N{"given", 0, {related(0, 1), related(1, 0), related(0, 1)}}));
    CPPL_CHECK(reading->statement.parts[2] == related(0, 1));
    const std::string_view reason = "a value of a quotient is observed only by its lifts and by equality (SCHEMA-086)";
    for (const auto& computed : {std::set<std::size_t>{}, {1}, {3}, {0, 2, 3}, {0, 1, 2}})
        CPPL_CHECK(refused(read(computed), reason));
    CPPL_CHECK(refused(reduce(statement, prefix), reason));
}

// SCHEMA-086. The quotient type stands only where the reading is defined,
// and the reader's own mark is never accepted from a certificate.
CPPL_TEST(quotient_types_and_marks_stay_in_their_positions) {
    const auto prefix = equivalence();
    const auto inside = law({N{"seq", 0, {quot}}}, {}, N{"top"}, {quotient()});
    CPPL_CHECK(refused(reduce(inside, prefix), places));
    const auto forged = law({carrier, carrier}, {}, N{"quotient_eq", 0, {ref(0), ref(1)}}, {quotient()});
    CPPL_CHECK(refused(reduce(forged, prefix), "unknown typed node"));
    const auto called =
        law({carrier, carrier}, {}, N{"eq", 0, {N{"use", 0, {ref(0), ref(1)}}, N{"top"}}}, {quotient()});
    CPPL_CHECK(refused(reduce(called, prefix), "a quotient is a type, not a definition (SCHEMA-086)"));
    const auto unused = law({carrier}, {}, N{"top"}, {quotient()});
    CPPL_CHECK(refused(reduce(unused, prefix), "unused typed definition"));
}

// SCHEMA-031, SCHEMA-086. A quantifier in a Law's statement binds a value of a
// quotient over an ordinary carrier, and equality below it is the relation at
// the bound variable. It binds nothing else, and a definition binds no
// quotient value at all.
CPPL_TEST(quotient_values_are_quantified_over_ordinary_carriers) {
    // Integers with the same double.
    const auto same = [](std::size_t x, std::size_t y) {
        return N{"eq", 0, {N{"add", 0, {ref(x), ref(x)}}, N{"add", 0, {ref(y), ref(y)}}}};
    };
    const N half{"quotient", 0, {N{"name_Half"}, N{"context"}, integer, same(0, 1)}};
    Prefix prefix;
    for (const auto& claim : {law({integer}, {}, same(0, 0)), law({integer, integer}, {same(0, 1)}, same(1, 0)),
                              law({integer, integer, integer}, {same(0, 1), same(1, 2)}, same(0, 2))})
        prefix.push_back(*reduce(claim, prefix));
    const N related_to_bound{"eq", 0, {ref(1), ref(0)}};
    const std::string_view ordinary =
        "a quantifier binds an ordinary value; a pair, a subtype, a function and a quotient over one of them are "
        "bound only by a parameter (SCHEMA-031)";
    for (const auto* quantifier : {"all", "some"}) {
        const N statement{quantifier, 0, {quot, related_to_bound}};
        const auto goal = reduce(law({quot}, {}, statement, {half}), prefix);
        CPPL_CHECK(goal && goal->statement.parts[2] == (N{quantifier, 0, {integer, same(1, 0)}}));
        const auto premise = reduce(law({quot}, {statement}, N{"eq", 0, {ref(0), ref(0)}}, {half}), prefix);
        CPPL_CHECK(premise && premise->statement.parts[1].parts[0] == (N{quantifier, 0, {integer, same(1, 0)}}));
        CPPL_CHECK(refused(reduce(law({quot}, {}, statement, {quotient()}), equivalence()), ordinary));
        for (const auto& type : {carrier, N{"subtype", 0, {integer, N{"top"}}}, N{"fn", 0, {integer, integer}},
                                 N{"pi", 0, {integer, integer}}, N{"prop"}, N{"sort"}})
            CPPL_CHECK(refused(reduce(law({integer}, {}, N{quantifier, 0, {type, N{"top"}}}), {}), ordinary));
        const N definition{"definition", 0, {N{"name_bound"}, N{"context", 0, {quot}}, N{"prop"}, statement}};
        CPPL_CHECK(refused(reduce(law({quot}, {}, N{"use", 1, {ref(0)}}, {half, definition}), prefix), places));
        const N relation{"quotient", 0, {N{"name_Whole"}, N{"context"}, integer, N{quantifier, 0, {quot, same(0, 1)}}}};
        CPPL_CHECK(
            refused(reduce(law({N{"quot", 1}}, {}, N{"eq", 0, {ref(0), ref(0)}}, {half, relation}), prefix), places));
    }
}

// SCHEMA-087. A lift is usable after its independence claim; the claim
// itself is the one Law that may state it first.
CPPL_TEST(quotient_lift_needs_its_independence_claim) {
    auto prefix = equivalence();
    const auto independent =
        law({quot, quot}, {N{"eq", 0, {ref(0), ref(1)}}}, N{"eq", 0, {N{"use", 1, {ref(0)}}, N{"use", 1, {ref(1)}}}},
            {quotient(), value_lift()});
    const auto uses =
        law({quot}, {}, N{"eq", 0, {N{"use", 1, {ref(0)}}, N{"use", 1, {ref(0)}}}}, {quotient(), value_lift()});
    const std::string_view reason = "a lift over a quotient is used before a proven Law states that it respects the "
                                    "relation of each quotient parameter (SCHEMA-087)";
    CPPL_CHECK(refused(reduce(uses, prefix), reason));
    auto claim = reduce(independent, prefix);
    CPPL_CHECK(claim.has_value());
    if (!claim)
        return;
    const N difference{"sub", 0, {N{"fst", 0, {ref(0)}}, N{"snd", 0, {ref(0)}}}};
    const N other{"sub", 0, {N{"fst", 0, {ref(1)}}, N{"snd", 0, {ref(1)}}}};
    CPPL_CHECK(claim->statement.parts[1] == (N{"given", 0, {related(0, 1)}}));
    CPPL_CHECK(claim->statement.parts[2] == (N{"eq", 0, {difference, other}}));
    prefix.push_back(std::move(*claim));
    CPPL_CHECK(reduce(uses, prefix).has_value());
}

// SCHEMA-088. A component of a constructed pair is its part, and only a
// well-typed pair is reduced.
CPPL_TEST(quotient_pair_components_reduce_after_typing) {
    const auto first = law({integer, integer}, {}, N{"eq", 0, {N{"fst", 0, {N{"pair", 0, {ref(0), ref(1)}}}}, ref(0)}});
    const auto claim = reduce(first, {});
    CPPL_CHECK(claim && claim->statement.parts[2] == (N{"eq", 0, {ref(0), ref(0)}}));
    const auto second =
        law({integer, integer}, {}, N{"eq", 0, {N{"snd", 0, {N{"pair", 0, {ref(0), ref(1)}}}}, ref(1)}});
    const auto read = reduce(second, {});
    CPPL_CHECK(read && read->statement.parts[2] == (N{"eq", 0, {ref(1), ref(1)}}));
    const auto ill = law({integer}, {}, N{"eq", 0, {N{"fst", 0, {N{"pair", 0, {ref(0), N{"bottom"}}}}}, ref(0)}});
    CPPL_CHECK(refused(reduce(ill, {}), "invalid pair component"));
}

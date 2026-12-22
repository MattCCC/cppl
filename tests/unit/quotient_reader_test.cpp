// SPEC: SCHEMA-086, SCHEMA-087, SCHEMA-088 (RFC 0064).
// Quotients of typed Law units at the reader: a Law over a quotient is read
// over its carrier, equality at the quotient is its relation, and the
// reader admits the quotient and its lifts only after the claims that make
// the reading sound.
#include "cppl/artifact/evidence.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <expected>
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

bool refused(const std::expected<a::SchemaClaim, std::string>& claim, std::string_view reason) {
    return !claim.has_value() && claim.error() == reason;
}

const N symmetric = law({quot, quot}, {N{"eq", 0, {ref(0), ref(1)}}}, N{"eq", 0, {ref(1), ref(0)}}, {quotient()});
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

// SCHEMA-086. The quotient type stands only where the reading is defined,
// and the reader's own mark is never accepted from a certificate.
CPPL_TEST(quotient_types_and_marks_stay_in_their_positions) {
    const auto prefix = equivalence();
    const auto inside = law({N{"seq", 0, {quot}}}, {}, N{"top"}, {quotient()});
    CPPL_CHECK(refused(reduce(inside, prefix), "a quotient type is admitted only as the type of a Law, lift or "
                                               "quantified parameter and of a definition result (SCHEMA-086)"));
    const auto forged = law({carrier, carrier}, {}, N{"quotient_eq", 0, {ref(0), ref(1)}}, {quotient()});
    CPPL_CHECK(refused(reduce(forged, prefix), "unknown typed node"));
    const auto called =
        law({carrier, carrier}, {}, N{"eq", 0, {N{"use", 0, {ref(0), ref(1)}}, N{"top"}}}, {quotient()});
    CPPL_CHECK(refused(reduce(called, prefix), "a quotient is a type, not a definition (SCHEMA-086)"));
    const auto unused = law({carrier}, {}, N{"top"}, {quotient()});
    CPPL_CHECK(refused(reduce(unused, prefix), "unused typed definition"));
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

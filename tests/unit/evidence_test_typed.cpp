// SPEC: SCHEMA-007, SCHEMA-028, SCHEMA-031, SCHEMA-032, SCHEMA-067.
#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <expected>
#include <limits>
#include <string>
#include <utility>
#include <vector>

namespace {
using N = cppl::artifact::SchemaNode;

bool well_formed(const N& statement) {
    return cppl::artifact::reduce_schema(cppl::artifact::encode_schema(statement), {}).has_value();
}

const N count{"data", 0, {N{"name_Count"}, N{"variant", 0, {N{"name_Zero"}}}, N{"variant", 1, {N{"name_Succ"}}}}};
const N zero{"ctor", 0, {count}};
const N pattern{"match", 0, {zero, N{"step", 1, {N{"name_Succ"}, N{"ref", 0}}}, N{"arm", 0, {N{"name_Zero"}, zero}}}};

N statement(const N& expression) {
    return {"law", 0, {N{"context"}, N{"given"}, N{"eq", 0, {expression, zero}}, N{"direct"}}};
}
} // namespace

CPPL_TEST(typed_implicit_sorts_come_only_from_closed_signature_components) {
    using cppl::artifact::encode_schema;
    using cppl::artifact::reduce_schema;
    const N a{"rigid", 0};
    const N b{"rigid", 1};
    const N nat{"natural"};
    const N sized{"sized", 0, {N{"integer"}, N{"local", 0}}};
    const auto specialize = [](const N& formal, const N& actual) {
        const N first{"law", 0, {N{"context", 0, {N{"sort"}, formal}}, N{"given"}, N{"top"}, N{"direct"}}};
        const auto prior = reduce_schema(encode_schema(first), {});
        CPPL_CHECK(prior.has_value());
        const N use{"forall_elim", 0, {N{"d" + prior->identity}, N{"ref", 2}}};
        const N context{"context", 0, {N{"sort"}, N{"sort"}, actual}};
        return reduce_schema(encode_schema(N{"law", 0, {context, N{"given"}, N{"top"}, use}}), {*prior});
    };
    for (const auto* tag : {"pi", "sigma"}) {
        const N same{tag, 0, {a, a}};
        CPPL_CHECK(specialize(same, N{tag, 0, {b, b}}));
        CPPL_CHECK(!specialize(same, N{tag, 0, {a, b}}));
        CPPL_CHECK(specialize(N{tag, 0, {nat, a}}, N{tag, 0, {nat, b}}));
        CPPL_CHECK(specialize(N{tag, 0, {a, nat}}, N{tag, 0, {b, nat}}));
        const auto escape = specialize(N{tag, 0, {nat, a}}, N{tag, 0, {nat, sized}});
        CPPL_CHECK(!escape);
        CPPL_CHECK(escape.error() == "unbound domain parameter");
    }
    const N pi{"pi", 0, {a, a}};
    const auto kind = specialize(pi, N{"fn", 0, {b, b, b}});
    CPPL_CHECK(!kind);
    CPPL_CHECK(kind.error() == "dependent function signature mismatch");
    const auto arity = specialize(pi, N{"pi", 0, {b, b, b}});
    CPPL_CHECK(!arity);
    CPPL_CHECK(arity.error() == "dependent signature arity mismatch");
    CPPL_CHECK(!specialize(N{"pi", 0, {a, a, a}}, pi));
}

CPPL_TEST(typed_match_rejects_malformed_unselected_branches_before_reduction) {
    CPPL_CHECK(well_formed(statement(pattern)));
    auto check_field = [](const N& body) {
        auto expr = pattern;
        expr.parts[1].parts[1] = body;
        return well_formed(statement(expr));
    };
    CPPL_CHECK(!check_field(N{"ref", 1}));
    CPPL_CHECK(!check_field(N{"int_lit", 1}));
    CPPL_CHECK(!check_field(N{"ctor", 1, {count}}));
    CPPL_CHECK(!check_field(N{"ctor", 0, {count, zero}}));
    CPPL_CHECK(!check_field(N{"ctor", 1, {count, N{"nat_lit"}}}));
    CPPL_CHECK(!check_field(N{"ctor", std::numeric_limits<std::size_t>::max(), {count}}));
    auto expr = pattern;
    expr.parts[1].parts[0] = N{"name_Zero"};
    CPPL_CHECK(!well_formed(statement(expr)));
    expr = pattern;
    expr.parts[1] = expr.parts[2];
    CPPL_CHECK(!well_formed(statement(expr)));
    expr.parts.pop_back();
    CPPL_CHECK(!well_formed(statement(expr)));
    expr = pattern;
    expr.parts[1].tag = "arm";
    CPPL_CHECK(!well_formed(statement(expr)));
    expr = pattern;
    expr.parts[1].slot = std::numeric_limits<std::size_t>::max();
    CPPL_CHECK(!well_formed(statement(expr)));
}

CPPL_TEST(typed_constructor_cases_reconstruct_the_entire_sequent) {
    using P = cppl::kernel::Proposition;
    const N value{"ref", 0};
    auto law = statement(value);
    law.parts[0].parts.push_back(count);
    law.parts[1].parts.push_back(law.parts[2]);
    law.parts[3] = N{"cases"};
    const auto claim = cppl::artifact::reduce_schema(cppl::artifact::encode_schema(law), {});
    CPPL_CHECK(claim);
    const auto no = P::falsity();
    const auto yes = P::implication(no, no);
    const auto base = P::implication(yes, yes);
    const auto step = P::implication(no, no);
    CPPL_CHECK(claim->goal == P::conjunction(base, step));
    // A non-data slot at position zero must never be used as the
    // predecessor of the following count.
    auto shifted = statement(N{"ref", 1});
    shifted.parts[0].parts = {N{"prop"}, count};
    shifted.parts[3] = N{"cases"};
    CPPL_CHECK(well_formed(shifted));
    law.parts[3].slot = 1;
    CPPL_CHECK(!well_formed(law));
    law.parts[3] = N{"cases", 0, {zero}};
    CPPL_CHECK(!well_formed(law));
    law.parts[3] = N{"cases"};
    law.tag = "numeric";
    const auto numeric = cppl::artifact::reduce_schema(cppl::artifact::encode_schema(law), {});
    CPPL_CHECK(!numeric);
    CPPL_CHECK(numeric.error() == "malformed structural case request");
    law.tag = "law";
    law.parts[1].parts.clear();
    law.parts[2] = N{"top"};
    CPPL_CHECK(!well_formed(law));

    // Seven independent chains would require 128 expanded sequents.
    // No prefix of the tree can discharge the whole theorem.
    for (std::size_t i = 0; i < 7; ++i) {
        if (i)
            law.parts[0].parts.push_back(count);
        law.parts[1].parts.push_back(N{"eq", 0, {N{"ref", i}, zero}});
    }
    const auto large = cppl::artifact::reduce_schema(cppl::artifact::encode_schema(law), {});
    CPPL_CHECK(!large);
    CPPL_CHECK(large.error() == "constructor case expansion limit");
}

CPPL_TEST(typed_nominals_reject_competing_declarations_and_non_free_chains) {
    const auto valid = [](const N& data) {
        auto law = statement(zero);
        law.parts[0].parts.push_back(data);
        return well_formed(law);
    };
    CPPL_CHECK(valid(count));
    auto altered = count;
    altered.parts[2].slot = 0;
    CPPL_CHECK(!valid(altered));
    altered = count;
    altered.parts[0] = N{"name_Shared"};
    CPPL_CHECK(!valid(altered));
    altered.parts[1].parts[0] = N{"name_First"};
    altered.parts[2].parts[0] = N{"name_Next"};
    CPPL_CHECK(valid(altered));
    altered.parts[1].slot = 1;
    CPPL_CHECK(!valid(altered));
    altered.parts[1].slot = 0;
    altered.parts[2].slot = 2;
    CPPL_CHECK(!valid(altered));
    altered.parts.resize(1);
    CPPL_CHECK(!valid(altered));
    for (std::size_t i = 0; i != 128; ++i)
        altered.parts.push_back({"variant", 0, {N{"name_V" + std::to_string(i)}}});
    CPPL_CHECK(valid(altered));
    altered.parts.push_back({"variant", 0, {N{"name_Excess"}}});
    CPPL_CHECK(!valid(altered));
}

// SPEC: SCHEMA-012, SCHEMA-039, SCHEMA-040. Build the prefix directly
// so a corrupt dependency is tested independently of the source encoder.
CPPL_TEST(typed_quotient_requires_an_ordered_closed_equivalence_group) {
    namespace a = cppl::artifact;
    std::vector<a::SchemaClaim> prefix;
    const auto read = [&](const N& node) {
        return a::reduce_schema(a::encode_schema(node), prefix);
    };
    const N relation{"eq", 0, {N{"ref", 0}, N{"ref", 1}}};
    const auto side = [&](const std::string& tag, const std::string& suffix) {
        return N{"scalar", 0, {N{"name_Q" + suffix}, N{tag, 0, {N{"name_Q"}, N{"integer"}, relation}}}};
    };
    const auto r = side("reflexive", "Reflexive");
    const auto s = side("symmetric", "Symmetric");
    const auto t = side("transitive", "Transitive");
    CPPL_CHECK(!read(s));
    CPPL_CHECK(!read(t));
    CPPL_CHECK(!read(side("reflexive", "Symmetric")));
    const auto add = [&](const N& node) {
        auto claim = read(node);
        CPPL_CHECK(claim.has_value());
        prefix.push_back(std::move(claim.value()));
    };
    add(r);
    CPPL_CHECK(!read(r));
    CPPL_CHECK(!read(t));
    auto changed = s;
    changed.parts[1].parts[2] = N{"top"};
    CPPL_CHECK(!read(changed));
    add(s);
    CPPL_CHECK(!read(statement(zero)));
    add(t);
    const auto digest = [&](std::size_t i) {
        return N{"d" + prefix.at(i).identity};
    };
    const N q{"quot", 0, {digest(0), digest(1), digest(2)}};
    const auto lift = [&](const N& domain, const N& body) {
        return N{"scalar", 0, {N{"name_fIndependent"}, N{"independent", 0, {N{"name_f"}, domain, N{"integer"}, body}}}};
    };
    const N x{"ref", 0};
    for (std::size_t i = 0; i != 3; ++i) {
        auto other = q;
        other.parts[i] = digest((i + 1) % 3);
        CPPL_CHECK(!read(lift(other, x)));
        other.parts.pop_back();
        CPPL_CHECK(!read(lift(other, x)));
    }
    auto recursive = q;
    auto excess = q;
    excess.parts.push_back(digest(0));
    CPPL_CHECK(!read(lift(excess, x)));
    recursive.slot = prefix.size();
    CPPL_CHECK(!read(lift(recursive, x)));
    CPPL_CHECK(!read(lift(q, N{"ref", 1})));
    CPPL_CHECK(!read(lift(q, N{"nat_lit"})));
    CPPL_CHECK(!read(lift(q, N{"project", 3, {digest(0), x}})));
    add(lift(q, x));
    const auto project = [&](const N& fn) {
        return N{
            "scalar",
            0,
            {N{"name_use"}, N{"theorem", 0, {N{"context", 0, {q}}, N{"given"}, N{"eq", 0, {fn, fn}}, N{"direct"}}}}};
    };
    CPPL_CHECK(read(project(N{"project", 3, {digest(3), x}})));
    CPPL_CHECK(!read(project(N{"project", 3, {digest(1), x}})));
    CPPL_CHECK(!read(project(N{"project", 2, {digest(2), x}})));
    CPPL_CHECK(!read(project(N{"project", 3, {digest(3), N{"int_lit"}}})));
    CPPL_CHECK(!read(project(N{"project", 4, {digest(3), x}})));
    CPPL_CHECK(!read(project(N{"add", 0, {x, x}})));
}

// SPEC: SCHEMA-027, SCHEMA-028, SCHEMA-037, SCHEMA-038.
CPPL_TEST(typed_scalar_models_preserve_domains_decisions_and_expansion_limits) {
    namespace a = cppl::artifact;
    const auto model = [](const N& expr) {
        N claim{"theorem", 0, {N{"context", 0, {N{"natural"}}}, N{"given"}, N{"eq", 0, {expr, expr}}, N{"direct"}}};
        const auto text = a::encode_schema({"scalar", 0, {N{"name_model"}, claim}});
        CPPL_CHECK(!text.empty());
        return a::reduce_schema(text, {});
    };
    const N n{"ref", 0}, z{"int_lit", 1}, k{"nat_lit", 2};
    const auto cut = model(N{"natSub", 0, {n, k}});
    CPPL_CHECK(cut);
    CPPL_CHECK(model(N{"toInt", 0, {n}}));
    CPPL_CHECK(!model(N{"toInt", 0, {z}}));
    CPPL_CHECK(!model(N{"sub", 0, {n, k}}));
    CPPL_CHECK(!model(N{"natSub", 0, {z, z}}));
    CPPL_CHECK(!model(N{"truncMod", 0, {n, k}}));
    CPPL_CHECK(!model(N{"euclidMod", 0, {n, z}}));
    CPPL_CHECK(!model(N{"natDiv", 0, {z, z}}));
    CPPL_CHECK(!model(N{"divide", 0, {n, k}}));
    CPPL_CHECK(!model(N{"decide", 0, {n}}));
    CPPL_CHECK(!model(N{"decide", 0, {N{"eq", 0, {n, z}}}}));
    CPPL_CHECK(!model(N{"choice", 0, {N{"top"}, n, z}}));
    CPPL_CHECK(!model(N{"choice", 0, {N{"bottom"}, z, n}}));
    CPPL_CHECK(model(N{"decide", 0, {N{"lt", 0, {n, k}}}}));
    const auto truncated = model(N{"truncDiv", 0, {z, z}});
    const auto euclidean = model(N{"euclidDiv", 0, {z, z}});
    CPPL_CHECK(truncated && euclidean && truncated->goal != euclidean->goal);
    N expanded{"int_lit", 2};
    for (std::size_t i = 0; i != 10; ++i)
        expanded = N{"euclidMod", 0, {z, expanded}};
    const auto failed = model(expanded);
    CPPL_CHECK(!failed);
    CPPL_CHECK(failed.error() == "scalar substitution limit");
}

// SCHEMA-037, SCHEMA-038, SCHEMA-067.
CPPL_TEST(typed_residue_replay_keeps_the_divisor_and_the_entire_context) {
    const N z{"integer"}, x{"ref", 0}, y{"ref", 1}, d{"ref", 2}, t{"ref", 3};
    const N ctx{"context", 0, {z, z, z, z}}, edge{"residue"}, given{"given"};
    const auto eq = [](const N& l, const N& r) {
        return N{"eq", 0, {l, r}};
    };
    const auto add = [](const N& l, const N& r) {
        return N{"add", 0, {l, r}};
    };
    const auto rem = [&](const N& n) {
        return N{"euclidMod", 0, {n, d}};
    };
    const auto replay = [&](const N& l, const N& r, const N& facts, const N& plan) {
        return well_formed({"scalar", 0, {N{"name_period"}, N{"theorem", 0, {ctx, facts, eq(l, r), plan}}}});
    };
    const N reduced = rem(x), shifted = rem(add(x, d));
    CPPL_CHECK(replay(shifted, reduced, given, edge));
    CPPL_CHECK(!replay(shifted, reduced, given, N{"residue", 1}));
    CPPL_CHECK(!replay(shifted, reduced, given, N{"residue", 0, {x}}));
    CPPL_CHECK(!replay(shifted, N{"euclidMod", 0, {x, y}}, given, edge));
    CPPL_CHECK(!replay(shifted, N{"truncMod", 0, {x, d}}, given, edge));
    CPPL_CHECK(!replay(shifted, rem(add(x, y)), given, edge));
    CPPL_CHECK(!replay(shifted, rem(N{"euclidMod", 0, {x, y}}), given, edge));
    CPPL_CHECK(!replay(shifted, rem(N{"truncDiv", 0, {x, d}}), given, edge));
    CPPL_CHECK(!replay(shifted, rem(N{"choice", 0, {eq(t, x), x, y}}), given, edge));
    CPPL_CHECK(!replay(shifted, rem(N{"choice", 0, {N{"top"}, x, N{"nat_lit"}}}), given, edge));
    CPPL_CHECK(!replay(add(shifted, shifted), add(reduced, rem(y)), given, edge));
    CPPL_CHECK(!replay(add(shifted, shifted), add(rem(y), reduced), given, edge));
    CPPL_CHECK(!replay(add(shifted, x), add(reduced, y), given, edge));
    CPPL_CHECK(!replay(add(shifted, x), N{"sub", 0, {reduced, x}}, given, edge));
    CPPL_CHECK(!replay(x, add(x, d), given, edge));
    CPPL_CHECK(!replay(rem(N{"mul", 0, {d, t}}), reduced, given, edge));
    CPPL_CHECK(!replay(rem(N{"mul", 0, {x, t}}), reduced, given, edge));
    const N facts{"given", 0, {eq(rem(y), reduced)}};
    CPPL_CHECK(replay(rem(add(t, x)), rem(add(t, y)), facts, edge));
    CPPL_CHECK(!replay(rem(add(t, x)), rem(add(t, y)), given, edge));
    CPPL_CHECK(!replay(rem(add(t, x)), rem(add(y, y)), facts, edge));
    CPPL_CHECK(!replay(rem(add(t, x)), rem(N{"sub", 0, {t, y}}), facts, edge));
    CPPL_CHECK(!replay(rem(add(t, x)), rem(add(t, t)), facts, edge));
}

CPPL_TEST(typed_branch_witness_is_bound_only_in_its_own_arm) {
    const N i{"ref", 0}, s{"ref", 1}, duty{"lt", 0, {i, N{"size", 0, {s}}}};
    const N context{"context", 0, {N{"natural"}, N{"seq", 0, {N{"integer"}}}}};
    const N zero_value{"int_lit"};
    const N read{"at", 0, {s, i, N{"case_witness", 0}}};
    const auto branch = [&](const N& yes, const N& no) {
        return N{"branch", 0, {duty, yes, no}};
    };
    const auto check = [&](const N& l, const N& r) {
        return well_formed({"law", 0, {context, N{"given"}, N{"eq", 0, {l, r}}, N{"direct"}}});
    };
    const N valid = branch(read, zero_value);
    CPPL_CHECK(check(valid, valid));
    const N named{"given", 0, {N{"named", 0, {duty}}}};
    const auto under_premise = [&](const N& lhs) {
        return cppl::artifact::reduce_schema(
            cppl::artifact::encode_schema({"law", 0, {context, named, N{"eq", 0, {lhs, zero_value}}, N{"direct"}}}),
            {});
    };
    // A premise with ordinal zero never discharges a missing case binder.
    CPPL_CHECK(!under_premise(read));
    CPPL_CHECK(under_premise(N{"at", 0, {s, i, N{"witness", 0}}}));
    CPPL_CHECK(!check(valid, read));
    CPPL_CHECK(!check(branch(zero_value, read), zero_value));
    auto bad = read;
    bad.parts.back().slot = 1;
    CPPL_CHECK(!check(branch(bad, zero_value), zero_value));
    bad.parts.back() = N{"witness", 0};
    CPPL_CHECK(!check(branch(bad, zero_value), zero_value));
    bad.parts.back() = N{"case_witness", 0, {i}};
    CPPL_CHECK(!check(branch(bad, zero_value), zero_value));
    auto malformed = valid;
    malformed.slot = 1;
    CPPL_CHECK(!check(malformed, zero_value));
    const auto wrong_ordinal = under_premise(malformed);
    CPPL_CHECK(!wrong_ordinal);
    CPPL_CHECK(wrong_ordinal.error() == "malformed branch");
    malformed.parts.pop_back();
    CPPL_CHECK(!check(malformed, zero_value));
    CPPL_CHECK(!check(N{"choice", 0, {duty, read, zero_value}}, zero_value));
}

CPPL_TEST(typed_mixed_observations_require_the_opaque_path_and_the_scalar_guard) {
    namespace a = cppl::artifact;
    const N z{"integer"}, t{"rigid", 0}, x{"ref", 2}, y{"ref", 3};
    const N ctx{"context", 0, {N{"sort"}, N{"fn", 0, {t, z, z}}, t, t, z, z}};
    const N lhs{"call", 1, {x, N{"ref", 4}}}, rhs{"call", 1, {y, N{"ref", 5}}};
    const N eq{"eq", 0, {x, y}};
    const auto observe = [&](std::size_t tag, const N& premise, const N& body) {
        return a::reduce_schema(a::encode_schema({"numeric", tag, {ctx, N{"given", 0, {premise}}, body, N{"direct"}}}),
                                {});
    };
    const auto scalar = [&](N context, N given, N goal) {
        const N claim{"theorem", 0, {std::move(context), std::move(given), std::move(goal), N{"direct"}}};
        return a::reduce_schema(a::encode_schema({"scalar", 0, {N{"name_tuple"}, claim}}), {});
    };
    const N order{"le", 0, {lhs, rhs}}, top{"top"};
    const N i{"ref", 0}, u{"ref", 1}, j{"ref", 2}, v{"ref", 3};
    const N guard{"imp", 0, {N{"eq", 0, {i, j}}, N{"eq", 0, {u, v}}}};
    const N types{"context", 0, {z, z, z, z}}, goal{"le", 0, {u, v}};
    const auto related = observe(1, eq, order);
    const auto conditional = scalar(types, N{"given", 0, {top, guard}}, goal);
    CPPL_CHECK(related && conditional && related->goal == conditional->goal);
    const auto unrelated = observe(1, top, order);
    const auto independent = scalar(types, N{"given", 0, {top}}, goal);
    CPPL_CHECK(unrelated && independent && unrelated->goal == independent->goal);
    const auto old = observe(0, top, order);
    const auto opaque = scalar(N{"context", 0, {z, z}}, N{"given", 0, {top}}, N{"le", 0, {i, u}});
    CPPL_CHECK(old && opaque && old->goal == opaque->goal);
    CPPL_CHECK(old->identity != unrelated->identity);
    CPPL_CHECK(!observe(2, top, order));
    CPPL_CHECK(!observe(1, top, eq));
    CPPL_CHECK(!observe(1, N{"imp", 0, {N{"bottom"}, eq}}, order));
    for (const auto& bad :
         {N{"natDiv", 0, {lhs, rhs}}, N{"truncDiv", 1, {lhs, rhs}}, N{"truncDiv", 0, {lhs, N{"nat_lit"}}},
          N{"euclidMod", 0, {lhs, rhs, lhs}}, N{"natMod", 0, {N{"nat_lit"}, rhs}}}) {
        // Check the model before looking at the chosen arm.
        const N choice{"choice", 0, {top, lhs, bad}};
        CPPL_CHECK(!observe(1, top, N{"eq", 0, {choice, lhs}}));
    }
}

CPPL_TEST(typed_observations_reconstruct_every_scalar_coordinate_and_guard) {
    const N z{"integer"};
    const N fn{"fn", 0, {z, z, z}};
    const N x{"ref", 1}, y{"ref", 2};
    const N context{"context", 0, {fn, z, z}};
    const N left{"call", 0, {x, x}}, right{"call", 0, {x, y}};
    const auto observe = [&](N goal) {
        return cppl::artifact::reduce_schema(
            cppl::artifact::encode_schema({"numeric", 0, {context, N{"given"}, std::move(goal), N{"direct"}}}), {});
    };
    const auto claim = observe({"le", 0, {left, right}});
    const N first{"ref", 0}, a{"ref", 1}, second{"ref", 2}, b{"ref", 3};
    const N guard{"imp", 0, {N{"eq", 0, {first, second}}, N{"eq", 0, {a, b}}}};
    const N equivalent{
        "theorem", 0, {N{"context", 0, {z, z, z, z}}, N{"given", 0, {guard}}, N{"le", 0, {a, b}}, N{"direct"}}};
    const auto expected =
        cppl::artifact::reduce_schema(cppl::artifact::encode_schema({"scalar", 0, {N{"name_pairs"}, equivalent}}), {});
    CPPL_CHECK(claim && expected && claim->goal == expected->goal);
    CPPL_CHECK(claim->identity != expected->identity);
    const auto symmetric = observe({"le", 0, {right, left}});
    CPPL_CHECK(symmetric && symmetric->goal != claim->goal);
    CPPL_CHECK(!observe({"le", 0, {left, N{"call", 0, {x, N{"nat_lit"}}}}}));
    CPPL_CHECK(!observe({"le", 1, {left, right}}));
    CPPL_CHECK(!observe({"le", 0, {left, N{"add", 0, {x, N{"nat_lit"}}}}}));
    CPPL_CHECK(!observe({"le", 0, {left, N{"mul", 0, {N{"ref", 3}, x}}}}));
    CPPL_CHECK(!observe({"le", 0, {left, N{"sub", 1, {x, y}}}}));
    N pairs{"top"};
    for (std::size_t i = 0; i < 12; ++i) {
        const N point{"call", 0, {x, N{"int_lit", i}}};
        pairs = N{"and", 0, {std::move(pairs), N{"eq", 0, {x, point}}}};
        if (i == 10)
            CPPL_CHECK(observe(pairs));
    }
    const auto limit = observe(pairs);
    CPPL_CHECK(!limit);
    CPPL_CHECK(limit.error() == "observation pair limit");
}

CPPL_TEST(typed_equality_paths_retain_the_whole_conjunction_and_bound_their_depth) {
    const auto eq = [](std::size_t x, std::size_t y) {
        return N{"eq", 0, {N{"ref", x}, N{"ref", y}}};
    };
    const N domain{"seq", 0, {N{"integer"}}};
    const N context{"context", 0, std::vector<N>(34, domain)};
    const auto claim = [&](N given, N goal) {
        return cppl::artifact::reduce_schema(
            cppl::artifact::encode_schema({"law", 0, {context, std::move(given), std::move(goal), N{"direct"}}}), {});
    };
    const N ab = eq(0, 1), cb = eq(2, 1), ac = eq(0, 2);
    const N chain{"and", 0, {ab, cb}};
    const N given{"given", 0, {chain}};
    const auto expected = claim(given, chain);
    const auto traversed = claim(given, ac);
    CPPL_CHECK(expected && traversed && expected->goal == traversed->goal);
    const auto unrelated = claim(given, eq(0, 3));
    CPPL_CHECK(unrelated && unrelated->goal != traversed->goal);
    const auto size = [](std::size_t x) {
        return N{"size", 0, {N{"ref", x}}};
    };
    const auto sizes = claim(given, N{"eq", 0, {size(0), size(2)}});
    CPPL_CHECK(sizes && sizes->goal == traversed->goal);
    N long_path = given;
    for (std::size_t i = 2; i < 32; ++i)
        long_path.parts.push_back(eq(i, i + 1));
    CPPL_CHECK(claim(long_path, eq(0, 32)));
    long_path.parts.push_back(eq(32, 33));
    const auto too_long = claim(long_path, eq(0, 33));
    CPPL_CHECK(!too_long);
    CPPL_CHECK(too_long.error() == "typed equality path limit");
}

CPPL_TEST(typed_collection_equality_demands_complete_quantified_premises) {
    namespace k = cppl::kernel;
    using P = k::Proposition;
    const N a{"ref", 0}, b{"ref", 1}, i{"ref", 2}, key{"boolean"};
    const N set{"set", 0, {key}}, map{"map", 0, {key, N{"natural"}}};
    const N left{"contains", 0, {a, i}}, right{"contains", 0, {b, i}};
    const N iff{"iff", 0, {left, right}}, ab{"imp", 0, {left, right}}, ba{"imp", 0, {right, left}};
    const auto claim = [&](const N& type, const std::vector<N>& facts) {
        N given{"given"};
        for (const auto& point : facts)
            given.parts.push_back({"all", 0, {key, point}});
        const N context{"context", 0, {type, type}};
        const N law{"law", 0, {context, std::move(given), N{"eq", 0, {a, b}}, N{"direct"}}};
        const auto result = cppl::artifact::reduce_schema(cppl::artifact::encode_schema(law), {});
        CPPL_CHECK(result.has_value());
        return result.value().goal;
    };
    const auto token = k::Type::value("cppl:typed-law-atom");
    const auto one = P::equality(token, k::Term::variable({1}), k::Term::variable({0}));
    const auto two = P::equality(token, k::Term::variable({2}), k::Term::variable({0}));
    const auto single = P::for_all(token, P::for_all(token, P::implication(one, one)));
    const auto both = P::for_all(
        token,
        P::for_all(token, P::for_all(token, P::implication(one, P::implication(two, P::conjunction(one, two))))));
    CPPL_CHECK(claim(set, {iff}) == single);
    CPPL_CHECK(claim(set, {ab, ba}) == both);
    CPPL_CHECK(claim(set, {ab}) != single);
    CPPL_CHECK(claim(set, {ba}) != single);
    CPPL_CHECK(claim(set, {N{"or", 0, {iff, N{"top"}}}}) != single);
    const auto read = [&](const N& m, const N& condition) {
        const N value{"at", 0, {m, i, N{"case_witness"}}};
        return N{"branch", 0, {condition, value, N{"nat_lit"}}};
    };
    const N reads{"eq", 0, {read(a, left), read(b, right)}};
    CPPL_CHECK(claim(map, {iff, reads}) == both);
    CPPL_CHECK(claim(map, {N{"and", 0, {iff, reads}}}) == single);
    CPPL_CHECK(claim(map, {iff}) != single);
    CPPL_CHECK(claim(map, {reads}) != single);
    CPPL_CHECK(claim(map, {iff, N{"eq", 0, {read(a, left), read(a, left)}}}) != both);
    auto missing = reads;
    missing.parts[1].parts[1] = N{"nat_lit"};
    CPPL_CHECK(claim(map, {iff, missing}) != both);
}

CPPL_TEST(typed_quantified_candidates_use_only_closed_applications_of_the_exact_domain) {
    const N t{"rigid", 0}, u{"rigid", 1};
    const N context{"context", 0, {N{"sort"}, N{"sort"}, N{"fn", 0, {t, t}}, N{"fn", 0, {t, u}}, t}};
    const N x{"ref", 4}, local{"ref", 5}, fx{"call", 2, {x}}, gx{"call", 3, {x}};
    const auto observe = [&](N term, N value, N extra) {
        const N goal{"some", 0, {t, N{"eq", 0, {local, std::move(term)}}}};
        const N given{"given", 0, {N{"eq", 0, {std::move(value), std::move(extra)}}}};
        return cppl::artifact::reduce_schema(
            cppl::artifact::encode_schema({"law", 0, {context, given, goal, N{"direct"}}}), {});
    };
    const auto closed = observe(fx, gx, gx);
    CPPL_CHECK(closed);
    // f(local) is well typed *inside* the binder. It cannot provide
    // a witness to the same binder in the enclosing telescope.
    const auto under = observe(N{"call", 2, {local}}, gx, gx);
    CPPL_CHECK(under && closed->goal != under->goal);
    CPPL_CHECK(!observe(N{"call", 2, {N{"ref", 6}}}, gx, gx));
    CPPL_CHECK(!observe(gx, fx, fx));
    CPPL_CHECK(!observe(fx, gx, fx));
}

CPPL_TEST(typed_finite_quantifiers_require_the_original_domain_and_a_checked_body) {
    using cppl::artifact::encode_schema;
    using cppl::artifact::reduce_schema;
    using P = cppl::kernel::Proposition;
    const N empty{"fin", 0, {N{"nat_lit"}}};
    const N one{"fin", 0, {N{"nat_lit", 1}}};
    const N call{"call", 0, {N{"ref", 1}}};
    const auto reduce = [](const N& input, const N& domain, const N& body, bool universal) {
        const N context{"context", 0, {N{"fn", 0, {input, N{"prop"}}}}};
        const N quantified{universal ? "all" : "some", 0, {domain, body}};
        return reduce_schema(encode_schema({"law", 0, {context, N{"given"}, quantified, N{"direct"}}}), {});
    };
    const auto all = reduce(empty, empty, call, true);
    const auto none = reduce(empty, empty, call, false);
    CPPL_CHECK(all && all->goal == P::implication(P::falsity(), P::falsity()));
    CPPL_CHECK(none && none->goal == P::falsity());
    const auto universal = reduce(one, one, call, true);
    const auto existential = reduce(one, one, call, false);
    CPPL_CHECK(universal && universal->goal != all->goal);
    CPPL_CHECK(existential && existential->goal != none->goal);
    CPPL_CHECK(!reduce(one, empty, call, true));
    CPPL_CHECK(!reduce(empty, empty, N{"call", 0, {N{"ref", 2}}}, false));
    CPPL_CHECK(!reduce(empty, empty, N{"ref", 1}, true));
    CPPL_CHECK(!reduce(empty, N{"fin", 0, {N{"int_lit"}}}, N{"top"}, true));
    CPPL_CHECK(!reduce(empty, N{"fin", 0, {N{"ref", 1}}}, N{"top"}, true));
    CPPL_CHECK(!reduce(empty, N{"fin"}, N{"top"}, true));
}

CPPL_TEST(typed_product_replay_checks_each_field_equation_and_the_induction_scope) {
    const N t{"rigid", 0}, nat{"natural"}, op{"field_at", 0}, e{"field_at", 1}, it{"field_at", 2};
    const N structure{"dict",
                      0,
                      {N{"name_Products"}, t, N{"field", 0, {N{"name_op"}, N{"fn", 0, {t, t, t}}}},
                       N{"field", 0, {N{"name_unit"}, t}}, N{"field", 0, {N{"name_repeat"}, N{"fn", 0, {nat, t, t}}}}}};
    const N context{"context", 0, {N{"sort"}, structure, t, t, nat}};
    const N unit{"member", 1, {e}}, x{"ref", 2}, y{"ref", 3}, n{"ref", 4}, a{"ref", 5}, b{"ref", 6}, c{"ref", 7};
    const auto apply = [&](const N& l, const N& r) {
        return N{"invoke", 1, {op, l, r}};
    };
    const auto power = [&](const N& k, const N& l) {
        return N{"invoke", 1, {it, k, l}};
    };
    const auto eq = [](const N& l, const N& r) {
        return N{"eq", 0, {l, r}};
    };
    const auto all = [&](const N& body) {
        return N{"all", 0, {t, body}};
    };
    const N next{"add", 0, {a, N{"nat_lit", 1}}};
    const N given{"given",
                  0,
                  {all(all(all(eq(apply(apply(a, b), c), apply(a, apply(b, c)))))),
                   all(all(eq(apply(a, b), apply(b, a)))), all(eq(apply(unit, a), a)), all(eq(apply(a, unit), a)),
                   all(eq(power(N{"nat_lit"}, a), unit)),
                   N{"all", 0, {nat, all(eq(power(next, b), apply(power(a, b), b)))}}}};
    const N edge{"factors", 1, {N{"operation", 0}, N{"neutral", 1}, N{"iterate", 2}}};
    const auto goal = eq(power(n, apply(x, y)), apply(power(n, x), power(n, y)));
    const auto valid = [&](const N& premises, const N& conclusion, const N& plan) {
        return well_formed({"law", 0, {context, premises, conclusion, plan}});
    };
    CPPL_CHECK(valid(given, goal, edge));
    for (std::size_t i = 0; i < given.parts.size(); ++i) {
        auto wrong = given;
        wrong.parts[i] = N{"top"};
        CPPL_CHECK(!valid(wrong, goal, edge));
    }
    auto dependent = given;
    dependent.parts.push_back(eq(n, n));
    CPPL_CHECK(!valid(dependent, goal, edge));
    CPPL_CHECK(!valid(given, eq(power(n, power(n, x)), power(n, power(n, x))), edge));
    CPPL_CHECK(!valid(given, eq(power(n, apply(x, y)), apply(power(n, y), power(n, y))), edge));
    CPPL_CHECK(!valid(given, eq(power(n, x), apply(power(n, x), power(n, x))), edge));
    CPPL_CHECK(!valid(given, eq(power(n, x), power(N{"nat_lit"}, x)), edge));
    CPPL_CHECK(!valid(given, eq(power(n, x), x), edge));
    for (std::size_t i = 0; i < edge.parts.size(); ++i) {
        auto wrong = edge;
        wrong.parts[i].slot = 5;
        CPPL_CHECK(!valid(given, goal, wrong));
    }
    auto malformed = edge;
    malformed.parts.push_back(N{"top"});
    CPPL_CHECK(!valid(given, goal, malformed));
    auto facts = given;
    facts.parts.push_back(eq(apply(x, y), unit));
    facts.parts.push_back(eq(apply(x, x), unit));
    auto balanced = edge;
    balanced.parts[2] = N{"balance", 0, {N{"insert", 7}, N{"insert", 6}}};
    CPPL_CHECK(valid(facts, eq(y, x), balanced));
    CPPL_CHECK(!valid(facts, eq(x, y), balanced));
    balanced.parts[2].parts[0].slot = 4;
    CPPL_CHECK(!valid(facts, eq(y, x), balanced));
}

CPPL_TEST(typed_ordered_family_checks_the_prefix_before_its_indices_and_result) {
    const N universe{"sort", 0, {N{"base", 0}}};
    const N nat{"natural"}, index{"fin", 0, {N{"ref", 2}}};
    const N signature{"telescope", 0, {N{"level"}, universe, nat, index}};
    const N family{"family", 0, {signature, universe}};
    const N actual{"fiber", 0, {N{"numeral", 1}, N{"rigid", 1}, N{"ref", 2}, N{"ref", 3}}};
    const auto accepts = [&](const N& decl, const N& application) {
        const N context{"context", 0, {decl, N{"sort", 1}, nat, index, application}};
        return well_formed({"law", 0, {context, N{"given"}, N{"top"}, N{"direct"}}});
    };
    CPPL_CHECK(accepts(family, actual));
    const N forward{"telescope", 0, {N{"sort", 0, {N{"base", 1}}}, N{"level"}}};
    CPPL_CHECK(!accepts(N{"family", 0, {forward, N{"sort"}}}, N{"fiber", 0, {N{"rigid", 1}, N{"numeral", 1}}}));
    const N unused{"family", 0, {N{"telescope", 0, {N{"level"}}}, N{"sort"}}};
    CPPL_CHECK(accepts(unused, N{"fiber", 0, {N{"numeral", 0}}}));
    CPPL_CHECK(!accepts(unused, N{"fiber", 0, {N{"ref", 2}}}));
    CPPL_CHECK(!accepts(unused, N{"fiber", 0, {N{"numeral", 256}}}));
    auto wrong = actual;
    wrong.parts[0].slot = 0;
    CPPL_CHECK(!accepts(family, wrong));
    wrong = actual;
    wrong.parts[0] = N{"ref", 2};
    CPPL_CHECK(!accepts(family, wrong));
    wrong = actual;
    wrong.parts[1] = N{"rigid", 2};
    CPPL_CHECK(!accepts(family, wrong));
    wrong = actual;
    wrong.parts[2] = N{"nat_lit", 2};
    CPPL_CHECK(!accepts(family, wrong));
    wrong = actual;
    wrong.parts.pop_back();
    CPPL_CHECK(!accepts(family, wrong));
    wrong = actual;
    wrong.parts.push_back(N{"nat_lit"});
    CPPL_CHECK(!accepts(family, wrong));
    wrong = family;
    wrong.parts[0].parts[1].parts[0].slot = 1;
    CPPL_CHECK(!accepts(wrong, actual));
    wrong = family;
    wrong.parts[0].parts.back().parts.front().slot = 3;
    CPPL_CHECK(!accepts(wrong, actual));
    wrong = family;
    wrong.parts[1].parts[0].slot = 2;
    CPPL_CHECK(!accepts(wrong, actual));
    wrong = family;
    wrong.parts[1].slot = 255;
    CPPL_CHECK(!accepts(wrong, actual));
    wrong = family;
    wrong.parts[0].slot = 1;
    CPPL_CHECK(!accepts(wrong, actual));
}

CPPL_TEST(typed_collections_preserve_levels_and_require_the_actual_equality_decision) {
    const N t{"rigid", 0}, u{"rigid", 1}, x{"ref", 3}, y{"ref", 4};
    const N nat{"natural"}, one{"nat_lit", 1};
    const N signature{"fn", 0, {t, t, N{"boolean"}}};
    const N context{"context", 0, {N{"sort", 1}, N{"sort", 1}, signature, t, t, N{"map", 0, {t, nat}}}};
    const N lhs{"ref", 6}, rhs{"ref", 7};
    const N holds{"holds", 0, {N{"call", 2, {lhs, rhs}}}};
    const N equal{"eq", 0, {lhs, rhs}};
    const N fact{"all", 0, {t, N{"all", 0, {t, N{"iff", 0, {holds, equal}}}}}};
    const N member{"contains", 0, {N{"ref", 5}, x}};
    const auto valid = [&](const N& premise, const N& goal) {
        return well_formed({"law", 0, {context, N{"given", 0, {premise}}, goal, N{"direct"}}});
    };
    CPPL_CHECK(valid(fact, member));
    CPPL_CHECK(!valid(N{"top"}, member));
    auto changed = fact;
    changed.parts[1].parts[1].tag = "imp";
    CPPL_CHECK(!valid(changed, member));
    changed = fact;
    changed.parts[1].parts[1].parts[1].parts[0] = rhs;
    CPPL_CHECK(!valid(changed, member));
    changed = fact;
    changed.parts[1].parts[1].parts[0].parts[0].parts[1] = lhs;
    CPPL_CHECK(!valid(changed, member));
    const N guard{"eq", 0, {x, y}};
    const N choice{"choice", 0, {guard, one, N{"nat_lit"}}};
    CPPL_CHECK(valid(N{"top"}, N{"lt", 0, {N{"nat_lit"}, choice}}));
    CPPL_CHECK(!valid(N{"top"}, N{"holds", 0, {N{"decide", 0, {guard}}}}));
    CPPL_CHECK(valid(fact, N{"holds", 0, {N{"decide", 0, {guard}}}}));
    CPPL_CHECK(!valid(N{"top"}, N{"eq", 0, {N{"mul", 0, {one, choice}}, one}}));
    auto wrong = choice;
    wrong.parts[1] = N{"int_lit", 1};
    CPPL_CHECK(!valid(N{"top"}, N{"le", 0, {N{"nat_lit"}, wrong}}));
    wrong = choice;
    wrong.parts[2] = one;
    CPPL_CHECK(!valid(N{"top"}, N{"lt", 0, {N{"nat_lit"}, wrong}}));
    wrong = choice;
    wrong.parts[0].parts[1] = N{"ref", 6};
    CPPL_CHECK(!valid(N{"top"}, N{"le", 0, {N{"nat_lit"}, wrong}}));
    const auto value = [&](const N& type) {
        auto ctx = context;
        ctx.parts.push_back(type);
        return well_formed({"law", 0, {ctx, N{"given"}, N{"top"}, N{"direct"}}});
    };
    CPPL_CHECK(value(N{"seq", 0, {u}}));
    CPPL_CHECK(value(N{"sized", 0, {u, one}}));
    CPPL_CHECK(!value(N{"map", 0, {u, N{"integer"}}}));
    CPPL_CHECK(!value(N{"set", 0, {u}}));
    CPPL_CHECK(!value(N{"seq", 0, {N{"rigid", 2}}}));
}

CPPL_TEST(typed_selector_specialization_requires_an_unconditional_fact_at_the_same_domain) {
    const N one{"fin", 0, {N{"nat_lit", 1}}};
    const N two{"fin", 0, {N{"nat_lit", 2}}};
    const N signature{"fn", 0, {N{"natural"}, N{"prop"}}};
    const N context{"context", 0, {signature, signature}};
    const N index{"value", 0, {N{"ref", 2}}};
    const N call{"call", 0, {index}};
    const N fact{"all", 0, {one, call}};
    const auto reduce = [&](const N& premise, const N& domain, const N& property) {
        const N goal{"some", 0, {domain, property}};
        return well_formed({"numeric", 0, {context, N{"given", 0, {premise}}, goal, N{"direct"}}});
    };
    CPPL_CHECK(reduce(fact, one, call));
    CPPL_CHECK(reduce(N{"and", 0, {N{"top"}, fact}}, one, N{"and", 0, {call, call}}));
    CPPL_CHECK(!reduce(fact, two, call));
    CPPL_CHECK(!reduce(fact, one, N{"call", 1, {index}}));
    CPPL_CHECK(!reduce(fact, one, N{"call", 0, {N{"nat_lit", 1}}}));
    CPPL_CHECK(!reduce(N{"or", 0, {N{"top"}, fact}}, one, call));
    CPPL_CHECK(!reduce(N{"imp", 0, {N{"bottom"}, fact}}, one, call));
    CPPL_CHECK(!reduce(N{"all", 0, {one, N{"imp", 0, {N{"bottom"}, call}}}}, one, call));
    CPPL_CHECK(!reduce(N{"all", 0, {one, N{"call", 0, {N{"ref", 3}}}}}, one, call));
}

CPPL_TEST(typed_witness_applications_keep_the_equality_and_the_entire_specialized_property) {
    const N nat{"natural"}, f{"fn", 0, {nat, nat}}, pred{"fn", 0, {nat, nat, N{"prop"}}};
    const N context{"context", 0, {nat, f, pred}}, n{"ref", 0}, j{"ref", 3};
    const N next{"add", 0, {n, N{"nat_lit", 1}}}, at_n{"call", 1, {n}}, at_j{"call", 1, {j}};
    const auto eq = [](const N& a, const N& b) {
        return N{"eq", 0, {a, b}};
    };
    const auto both = [](const N& a, const N& b) {
        return N{"and", 0, {a, b}};
    };
    const auto p = [](const N& a, const N& b) {
        return N{"call", 2, {a, b}};
    };
    const auto reduce = [&](const N& h, const N& body) {
        const N goal{"some", 0, {nat, body}};
        const N law{"numeric", 0, {context, N{"given", 0, {h}}, goal, N{"direct"}}};
        return cppl::artifact::reduce_schema(cppl::artifact::encode_schema(law), {});
    };
    const N top{"top"}, guard = eq(j, next), test{"lt", 0, {n, j}}, checked{"lt", 0, {n, next}};
    const auto actual = reduce(p(next, next), both(p(j, j), test));
    const auto expected = reduce(top, both(guard, both(top, checked)));
    CPPL_CHECK(actual && expected && actual->goal == expected->goal);
    CPPL_CHECK(!reduce(p(next, n), both(p(j, j), test)));
    CPPL_CHECK(!reduce(p(n, next), both(p(j, j), test)));
    CPPL_CHECK(!reduce(top, eq(at_j, at_n)));
    CPPL_CHECK(!reduce(top, both(eq(j, at_j), eq(at_j, at_n))));
    CPPL_CHECK(!reduce(top, both(guard, p(j, j))));
    const auto fixed = reduce(top, both(guard, eq(at_j, at_n)));
    const N at_next{"call", 1, {next}};
    const auto closed = reduce(top, both(guard, both(eq(next, next), eq(at_next, at_n))));
    CPPL_CHECK(fixed && closed && fixed->goal == closed->goal);
    const N one{"fin", 0, {N{"nat_lit", 1}}}, two{"fin", 0, {N{"nat_lit", 2}}};
    const auto finite = [&](const N& type) {
        const N ctx{"context", 0, {N{"fn", 0, {one, nat}}, type}};
        const N local{"ref", 2}, outer{"ref", 1}, call{"call", 0, {local}};
        const N property = both(eq(N{"value", 0, {local}}, N{"value", 0, {outer}}), eq(call, call));
        return well_formed({"numeric", 0, {ctx, N{"given"}, N{"some", 0, {one, property}}, N{"direct"}}});
    };
    CPPL_CHECK(finite(one));
    CPPL_CHECK(!finite(two));
}

CPPL_TEST(typed_finite_witness_preserves_the_strict_bound_and_shifts_outer_variables) {
    namespace k = cppl::kernel;
    using P = k::Proposition;
    using T = k::Term;
    const N upper{"ref", 0}, local{"ref", 1}, index{"value", 0, {local}};
    const N bound{"fin", 0, {upper}};
    const auto project = [&](const N& test) {
        const N goal{"some", 0, {bound, test}};
        const N context{"context", 0, {N{"natural"}}};
        return cppl::artifact::reduce_schema(
            cppl::artifact::encode_schema({"numeric", 0, {context, N{"given"}, goal, N{"direct"}}}), {});
    };
    const auto claim = project(N{"eq", 0, {index, upper}});
    const auto z = k::kMathInteger;
    const auto v = T::variable({0}), n = T::variable({1});
    const auto nonnegative = k::predicate(T::primitive(k::PrimOp::LessEqual, z, {T::literal(z, 0), v}), true);
    const auto below = k::predicate(T::primitive(k::PrimOp::Less, z, {v, n}), true);
    const auto property = P::equality(k::Type{z}, v, n);
    const auto body = P::conjunction(P::conjunction(nonnegative, below), property);
    const auto goal = P::for_all(k::Type{z}, P::implication(nonnegative, P::exists(k::Type{z}, body)));
    CPPL_CHECK(claim && claim->goal == goal);
    CPPL_CHECK(!project(N{"eq", 0, {index, local}}));
    CPPL_CHECK(!project(N{"lt", 0, {N{"value", 0, {upper}}, upper}}));
    CPPL_CHECK(!project(N{"some", 0, {N{"natural"}, N{"eq", 0, {index, N{"ref", 2}}}}}));
}

// SCHEMA-031. Even a vacuous or unused nested domain must be admissible.
CPPL_TEST(typed_finite_components_retain_the_bound_and_other_restrictions) {
    const N empty{"fin", 0, {N{"nat_lit"}}};
    const N one{"fin", 0, {N{"nat_lit", 1}}};
    const N nat{"natural"}, top{"top"};
    const auto direct = [&](const N& type) {
        return well_formed({"law", 0, {N{"context", 0, {type}}, N{"given"}, top, N{"direct"}}});
    };
    CPPL_CHECK(direct(empty) && direct(one));
    CPPL_CHECK(!direct(N{"fin", 1, {N{"nat_lit"}}}));
    CPPL_CHECK(!direct(N{"fin", 0, {N{"int_lit"}}}));
    CPPL_CHECK(!direct(N{"fin", 0, {N{"ref", 0}}}));
    CPPL_CHECK(!direct(N{"fin"}));
    for (const auto& valid : {empty, one}) {
        CPPL_CHECK(direct(N{"fn", 0, {valid, N{"prop"}}}));
        CPPL_CHECK(direct(N{"fn", 0, {nat, valid}}));
        CPPL_CHECK(direct(N{"pi", 0, {valid, nat}}));
        CPPL_CHECK(direct(N{"sigma", 0, {nat, valid}}));
    }
    for (const auto& restricted : {N{"subtype", 0, {nat, top}}, N{"sigma", 0, {nat, nat}}}) {
        CPPL_CHECK(!direct(N{"fn", 0, {restricted, N{"prop"}}}));
        CPPL_CHECK(!direct(N{"fn", 0, {nat, restricted}}));
        CPPL_CHECK(!direct(N{"pi", 0, {restricted, nat}}));
        CPPL_CHECK(!direct(N{"sigma", 0, {nat, restricted}}));
        for (const auto* tag : {"all", "some"}) {
            const N goal{tag, 0, {restricted, top}};
            CPPL_CHECK(!well_formed({"law", 0, {N{"context"}, N{"given"}, goal, N{"direct"}}}));
            CPPL_CHECK(!well_formed({"numeric", 0, {N{"context"}, N{"given"}, goal, N{"direct"}}}));
        }
    }
}

CPPL_TEST(typed_finite_replay_checks_the_guard_after_resealing_a_changed_statement) {
    namespace k = cppl::kernel;
    namespace a = cppl::artifact;
    using P = k::Proposition;
    using T = k::Term;
    using E = k::ProofTerm;
    const auto z = k::kMathInteger;
    const auto v = T::variable({0});
    const auto lower = k::predicate(T::primitive(k::PrimOp::LessEqual, z, {T::literal(z, 0), v}), true);
    const auto upper = k::predicate(T::primitive(k::PrimOp::Less, z, {v, T::literal(z, 2)}), true);
    const auto property = P::equality(k::Type{z}, v, v);
    const auto body = P::conjunction(P::conjunction(lower, upper), property);
    const auto check = [&](std::size_t n, int witness, const P& supplied) {
        const N domain{"fin", 0, {N{"nat_lit", n}}};
        const N index{"value", 0, {N{"ref", 0}}};
        const N goal{"some", 0, {domain, N{"eq", 0, {index, index}}}};
        const auto text = a::encode_schema({"numeric", 0, {N{"context"}, N{"given"}, goal, N{"direct"}}});
        const auto claim = a::reduce_schema(text, {});
        CPPL_CHECK(claim);
        const auto pair = E::conjunction_introduction(E::reflexivity(), E::reflexivity());
        const auto proof = E::existential_introduction(k::Type{z}, T::literal(z, witness), supplied,
                                                       E::conjunction_introduction(pair, E::reflexivity()));
        a::EvidenceDocument doc;
        doc.kernel = k::kKernelVersion;
        doc.core = k::kFormalCoreVersion;
        doc.obligations.push_back({a::schema_id(text, claim->identity),
                                   "law proposition",
                                   "bounded",
                                   {},
                                   {},
                                   P::exists(k::Type{z}, supplied),
                                   {},
                                   proof,
                                   text});
        return a::recheck(doc).passed();
    };
    CPPL_CHECK(check(2, 0, body));
    CPPL_CHECK(check(2, 1, body));
    CPPL_CHECK(!check(2, -1, body));
    CPPL_CHECK(!check(2, 2, body));
    CPPL_CHECK(!check(1, 1, body));
    CPPL_CHECK(!check(0, 0, body));
    CPPL_CHECK(!check(2, 2, P::conjunction(P::conjunction(lower, lower), property)));
}

CPPL_TEST(typed_natural_witness_preserves_the_explicit_bound_and_shifts_outer_variables) {
    namespace k = cppl::kernel;
    using P = k::Proposition;
    using T = k::Term;
    const N upper{"ref", 0}, index{"ref", 1};
    const auto project = [&](const N& test) {
        const N goal{"some", 0, {N{"natural"}, test}};
        const N context{"context", 0, {N{"natural"}}};
        return cppl::artifact::reduce_schema(
            cppl::artifact::encode_schema({"numeric", 0, {context, N{"given"}, goal, N{"direct"}}}), {});
    };
    const auto claim = project(N{"and", 0, {N{"lt", 0, {index, upper}}, N{"eq", 0, {index, upper}}}});
    const auto z = k::kMathInteger;
    const auto v = T::variable({0}), n = T::variable({1});
    const auto nonnegative = k::predicate(T::primitive(k::PrimOp::LessEqual, z, {T::literal(z, 0), v}), true);
    const auto below = k::predicate(T::primitive(k::PrimOp::Less, z, {v, n}), true);
    const auto property = P::equality(k::Type{z}, v, n);
    const auto body = P::conjunction(nonnegative, P::conjunction(below, property));
    const auto goal = P::for_all(k::Type{z}, P::implication(nonnegative, P::exists(k::Type{z}, body)));
    CPPL_CHECK(claim && claim->goal == goal);
    CPPL_CHECK(!project(N{"eq", 0, {index, N{"ref", 2}}}));
    CPPL_CHECK(!project(N{"lt", 0, {N{"value", 0, {upper}}, upper}}));
    CPPL_CHECK(!project(N{"some", 0, {N{"natural"}, N{"eq", 0, {index, N{"ref", 2}}}}}));
}

CPPL_TEST(typed_disjunction_elimination_checks_the_fact_and_each_implication) {
    using E = cppl::kernel::ProofTerm;
    using P = cppl::kernel::Proposition;
    using T = cppl::kernel::Term;
    const auto token = cppl::kernel::Type::value("cppl:typed-law-atom");
    const auto atom = P::equality(token, T::variable({1}), T::variable({0}));
    const auto both = P::disjunction(atom, atom);
    const auto ref = E::hypothesis({0});
    const auto identity = E::implication_introduction(atom, ref);
    const std::string source =
        "schema1 (law 0 (context 0 (prop 0)) (given 0 (or 0 (ref 0) (ref 0))) (ref 0) (direct 0))";
    const auto claim = cppl::artifact::reduce_schema(source, {});
    CPPL_CHECK(claim);
    const auto check = [&](const E& fact, const E& left, const E& right) {
        const auto cases = E::disjunction_elimination(both, fact, left, right);
        const auto proof =
            E::forall_introduction(token, E::forall_introduction(token, E::implication_introduction(both, cases)));
        cppl::artifact::EvidenceDocument document;
        document.kernel = cppl::kernel::kKernelVersion;
        document.core = cppl::kernel::kFormalCoreVersion;
        document.obligations.push_back(
            {"typed:" + claim->identity, "law proposition", "cases", {}, {}, claim->goal, {}, proof, source});
        return cppl::artifact::recheck(document).passed();
    };
    CPPL_CHECK(check(ref, identity, identity));
    CPPL_CHECK(!check(E::hypothesis({1}), identity, identity));
    CPPL_CHECK(!check(ref, ref, identity));
    CPPL_CHECK(!check(ref, identity, ref));
    const auto uniform = [&](const E& fact, const E& left, const E& right) {
        return cppl::artifact::uniform_schema_proof(atom, E::disjunction_elimination(both, fact, left, right));
    };
    CPPL_CHECK(uniform(ref, identity, identity));
    CPPL_CHECK(!uniform(E::reflexivity(), identity, identity));
    CPPL_CHECK(!uniform(ref, E::reflexivity(), identity));
    CPPL_CHECK(!uniform(ref, identity, E::reflexivity()));
}

CPPL_TEST(typed_decision_replays_the_whole_equivalence_in_the_same_scope) {
    using P = cppl::kernel::Proposition;
    using T = cppl::kernel::Term;
    const auto token = cppl::kernel::Type::value("cppl:typed-law-atom");
    const auto g = P::equality(token, T::variable({1}), T::variable({0}));
    const auto p = P::equality(token, T::variable({2}), T::variable({0}));
    const auto iff = P::conjunction(P::implication(g, p), P::implication(p, g));
    const N ctx{"context", 0, {N{"prop"}, N{"prop"}, N{"boolean"}}};
    const N prop{"ref", 0}, other{"ref", 1}, guard{"holds", 0, {N{"ref", 2}}};
    const N decision{"iff", 0, {guard, prop}}, negated{"imp", 0, {prop, N{"bottom"}}};
    const auto check = [&](const N& fact, const N& left, const N& right, std::size_t ordinal = 1) {
        const N law{"law", ordinal, {ctx, N{"given", 0, {fact}}, N{"or", 0, {left, right}}, N{"direct"}}};
        const auto claim = cppl::artifact::reduce_schema(cppl::artifact::encode_schema(law), {});
        CPPL_CHECK(claim);
        const auto premise = fact.tag == "imp" ? P::implication(g, p) : iff;
        const auto reuse = P::implication(premise, premise);
        return claim->goal == P::for_all(token, P::for_all(token, P::for_all(token, reuse)));
    };
    CPPL_CHECK(check(decision, prop, negated));
    CPPL_CHECK(check(decision, negated, prop));
    CPPL_CHECK(!check(decision, prop, negated, 0));
    const N alternative{"or", 0, {prop, negated}};
    CPPL_CHECK(!well_formed(N{"law", 2, {ctx, N{"given", 0, {decision}}, alternative, N{"direct"}}}));
    CPPL_CHECK(!check(N{"iff", 0, {other, prop}}, prop, negated));
    CPPL_CHECK(!check(N{"imp", 0, {guard, prop}}, prop, negated));
    CPPL_CHECK(!check(decision, prop, N{"imp", 0, {prop, other}}));
    CPPL_CHECK(!check(decision, other, negated));
}

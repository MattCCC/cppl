// SPEC: SCHEMA-009, SCHEMA-010, SCHEMA-022, SCHEMA-023, SCHEMA-026, SCHEMA-031, SCHEMA-067.
#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <cstdint>
#include <expected>
#include <string>
#include <utility>
#include <vector>

namespace {
namespace a = cppl::artifact;
namespace k = cppl::kernel;
using N = a::SchemaNode;
using E = k::ProofTerm;
using P = k::Proposition;
using T = k::Term;

const N nat{"natural"}, zero{"nat_lit"}, n{"ref", 0}, m{"ref", 1}, position{"ref", 3};
const N domain{"fin", 0, {n}};
const N context{"context", 0, {nat, nat, N{"fn", 0, {domain, N{"prop"}}}}};
const N property{"call", 2, {position}};
const N all{"all", 0, {domain, property}};
const N empty{"eq", 0, {n, zero}};
const N finite{"finite", 0, {N{"direct"}}};

N statement(const N& given, const N& goal, const N& edge = finite) {
    return {"law", 0, {context, N{"given", 0, {given}}, goal, edge}};
}

std::expected<a::SchemaClaim, std::string> reduce(const N& law) {
    return a::reduce_schema(a::encode_schema(law), {});
}
} // namespace

// FORALL-001, SCHEMA-009, SCHEMA-026, SCHEMA-067. Even a vacuous
// property requires a well-typed argument at every dependent binder.
CPPL_TEST(typed_selected_instances_open_only_the_requested_universal) {
    const N scope{"context", 0, {nat, nat, domain, N{"fin", 0, {m}}}};
    const N direct{"direct"}, point{"ref", 2}, other{"ref", 3};
    const N fiber{"fin", 0, {N{"ref", 4}}};
    const N premise{"all", 0, {nat, N{"all", 0, {fiber, N{"top"}}}}};
    const N record{"instance", 0, {n, point}};
    const auto selected = [&](const N& edge, const N& p) {
        return reduce({"law", 0, {scope, N{"given", 0, {p}}, N{"top"}, edge}});
    };
    const auto check = [&](const N& instance) {
        return selected(N{"focus", 0, {direct, instance}}, premise);
    };
    CPPL_CHECK(check(record));
    CPPL_CHECK(check(N{"instance", 0, {m, other}}));
    CPPL_CHECK(!check(N{"instance", 0, {n, other}}));
    CPPL_CHECK(!check(N{"instance", 0, {m, point}}));
    CPPL_CHECK(!check(N{"instance", 0, {n, N{"ref", 4}}}));
    CPPL_CHECK(!check(N{"instance", 0, {n}}));
    CPPL_CHECK(!check(N{"instance", 0, {n, point, n}}));
    CPPL_CHECK(!check(N{"unknown", 0, {n, point}}));
    CPPL_CHECK(!check(N{"instance", 1, {n, point}}));
    CPPL_CHECK(!selected(N{"focus", 1, {direct, record}}, premise));
    CPPL_CHECK(!selected(N{"focus"}, premise));
    CPPL_CHECK(!selected(N{"focus", 0, {N{"cases"}, record}}, premise));
    const N plan{"focus", 0, {direct, record}};
    CPPL_CHECK(selected(plan, N{"and", 0, {N{"top"}, premise}}));
    for (const auto* tag : {"imp", "or", "iff"})
        CPPL_CHECK(!selected(plan, N{tag, 0, {N{"bottom"}, premise}}));
    CPPL_CHECK(!selected(N{"focus", 0, {direct}}, N{"top"}));
    CPPL_CHECK(!reduce({"law", 1, {scope, N{"given", 0, {premise}}, N{"top"}, plan}}));
    const N test{"all", 0, {nat, N{"top"}}};
    const N conditional{"choice", 0, {N{"top"}, n, m}};
    CPPL_CHECK(!selected(N{"focus", 0, {direct, N{"instance", 0, {conditional}}}}, test));
    const N local{"ref", 5};
    const N guarded{"all", 0, {nat, N{"all", 0, {fiber, N{"lt", 0, {N{"value", 0, {local}}, N{"ref", 4}}}}}}};
    CPPL_CHECK(selected(plan, guarded));
    N large{"top"};
    for (int i = 0; i < 6; ++i)
        large = N{"and", 0, {large, large}};
    const N repeats{"all", 0, {nat, large}};
    N many{"focus", 0, {direct}};
    for (int i = 0; i < 32; ++i)
        many.parts.push_back({"instance", 0, {n}});
    CPPL_CHECK(selected(many, repeats));
    many.parts.push_back({"instance", 0, {n}});
    const auto excessive = selected(many, repeats);
    CPPL_CHECK(excessive == std::unexpected("selected instance limit"));
}

// SCHEMA-009, SCHEMA-026, SCHEMA-067. The first branch binds a natural
// witness. Its slot cannot supply the sibling, even if the body is true.
CPPL_TEST(typed_selected_branches_preserve_contexts_and_order) {
    const N direct{"direct"}, top{"top"};
    const N universal{"all", 0, {nat, top}};
    const N given{"given", 0, {universal}};
    const N first{"leaf", 0, {N{"instance", 0, {m}}}};
    const N second{"leaf", 1, {N{"instance", 0, {n}}}};
    const N goal{"and", 0, {universal, top}};
    const auto attempt = [&](std::vector<N> records) {
        records.insert(records.begin(), direct);
        return reduce({"law", 0, {N{"context", 0, {nat}}, given, goal, N{"focus", 0, std::move(records)}}});
    };
    const auto accepted = attempt({first, second});
    CPPL_CHECK(accepted);
    CPPL_CHECK(!attempt({first}));
    CPPL_CHECK(!attempt({first, second, N{"leaf", 2}}));
    CPPL_CHECK(!attempt({second, first}));
    CPPL_CHECK(!attempt({first, first}));
    CPPL_CHECK(!attempt({first, N{"invalid", 1}}));
    CPPL_CHECK(!attempt({first, N{"leaf", 1, first.parts}}));
    CPPL_CHECK(!attempt({first, N{"leaf", 1, {second}}}));
    CPPL_CHECK(!attempt({first, N{"leaf", 1, {N{"via", 0, {n}}}}}));
}

// SCHEMA-029, SCHEMA-067. Compare the reconstructed obligation with
// the explicit conjunction, including both endpoints and the middle link.
CPPL_TEST(typed_selected_equalities_keep_every_intermediate_goal) {
    const N x{"ref"}, y{"ref", 1}, z{"ref", 2}, w{"ref", 3};
    const N scope{"context", 0, {nat, nat, nat, nat}};
    const auto eq = [](const N& a, const N& b) {
        return N{"eq", 0, {a, b}};
    };
    const auto both = [](const N& a, const N& b) {
        return N{"and", 0, {a, b}};
    };
    const N bound{"ref", 4};
    const N premise{"all", 0, {nat, eq(x, bound)}};
    const N given{"given", 0, {premise, eq(y, z)}};
    const N direct{"direct"}, step{"instance", 0, {y}}, via{"via", 0, {y, z}};
    const N plan{"focus", 0, {direct, step, via}};
    const auto path = [&](const N& hint, const N& goal) {
        return reduce({"law", 0, {scope, given, goal, N{"focus", 0, {direct, step, hint}}}});
    };
    const auto claim = path(via, eq(x, w));
    const auto links = both(both(eq(x, y), eq(y, z)), eq(z, w));
    const N explicit_facts{"given", 0, {premise, eq(y, z), eq(x, y)}};
    const auto expected = reduce({"law", 0, {scope, explicit_facts, links, N{"focus", 0, {direct}}}});
    CPPL_CHECK(claim && expected && claim->goal == expected->goal);
    const auto closed = path(via, eq(x, z));
    CPPL_CHECK(closed && closed->goal != claim->goal);
    CPPL_CHECK(!path(N{"via", 1, {y}}, eq(x, w)));
    CPPL_CHECK(!path(N{"via"}, eq(x, w)));
    CPPL_CHECK(!path(N{"via", 0, {bound}}, eq(x, w)));
    CPPL_CHECK(!path(N{"via", 0, {N{"int_lit"}}}, eq(x, w)));
    CPPL_CHECK(!path(via, N{"lt", 0, {x, w}}));
    CPPL_CHECK(!path(N{"via", 0, std::vector<N>(33, y)}, eq(x, w)));
    CPPL_CHECK(!reduce({"law", 0, {scope, given, eq(x, w), N{"focus", 0, {direct, via, step}}}}));
    CPPL_CHECK(!reduce({"numeric", 0, {scope, given, eq(x, w), plan}}));
}

// SCHEMA-009, SCHEMA-067. Infer from the element, never from a bound or a goal.
CPPL_TEST(typed_collection_components_infer_only_closed_consistent_types) {
    const N left{"rigid", 0}, right{"rigid", 1};
    const auto specialize = [](const N& formal, const N& actual) {
        const auto prior =
            reduce({"law", 0, {N{"context", 0, {N{"sort"}, formal}}, N{"given"}, N{"top"}, N{"direct"}}});
        CPPL_CHECK(prior);
        const N use{"forall_elim", 0, {N{"d" + prior->identity}, N{"ref", 2}}};
        const N scope{"context", 0, {N{"sort"}, N{"sort"}, actual}};
        return a::reduce_schema(a::encode_schema({"law", 0, {scope, N{"given"}, N{"top"}, use}}), {*prior});
    };
    const auto sequence = [](const N& t) {
        return N{"seq", 0, {t}};
    };
    const auto sized = [](const N& t, std::size_t i) {
        return N{"sized", 0, {t, N{"local", i}}};
    };
    const auto lookup = [](const N& t) {
        return N{"map", 0, {t, nat}};
    };
    for (const auto* tag : {"pi", "sigma"}) {
        const auto result = [tag](const N& t) {
            return N{tag, 0, {nat, t}};
        };
        CPPL_CHECK(specialize(result(sequence(sequence(left))), result(sequence(sequence(right)))));
        CPPL_CHECK(specialize(result(sized(left, 0)), result(sized(right, 0))));
        CPPL_CHECK(specialize(result(lookup(left)), result(lookup(right))));
        CPPL_CHECK(!specialize(result(sized(left, 0)), result(sized(right, 1))));
        CPPL_CHECK(!specialize(result(sequence(left)), result(N{"seq"})));
    }
    const N formal{"pi", 0, {nat, nat, sized(left, 0), sequence(left)}};
    CPPL_CHECK(specialize(formal, N{"pi", 0, {nat, nat, sized(right, 0), sequence(right)}}));
    CPPL_CHECK(!specialize(formal, N{"pi", 0, {nat, nat, sized(right, 1), sequence(right)}}));
    CPPL_CHECK(!specialize(formal, N{"pi", 0, {nat, nat, sized(right, 0), sequence(left)}}));
}

// SCHEMA-009,021. A family head is fixed before inferring its type arguments.
CPPL_TEST(typed_family_inference_preserves_local_indices_and_every_head) {
    const N sort{"sort"}, family{"family", 0, {sort}}, a0{"rigid"}, b1{"rigid", 1};
    const auto pi = [](std::size_t outer, std::size_t inner, const N& t) {
        return N{"pi", 0, {nat, nat, N{"fiber", outer, {N{"fiber", inner, {t}}}}}};
    };
    const auto sized = [](const N& t, std::size_t i) {
        return N{"sized", 0, {t, N{"local", i}}};
    };
    const auto specialize = [&](const N& formal, const N& actual) {
        const N before{"context", 0, {sort, family, family, pi(1, 2, formal)}};
        const auto prior = reduce({"law", 0, {before, N{"given"}, N{"top"}, N{"direct"}}});
        CPPL_CHECK(prior);
        const N use{"forall_elim", 0, {N{"d" + prior->identity}, N{"ref", 3}, N{"ref", 2}, N{"ref", 4}}};
        const N after{"context", 0, {sort, sort, family, family, actual}};
        return a::reduce_schema(a::encode_schema({"law", 0, {after, N{"given"}, N{"top"}, use}}), {*prior});
    };
    const auto formal = sized(a0, 0);
    CPPL_CHECK(specialize(formal, pi(3, 2, sized(b1, 0))));
    CPPL_CHECK(!specialize(formal, pi(3, 2, sized(b1, 1))));
    CPPL_CHECK(!specialize(formal, pi(2, 3, sized(b1, 0))));
    CPPL_CHECK(!specialize(formal, pi(3, 3, sized(b1, 0))));
    CPPL_CHECK(!specialize(a0, pi(3, 2, sized(b1, 0))));
    CPPL_CHECK(!specialize(formal, pi(3, 2, N{"seq", 0, {b1}})));
}

// SCHEMA-022. Even a well-typed internal form has no wire authority.
CPPL_TEST(typed_returned_application_requires_a_checked_producer) {
    const N unary{"fn", 0, {nat, nat}};
    const N signature{"context", 0, {N{"fn", 0, {nat, unary}}, nat}};
    const N head{"call", 0, {m}};
    const N internal{"result_call", 0, {head, m}};
    const N forged{"law", 0, {signature, N{"given"}, N{"eq", 0, {internal, internal}}, N{"direct"}}};
    const auto rejected = reduce(forged);
    CPPL_CHECK(!rejected);
    if (!rejected)
        CPPL_CHECK(rejected.error().find("internal application") != std::string::npos);
    const N helper{"definition", 0, {N{"name_run"}, N{"context", 0, {unary, nat}}, nat, N{"call", 0, {m}}}};
    const auto check = [&](const N& actual) {
        const N use{"use", 0, {actual, m}};
        return reduce(
            N{"law", 0, {signature, N{"given"}, N{"eq", 0, {use, use}}, N{"direct"}, N{"definitions", 0, {helper}}}});
    };
    CPPL_CHECK(check(head));
    CPPL_CHECK(!check(n));
    CPPL_CHECK(!check(N{"call", 0, {m, m}}));
    CPPL_CHECK(!check(N{"call", 0, {n}}));
}

CPPL_TEST(typed_combination_checks_local_witnesses_in_leaf_order) {
    const N top{"top"}, direct{"direct"}, integer{"integer"};
    const N inputs{"context", 0, {N{"fn", 0, {nat, integer}}, N{"fn", 0, {integer, nat}}}};
    const N lhs{"all", 0, {nat, N{"some", 0, {integer, top}}}};
    const N rhs{"all", 0, {integer, N{"some", 0, {nat, top}}}};
    const N goal{"and", 0, {lhs, rhs}};
    const N x{"ref", 2}, first{"call", 0, {x}}, last{"call", 1, {x}};
    const N left{"witness", 0, {first}}, right{"witness", 1, {last}};
    const auto attempt = [&](const N& body, const N& plan, const char* tag = "law", std::size_t slot = 0) {
        return reduce(N{tag, slot, {inputs, N{"given"}, body, plan}});
    };
    const N plan{"combined", 0, {direct, left, right}};
    CPPL_CHECK(attempt(goal, plan));
    CPPL_CHECK(attempt(goal, N{"combined", 0, {direct, right}}));
    CPPL_CHECK(!attempt(goal, plan, "numeric"));
    CPPL_CHECK(!attempt(goal, plan, "law", 1));
    CPPL_CHECK(!attempt(goal, N{"combined", 2, {direct, left}}));
    const N bounded{"and", 0, {N{"all", 0, {N{"fin", 0, {zero}}, top}}, top}};
    CPPL_CHECK(attempt(bounded, N{"combined", 1, {direct}}));
    CPPL_CHECK(!attempt(bounded, N{"combined", 2, {direct}}));
    CPPL_CHECK(!attempt(goal, N{"combined", 1, {direct, left}}));
    CPPL_CHECK(!attempt(goal, N{"combined"}));
    CPPL_CHECK(!attempt(goal, N{"combined", 0, {direct}}));
    CPPL_CHECK(!attempt(lhs, N{"combined", 0, {direct, left}}));
    CPPL_CHECK(!attempt(goal, N{"combined", 0, {direct, right, left}}));
    CPPL_CHECK(!attempt(goal, N{"combined", 0, {direct, left, left}}));
    CPPL_CHECK(!attempt(goal, N{"combined", 0, {direct, N{"witness", 2, {last}}}}));
    CPPL_CHECK(!attempt(goal, N{"combined", 0, {direct, N{"unknown", 0, {first}}}}));
    CPPL_CHECK(!attempt(goal, N{"combined", 0, {direct, N{"witness", 0, {first, first}}}}));
    CPPL_CHECK(!attempt(goal, N{"combined", 0, {direct, N{"witness", 0, {last}}}}));
    CPPL_CHECK(!attempt(goal, N{"combined", 0, {direct, N{"witness", 0, {N{"call", 0, {position}}}}}}));
    CPPL_CHECK(!attempt(N{"and", 0, {lhs, top}}, plan));
    CPPL_CHECK(!attempt(N{"and", 0, {top, rhs}}, plan));
}

CPPL_TEST(typed_branch_replay_requires_both_directions_and_isolates_their_atoms) {
    const N top{"top"}, bottom{"bottom"};
    const N fork{"branches", 0, {N{"direct"}}};
    const auto branch = [&](const N& goal) {
        return reduce(N{"law", 0, {N{"context"}, N{"given"}, goal, fork}});
    };
    const auto f = P::falsity();
    const auto t = P::implication(f, f);
    const auto forward = P::implication(f, t);
    const auto backward = P::implication(t, f);
    const auto both = branch(N{"and", 0, {top, bottom}});
    CPPL_CHECK(both && both->goal == P::conjunction(t, f));
    const auto iff = branch(N{"iff", 0, {bottom, top}});
    CPPL_CHECK(iff && iff->goal == P::conjunction(forward, backward));
    const auto cases = branch(N{"imp", 0, {N{"or", 0, {bottom, top}}, bottom}});
    CPPL_CHECK(cases && cases->goal == P::conjunction(t, backward));
    CPPL_CHECK(!branch(N{"or", 0, {top, bottom}}));
    CPPL_CHECK(!branch(N{"some", 0, {nat, N{"and", 0, {top, bottom}}}}));
    CPPL_CHECK(!branch(N{"imp", 0, {N{"and", 0, {top, bottom}}, top}}));
    const N atom{"eq", 0, {zero, N{"nat_lit", 1}}};
    const auto wider = branch(N{"and", 0, {top, atom}});
    const auto token = k::Type::value("cppl:typed-law-atom");
    const auto p = P::equality(token, T::variable({1}), T::variable({0}));
    CPPL_CHECK(wider && wider->goal == P::for_all(token, P::for_all(token, P::conjunction(t, p))));
    N eight = top;
    for (std::size_t i = 1; i < 8; ++i)
        eight = N{"and", 0, {eight, top}};
    CPPL_CHECK(branch(eight));
    const auto nine = branch(N{"and", 0, {eight, top}});
    CPPL_CHECK(nine == std::unexpected("quantified branch limit"));
}

CPPL_TEST(typed_branch_replay_preserves_empty_domains_and_checks_each_sibling_proof) {
    const N top{"top"}, bottom{"bottom"};
    const N emptyAll{"all", 0, {N{"fin", 0, {zero}}, bottom}};
    const N fork{"branches", 0, {N{"direct"}}};
    const auto id = E::implication_introduction(P::falsity(), E::hypothesis({0}));
    const auto replay = [&](const N& right, const E& proof) {
        const N goal{"and", 0, {emptyAll, right}};
        const auto text = a::encode_schema(N{"law", 0, {N{"context"}, N{"given"}, goal, fork}});
        const auto claim = a::reduce_schema(text, {});
        CPPL_CHECK(claim);
        a::EvidenceDocument doc;
        doc.kernel = k::kKernelVersion;
        doc.core = k::kFormalCoreVersion;
        doc.obligations.push_back({a::schema_id(text, claim->identity),
                                   "law proposition",
                                   "independent",
                                   {},
                                   {},
                                   claim->goal,
                                   {},
                                   proof,
                                   text});
        return a::recheck(doc).passed();
    };
    CPPL_CHECK(replay(top, E::conjunction_introduction(id, id)));
    CPPL_CHECK(!replay(top, id));
    CPPL_CHECK(!replay(bottom, E::conjunction_introduction(id, id)));
}

CPPL_TEST(typed_supplied_proof_cannot_move_to_another_tuple_of_the_same_type) {
    const N aType{"rigid", 0}, bType{"rigid", 1}, bound{"ref", 6};
    const N scope{
        "context", 0, {N{"sort"}, N{"sort"}, N{"fn", 0, {aType, bType}}, N{"fn", 0, {bType, N{"prop"}}}, aType, aType}};
    const N given{"given", 0, {N{"all", 0, {aType, N{"call", 3, {N{"call", 2, {bound}}}}}}}};
    const N goal{"some", 0, {bType, N{"call", 3, {bound}}}};
    const auto token = k::Type::value("cppl:typed-law-atom");
    const auto atom = [&](std::uint32_t i) {
        return P::equality(token, T::variable({i}), T::variable({0}));
    };
    const auto premise = P::conjunction(P::conjunction(atom(3), atom(4)), atom(2));
    const auto right = E::conjunction_elimination(premise, E::hypothesis({0}), true);
    auto proof = E::implication_introduction(premise, E::disjunction_introduction(right, true));
    for (std::size_t i = 0; i < 5; ++i)
        proof = E::forall_introduction(token, std::move(proof));
    // Rebuild even the identity and the projected goal. Only the proof
    // selecting the second specialization is shared by the two attempts.
    const auto attempt = [&](std::size_t slot) {
        const N edge{"supply", 0, {N{"direct"}, N{"call", 2, {N{"ref", slot}}}}};
        const auto text = a::encode_schema(N{"law", 0, {scope, given, goal, edge}});
        const auto claim = a::reduce_schema(text, {});
        CPPL_CHECK(claim);
        a::EvidenceDocument doc;
        doc.kernel = k::kKernelVersion;
        doc.core = k::kFormalCoreVersion;
        doc.obligations.push_back(
            {a::schema_id(text, claim->identity), "law proposition", "tuple", {}, {}, claim->goal, {}, proof, text});
        return a::recheck(doc).passed();
    };
    CPPL_CHECK(attempt(5));
    CPPL_CHECK(!attempt(4));
}

CPPL_TEST(typed_indexed_result_specializes_the_entire_returned_signature) {
    const N family{"family", 0, {nat}}, local{"local"};
    const N from{"fiber", 0, {local}}, to{"fiber", 1, {local}};
    const N result{"fn", 0, {from, to}}, operation{"pi", 0, {nat, result}};
    const N i{"ref", 3}, j{"ref", 4}, a{"ref", 5};
    const N scope{"context", 0, {family, family, operation, nat, nat, N{"fiber", 0, {j}}}};
    const auto attempt = [&](const N& head, const N& output) {
        const N goal{"some", 0, {N{"fiber", 1, {output}}, N{"top"}}};
        const N term{"reapply", 1, {N{"call", 2, {head}}, a}};
        return reduce(N{"law", 0, {scope, N{"given"}, goal, N{"supply", 0, {N{"direct"}, term}}}});
    };
    CPPL_CHECK(attempt(j, j));
    CPPL_CHECK(!attempt(i, j));
    CPPL_CHECK(!attempt(i, i));
    CPPL_CHECK(!attempt(j, i));
    const auto signature = [&](const N& type) {
        const N ctx{"context", 0, {family, family, type}};
        return reduce(N{"law", 0, {ctx, N{"given"}, N{"top"}, N{"direct"}}});
    };
    CPPL_CHECK(signature(operation));
    CPPL_CHECK(!signature(N{"pi", 0, {nat, N{"fn", 0, {from, N{"fiber", 1, {N{"local", 1}}}}}}}));
    CPPL_CHECK(!signature(N{"pi", 0, {nat, N{"fn", 0, {N{"fiber", 0, {N{"ref", 2}}}, to}}}}));
    CPPL_CHECK(signature(N{"pi", 0, {N{"fn", 0, {nat, nat}}, nat}}));
    CPPL_CHECK(!signature(N{"pi", 0, {N{"prop"}, nat}}));
    CPPL_CHECK(!signature(N{"pi", 0, {N{"fn", 0, {nat, nat}}, N{"fin", 0, {local}}}}));
    CPPL_CHECK(!signature(N{"pi", 0, {nat, N{"fn", 0, {from}}}}));
}

CPPL_TEST(typed_indexed_function_input_rechecks_every_domain_before_reduction) {
    const N family{"family", 0, {nat}}, local{"local"}, i{"ref", 3}, j{"ref", 4};
    const auto operation = [](const N& a, const N& b) {
        return N{"fn", 0, {N{"fiber", 0, {a}}, N{"fiber", 1, {b}}}};
    };
    const N function{"pi", 0, {nat, operation(local, local), N{"fiber", 1, {local}}}};
    const auto attempt = [&](const N& input) {
        const N scope{"context", 0, {family, family, function, nat, nat, input}};
        const N goal{"some", 0, {N{"fiber", 1, {i}}, N{"top"}}};
        const N call{"call", 2, {i, N{"ref", 5}}};
        return reduce(N{"law", 0, {scope, N{"given"}, goal, N{"supply", 0, {N{"direct"}, call}}}});
    };
    CPPL_CHECK(attempt(operation(i, i)));
    CPPL_CHECK(!attempt(operation(j, i)));
    CPPL_CHECK(!attempt(operation(i, j)));
    CPPL_CHECK(!attempt(N{"fn", 0, {nat, N{"fiber", 0, {i}}, N{"fiber", 1, {i}}}}));
    CPPL_CHECK(!attempt(N{"fiber", 1, {i}}));
}

CPPL_TEST(typed_reapplication_requires_a_total_call_and_its_full_returned_signature) {
    const N t{"rigid", 0}, u{"rigid", 1};
    const N operation{"fn", 0, {nat, u, t}};
    const N scope{"context", 0, {N{"sort"}, N{"sort"}, N{"fn", 0, {u, operation}}, u, operation}};
    const N head{"call", 2, {position}}, term{"reapply", 2, {head, zero, position}};
    const auto attempt = [&](const N& actual) {
        const N plan{"supply", 0, {N{"direct"}, actual}};
        return reduce(N{"law", 0, {scope, N{"given"}, N{"some", 0, {t, N{"top"}}}, plan}});
    };
    CPPL_CHECK(attempt(term));
    CPPL_CHECK(!attempt(head));
    CPPL_CHECK(!attempt(N{"reapply", 1, {head, zero}}));
    CPPL_CHECK(!attempt(N{"reapply", 2, {head, position, zero}}));
    CPPL_CHECK(!attempt(N{"reapply", 2, {head, zero, N{"ref", 5}}}));
    CPPL_CHECK(!attempt(N{"reapply", 2, {N{"call", 2, {zero}}, zero, position}}));
    const auto arity = attempt(N{"reapply", 1, {head, zero, position}});
    CPPL_CHECK(arity == std::unexpected("invalid supplied application"));
    const auto absent = attempt(N{"reapply", 0, {head}});
    CPPL_CHECK(absent == std::unexpected("invalid supplied application"));
    CPPL_CHECK(!attempt(N{"reapply"}));
    const auto bare = attempt(N{"reapply", 2, {N{"ref", 4}, zero, position}});
    CPPL_CHECK(bare == std::unexpected("invalid supplied application"));
    const auto partial = attempt(N{"reapply", 2, {head, N{"add", 0, {zero, zero}}, position}});
    CPPL_CHECK(partial == std::unexpected("invalid supplied application"));
    const auto internal = attempt(N{"result_call", 0, {head, zero, position}});
    CPPL_CHECK(!internal);
    if (!internal)
        CPPL_CHECK(internal.error().find("internal application") != std::string::npos);
    CPPL_CHECK(!reduce(N{"law", 0, {scope, N{"given"}, N{"eq", 0, {term, term}}, N{"direct"}}}));
}

CPPL_TEST(typed_dictionary_witness_requires_the_specialized_field_and_its_arguments) {
    const N t{"rigid", 0}, u{"rigid", 1};
    const N constant{"field", 0, {N{"name_seed"}, t}};
    const N step{"field", 0, {N{"name_step"}, N{"fn", 0, {t, t}}}};
    const N take{"field", 0, {N{"name_take"}, N{"fn", 0, {nat, t}}}};
    const N one{"dict", 0, {N{"name_Ops"}, t, constant, step, take}};
    const N two{"dict", 0, {N{"name_Ops"}, u, constant, step, take}};
    const N scope{"context", 0, {N{"sort"}, N{"sort"}, one, two}};
    const N seed{"field_at"}, operation{"field_at", 1}, natural{"field_at", 2};
    const N member{"member", 2, {seed}}, other{"member", 3, {seed}};
    const auto attempt = [&](const N& term) {
        const N plan{"supply", 0, {N{"direct"}, term}};
        return reduce(N{"law", 0, {scope, N{"given"}, N{"some", 0, {t, N{"top"}}}, plan}});
    };
    CPPL_CHECK(attempt(member));
    CPPL_CHECK(!attempt(other));
    CPPL_CHECK(attempt(N{"invoke", 2, {operation, member}}));
    CPPL_CHECK(attempt(N{"invoke", 2, {natural, zero}}));
    CPPL_CHECK(!attempt(N{"invoke", 2, {operation, other}}));
    CPPL_CHECK(!attempt(N{"invoke", 3, {operation, other}}));
    CPPL_CHECK(!attempt(N{"member", 2, {operation}}));
    CPPL_CHECK(!attempt(N{"member", 2, {N{"field_at", 3}}}));
    CPPL_CHECK(!attempt(N{"member", 1, {seed}}));
    const auto extra = attempt(N{"member", 2, {seed, zero}});
    CPPL_CHECK(extra == std::unexpected("invalid supplied application"));
    const auto absent = attempt(N{"invoke", 2, {operation}});
    CPPL_CHECK(absent == std::unexpected("invalid supplied application"));
    const auto fake = attempt(N{"invoke", 2, {N{"ref", 1}, member}});
    CPPL_CHECK(fake == std::unexpected("invalid supplied application"));
    CPPL_CHECK(!attempt(N{"invoke", 2, {natural, N{"add", 0, {zero, zero}}}}));
}

CPPL_TEST(typed_supplied_projections_use_the_exact_receiver_and_fiber) {
    const N family{"family", 0, {nat}}, local{"local"};
    const N input{"fiber", 0, {local}}, output{"fiber", 1, {local}};
    const N pair{"sigma", 0, {nat, input}}, pi{"pi", 0, {nat, input, output}};
    const N inputs{"context", 0, {family, family, pi, pair, pair}};
    const N other{"ref", 4}, first{"fst", 0, {position}}, second{"snd", 0, {position}};
    const N body{"some", 0, {N{"fiber", 1, {first}}, N{"top"}}};
    const auto attempt = [&](const N& a, const N& b) {
        const N edge{"supply", 0, {N{"direct"}, N{"call", 2, {a, b}}}};
        return reduce(N{"law", 0, {inputs, N{"given"}, body, edge}});
    };
    CPPL_CHECK(attempt(first, second));
    CPPL_CHECK(!attempt(first, N{"snd", 0, {other}}));
    CPPL_CHECK(!attempt(N{"fst", 0, {other}}, N{"snd", 0, {other}}));
    CPPL_CHECK(!attempt(second, first));
    const auto ordinal = attempt(N{"fst", 1, {position}}, second);
    CPPL_CHECK(ordinal == std::unexpected("invalid supplied application"));
    const auto arity = attempt(N{"fst", 0, {position, position}}, second);
    CPPL_CHECK(arity == std::unexpected("invalid supplied application"));
    CPPL_CHECK(!attempt(N{"value", 0, {position}}, second));
    CPPL_CHECK(!attempt(N{"size", 0, {position}}, second));
}

CPPL_TEST(typed_supplied_projections_do_not_open_arbitrary_terms) {
    const N t{"rigid", 0}, seq{"seq", 0, {nat}};
    const N inputs{
        "context", 0, {N{"sort"}, N{"fn", 0, {nat, t}}, N{"fn", 0, {nat, seq}}, seq, N{"fin", 0, {N{"nat_lit", 1}}}}};
    const N body{"some", 0, {t, N{"top"}}};
    const auto attempt = [&](const N& part) {
        const N edge{"supply", 0, {N{"direct"}, N{"call", 1, {part}}}};
        return reduce(N{"law", 0, {inputs, N{"given"}, body, edge}});
    };
    CPPL_CHECK(attempt(N{"size", 0, {position}}));
    CPPL_CHECK(attempt(N{"value", 0, {N{"ref", 4}}}));
    CPPL_CHECK(!attempt(N{"size", 0, {N{"call", 2, {zero}}}}));
    CPPL_CHECK(!attempt(N{"at", 0, {position, zero, N{"lt", 0, {zero, N{"size", 0, {position}}}}}}));
}

CPPL_TEST(typed_supplied_application_is_total_closed_and_checked_at_the_result_fiber) {
    const N family{"family", 0, {nat}}, local{"local"};
    const N input{"fiber", 0, {local}}, output{"fiber", 1, {local}};
    const N pi{"pi", 0, {nat, input, output}};
    const N i{"ref", 3}, j{"ref", 4}, x{"ref", 5};
    const N scope{"context", 0, {family, family, pi, nat, nat, N{"fiber", 0, {i}}}};
    const N call{"call", 2, {i, x}};
    const N edge{"supply", 0, {N{"direct"}, call}};
    const N some{"some", 0, {N{"fiber", 1, {i}}, N{"top"}}};
    const N law{"law", 0, {scope, N{"given"}, some, edge}};
    const auto claim = reduce(law);
    CPPL_CHECK(claim);
    const auto token = k::Type::value("cppl:typed-law-atom");
    const auto atom = P::equality(token, T::variable({1}), T::variable({0}));
    auto goal = P::disjunction(atom, P::implication(P::falsity(), P::falsity()));
    goal = P::for_all(token, P::for_all(token, std::move(goal)));
    CPPL_CHECK(claim->goal == goal);
    const auto refused = [&](const N& replacement) {
        auto changed = law;
        changed.parts[3] = replacement;
        return !reduce(changed);
    };
    CPPL_CHECK(refused(N{"supply", 1, {N{"direct"}, call}}));
    CPPL_CHECK(refused(N{"supply", 0, {N{"direct"}}}));
    CPPL_CHECK(refused(N{"supply", 0, {N{"direct"}, call, call}}));
    CPPL_CHECK(refused(N{"supply", 0, {edge, call}}));
    CPPL_CHECK(refused(N{"supply", 0, {N{"direct"}, N{"call", 2, {i}}}}));
    CPPL_CHECK(refused(N{"supply", 0, {N{"direct"}, N{"call", 2, {j, x}}}}));
    CPPL_CHECK(refused(N{"supply", 0, {N{"direct"}, N{"call", 2, {i, N{"ref", 6}}}}}));
    auto changed = law;
    changed.parts[2].parts[0] = N{"fiber", 1, {j}};
    CPPL_CHECK(!reduce(changed));
    changed = law;
    changed.parts[1].parts.push_back(N{"eq", 0, {call, call}});
    CPPL_CHECK(!reduce(changed));
    changed = law;
    changed.slot = 1;
    CPPL_CHECK(!reduce(changed));
    changed.tag = "numeric";
    changed.slot = 0;
    CPPL_CHECK(!reduce(changed));
}

CPPL_TEST(typed_supplied_application_rejects_noncanonical_arguments_and_unused_calls) {
    const N t{"rigid", 0};
    const N scope{"context", 0, {N{"sort"}, N{"fn", 0, {nat, t}}, nat, t}};
    const auto check = [&](const N& term) {
        const N edge{"supply", 0, {N{"direct"}, term}};
        return reduce(N{"law", 0, {scope, N{"given"}, N{"some", 0, {t, N{"top"}}}, edge}});
    };
    CPPL_CHECK(check(N{"call", 1, {zero}}));
    CPPL_CHECK(check(N{"call", 1, {N{"ref", 2}}}));
    CPPL_CHECK(!check(N{"ref", 3}));
    CPPL_CHECK(!check(N{"call", 1, {N{"nat_lit", 1}}}));
    CPPL_CHECK(!check(N{"call", 1, {N{"add", 0, {zero, zero}}}}));
    CPPL_CHECK(!check(N{"call", 1, {N{"ref", 2, {zero}}}}));
}

CPPL_TEST(typed_supplied_application_shares_the_collected_term_limit) {
    const N t{"rigid", 0};
    const N scope{"context", 0, {N{"sort"}, N{"fn", 0, {nat, t}}, N{"fn", 0, {nat, nat}}}};
    const N edge{"supply", 0, {N{"direct"}, N{"call", 1, {zero}}}};
    N law{"law", 0, {scope, N{"given"}, N{"some", 0, {t, N{"top"}}}, edge}};
    const auto term = [](std::size_t i) {
        return N{"call", 2, {N{"nat_lit", i}}};
    };
    for (std::size_t i = 0; i < 32; ++i)
        law.parts[1].parts.push_back(N{"eq", 0, {term(2 * i), term(2 * i + 1)}});
    const auto full = reduce(law);
    CPPL_CHECK(full == std::unexpected("invalid supplied result"));
    law.parts[1].parts.back().parts.back() = term(0);
    CPPL_CHECK(reduce(law));
    law.parts[0].parts[1].parts.back() = N{"prop"};
    const auto predicate = reduce(law);
    CPPL_CHECK(predicate == std::unexpected("invalid supplied result"));
}

CPPL_TEST(typed_conjunctive_witness_opening_rebases_both_siblings_and_the_goal) {
    const N t{"rigid", 0}, predicate{"fn", 0, {t, N{"prop"}}};
    const N scope{"context", 0, {N{"sort"}, predicate, predicate}};
    const N expanded{"context", 0, {N{"sort"}, predicate, predicate, t, t}};
    const N edge{"unpack", 0, {N{"direct"}}};
    const auto call = [](std::size_t op, std::size_t i) {
        return N{"call", op, {N{"ref", i}}};
    };
    const auto every = [&](std::size_t i) {
        return N{"all", 0, {t, call(1, i)}};
    };
    const N first{"some", 0, {t, call(1, 3)}}, second{"some", 0, {t, call(2, 3)}};
    const auto check = [&](const N& given, const N& opened) {
        const auto actual = reduce(N{"law", 0, {scope, N{"given", 0, {given}}, second, edge}});
        const N goal{"some", 0, {t, call(2, 5)}};
        const auto expected = reduce(N{"law", 0, {expanded, N{"given", 0, {opened}}, goal, N{"direct"}}});
        CPPL_CHECK(actual && expected && actual->goal == expected->goal);
    };
    check(N{"and", 0, {first, second}}, N{"and", 0, {call(1, 3), call(2, 4)}});
    check(N{"and", 0, {N{"and", 0, {first, every(3)}}, second}},
          N{"and", 0, {N{"and", 0, {call(1, 3), every(5)}}, call(2, 4)}});
    const auto refused = [&](const N& given) {
        return !reduce(N{"law", 0, {scope, N{"given", 0, {given}}, second, edge}});
    };
    CPPL_CHECK(refused(first));
    CPPL_CHECK(refused(N{"some", 0, {t, N{"some", 0, {t, call(2, 4)}}}}));
    CPPL_CHECK(refused(N{"and", 0, {every(3), every(3)}}));
    for (const auto* tag : {"or", "imp", "iff"})
        CPPL_CHECK(refused(N{"and", 0, {N{"top"}, N{tag, 0, {first, second}}}}));
    const N inside{"all", 0, {t, N{"some", 0, {t, call(2, 4)}}}};
    CPPL_CHECK(refused(N{"and", 0, {inside, N{"top"}}}));
}

CPPL_TEST(typed_pair_projection_checks_the_fiber_before_introducing_a_witness) {
    const N family{"family", 0, {nat}};
    const N pair{"sigma", 0, {nat, N{"fiber", 0, {N{"local"}}}}};
    const N scope{"context", 0, {family, pair, nat}};
    const N edge{"components", 0, {N{"direct"}}};
    const N fiber{"fiber", 0, {N{"fst", 0, {N{"ref", 1}}}}};
    const N some{"some", 0, {fiber, N{"top"}}};
    const N law{"law", 0, {scope, N{"given"}, some, edge}};
    const auto claim = reduce(law);
    CPPL_CHECK(claim);
    const auto token = k::Type::value("cppl:typed-law-atom");
    const auto atom = P::equality(token, T::variable({1}), T::variable({0}));
    auto goal = P::disjunction(atom, P::implication(P::falsity(), P::falsity()));
    auto proof = E::disjunction_introduction(E::implication_introduction(P::falsity(), E::hypothesis({0})), true);
    for (std::size_t i = 0; i < 2; ++i) {
        goal = P::for_all(token, std::move(goal));
        proof = E::forall_introduction(token, std::move(proof));
    }
    CPPL_CHECK(claim->goal == goal);
    const auto text = a::encode_schema(law);
    a::EvidenceDocument doc;
    doc.kernel = k::kKernelVersion;
    doc.core = k::kFormalCoreVersion;
    doc.obligations.push_back(
        {a::schema_id(text, claim->identity), "law proposition", "pair", {}, {}, goal, {}, proof, text});
    CPPL_CHECK(a::recheck(doc).passed());
    doc.obligations.front().proof = E::hypothesis({0});
    CPPL_CHECK(!a::recheck(doc).passed());
    auto changed = law;
    changed.parts[2].parts[0] = N{"fiber", 0, {N{"ref", 2}}};
    CPPL_CHECK(!reduce(changed));
    changed = law;
    changed.parts[3].slot = 1;
    CPPL_CHECK(!reduce(changed));
    changed.parts[3] = N{"components", 0, {finite}};
    CPPL_CHECK(!reduce(changed));
    changed.parts[3] = edge;
    changed.slot = 1;
    CPPL_CHECK(!reduce(changed));
    changed.tag = "numeric";
    changed.slot = 0;
    CPPL_CHECK(!reduce(changed));
}

CPPL_TEST(typed_pair_projection_limits_candidates_and_retains_the_first_component) {
    const N type{"rigid", 0};
    const N pair{"sigma", 0, {type, nat}};
    const N edge{"components", 0, {N{"direct"}}};
    const N some{"some", 0, {type, N{"top"}}};
    N law{"law", 0, {N{"context", 0, {N{"sort"}, pair}}, N{"given"}, some, edge}};
    CPPL_CHECK(reduce(law));
    law.parts[0].parts.resize(33, pair);
    CPPL_CHECK(reduce(law));
    // One closed call plus 32 pairs crosses the limit by exactly one.
    auto odd = law;
    odd.parts[0].parts.push_back(N{"fn", 0, {nat, nat}});
    const N call{"call", 33, {zero}};
    odd.parts[1].parts.push_back(N{"eq", 0, {call, zero}});
    const auto extra = reduce(odd);
    CPPL_CHECK(extra == std::unexpected("quantified term limit"));
    law.parts[0].parts.push_back(pair);
    const auto limited = reduce(law);
    CPPL_CHECK(limited == std::unexpected("quantified term limit"));
}

CPPL_TEST(typed_symbolic_finite_replay_preserves_the_original_telescope) {
    const auto token = k::Type::value("cppl:typed-law-atom");
    const auto z = P::equality(token, T::variable({1}), T::variable({0}));
    const auto p = P::equality(token, T::variable({2}), T::variable({0}));
    auto goal = P::implication(z, P::disjunction(z, p));
    auto proof = E::implication_introduction(z, E::disjunction_introduction(E::hypothesis({0}), false));
    for (std::size_t i = 0; i < 3; ++i) {
        goal = P::for_all(token, std::move(goal));
        proof = E::forall_introduction(token, std::move(proof));
    }
    const auto replay = [&](const N& law) {
        const auto text = a::encode_schema(law);
        const auto claim = a::reduce_schema(text, {});
        CPPL_CHECK(claim);
        a::EvidenceDocument doc;
        doc.kernel = k::kKernelVersion;
        doc.core = k::kFormalCoreVersion;
        doc.obligations.push_back(
            {a::schema_id(text, claim->identity), "law proposition", "symbolic", {}, {}, goal, {}, proof, text});
        return a::recheck(doc).passed();
    };
    CPPL_CHECK(replay(statement(empty, all)));
    const N unit{"finite_unit", 0, {N{"direct"}}};
    const N below{"lt", 0, {n, N{"nat_lit", 1}}};
    CPPL_CHECK(replay(statement(below, all, unit)));
    CPPL_CHECK(!replay(statement(below, all)));
    CPPL_CHECK(!reduce(statement(N{"lt", 0, {n, N{"nat_lit", 2}}}, all, unit)));
    CPPL_CHECK(!reduce(statement(N{"le", 0, {N{"nat_lit", 2}, n}}, all, unit)));
    CPPL_CHECK(!reduce(statement(empty, all, unit)));
    CPPL_CHECK(!reduce(statement(below, N{"top"}, unit)));
    CPPL_CHECK(!reduce(statement(below, all, N{"finite_unit", 0, {finite}})));
    CPPL_CHECK(!replay(statement(N{"le", 0, {N{"nat_lit", 1}, n}}, all, unit)));
    CPPL_CHECK(!replay(statement(N{"eq", 0, {m, zero}}, all)));
    CPPL_CHECK(!replay(statement(empty, N{"some", 0, {domain, property}})));
    CPPL_CHECK(!replay(statement(empty, all, N{"direct"})));
    auto changed = statement(empty, all);
    changed.parts[0].parts[2].parts[0].parts[0] = m;
    changed.parts[2].parts[0].parts[0] = m;
    CPPL_CHECK(!replay(changed));
}

CPPL_TEST(typed_symbolic_finite_requires_an_exact_scoped_projection) {
    CPPL_CHECK(reduce(statement(empty, all)));
    CPPL_CHECK(!reduce(statement(empty, N{"top"})));
    CPPL_CHECK(!reduce(statement(empty, all, N{"finite"})));
    CPPL_CHECK(!reduce(statement(empty, all, N{"finite", 1, {N{"direct"}}})));
    CPPL_CHECK(!reduce(statement(empty, all, N{"finite", 0, {finite}})));
    CPPL_CHECK(!reduce(statement(empty, all, N{"finite", 0, {N{"cases"}}})));
    CPPL_CHECK(!reduce(statement(empty, all, N{"finite", 0, {N{"direct"}, N{"direct"}}})));
    CPPL_CHECK(!reduce(statement(empty, all, N{"finite", 0, {N{"forall_elim"}}})));
    auto wrong = statement(empty, all);
    wrong.slot = 1;
    CPPL_CHECK(!reduce(wrong));
    wrong = statement(empty, all);
    wrong.tag = "numeric";
    CPPL_CHECK(!reduce(wrong));
    CPPL_CHECK(!reduce(statement(empty, N{"all", 0, {domain, N{"call", 2, {N{"ref", 4}}}}})));
    CPPL_CHECK(!reduce(statement(empty, N{"all", 0, {N{"fin", 0, {m}}, property}})));
    auto deep = N{"top"};
    for (std::size_t i = 12; i > 0; --i) {
        const N use{"call", 2, {N{"ref", 2 + i}}};
        deep = N{"some", 0, {domain, N{"and", 0, {use, std::move(deep)}}}};
    }
    const auto limited = reduce(statement(empty, deep));
    CPPL_CHECK(!limited);
    CPPL_CHECK(limited.error() == "finite projection limit");
}

CPPL_TEST(typed_symbolic_finite_matches_both_natural_guards_and_keeps_the_property) {
    const N truth{"top"}, bottom{"bottom"};
    const N positive{"imp", 0, {empty, bottom}};
    const auto same = [&](const N& original, const N& projected) {
        const auto initial = reduce(statement(truth, original));
        const auto target = reduce(statement(truth, projected, N{"direct"}));
        CPPL_CHECK(initial && target);
        return initial->goal == target->goal;
    };
    const N q{"eq", 0, {m, zero}};
    const N exists{"some", 0, {domain, q}};
    const N expected{"and", 0, {positive, q}};
    CPPL_CHECK(same(exists, expected));
    CPPL_CHECK(!same(exists, N{"and", 0, {positive, truth}}));
    CPPL_CHECK(same(N{"iff", 0, {exists, N{"lt", 0, {zero, n}}}}, N{"iff", 0, {expected, positive}}));
    CPPL_CHECK(same(N{"iff", 0, {exists, N{"le", 0, {n, zero}}}}, N{"iff", 0, {expected, empty}}));
    CPPL_CHECK(same(N{"some", 0, {N{"fin", 0, {zero}}, q}}, N{"and", 0, {N{"imp", 0, {truth, bottom}}, q}}));
    const N one{"fin", 0, {N{"nat_lit", 1}}};
    CPPL_CHECK(same(N{"some", 0, {one, q}}, N{"and", 0, {N{"imp", 0, {bottom, bottom}}, q}}));
}

CPPL_TEST(typed_symbolic_finite_preserves_the_inner_binder_and_the_index_in_a_later_domain) {
    const N inner{"all", 0, {nat, N{"lt", 0, {N{"ref", 4}, n}}}};
    const N lowered{"all", 0, {nat, N{"lt", 0, {position, n}}}};
    const auto constant = reduce(statement(empty, N{"all", 0, {domain, inner}}));
    const auto expected = reduce(statement(empty, N{"or", 0, {empty, lowered}}, N{"direct"}));
    CPPL_CHECK(constant && expected && constant->goal == expected->goal);
    const N smaller{"fin", 0, {N{"value", 0, {position}}}};
    const N dependent{"all", 0, {domain, N{"some", 0, {smaller, N{"top"}}}}};
    CPPL_CHECK(reduce(statement(empty, dependent)));
}

// Recognition of the resource specification intrinsics of the memory safety
// profile and the resource contract grammar (SPEC.md 32.8; RFC 0031 MSP-045,
// MSP-047, MSP-056).
//
// The front end decides only syntax: whether a call form in a contract clause is
// a candidate intrinsic, and whether it stands where a resource may. Clang
// resolves the operands and the ordinary lookup that may collide with it; the
// bridge decides the rest. Outside the profile nothing here exists.

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/frontend/projection.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/profile.hpp"
#include "cppl/source/projection.hpp"
#include "cppl/testing/test.hpp"

#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace {

using cppl::source::MemoryProfile;
using cppl::source::ProjectionKind;

struct Projected {
    cppl::frontend::Projection projection;
    bool recognized_errors = false;
};

Projected project(const std::string& source, MemoryProfile profile) {
    cppl::diagnostics::Engine engine;
    const auto stream = cppl::frontend::lex(source, "intrinsics.cpp");
    const auto syntax = cppl::frontend::recognize(stream, engine);
    cppl::frontend::ProjectionOptions options;
    options.profile = profile;
    return {cppl::frontend::project(stream, syntax, options), engine.has_errors()};
}

// The one verified function `f(int* p, int* q, int n)` with `clause` as its
// precondition, or as its postcondition where `postcondition` is set, in which
// case it returns `int*`.
std::string unit_with(std::string_view clause, bool postcondition = false) {
    std::string source = postcondition ? "verified int* f(int* p, int* q, int n)\n    ensures ("
                                       : "verified void f(int* p, int* q, int n)\n    expects (";
    source += clause;
    source += postcondition ? ")\n{\n    return p;\n}\n" : ")\n{\n}\n";
    return source;
}

// The shape the clause was projected to, where it is not plain C++.
const cppl::source::ProjectionShape* clause_shape(const cppl::frontend::Projection& projection) {
    return projection.proposition_probes.empty() ? nullptr : &projection.proposition_probes.front().shape;
}

std::string all_messages(const cppl::frontend::Projection& projection) {
    std::string messages;
    for (const auto& diagnostic : projection.diagnostics) {
        messages += diagnostic.message + "\n";
    }
    return messages;
}

bool refused_by(const std::string& clause, std::string_view rule, bool postcondition = false) {
    const Projected projected = project(unit_with(clause, postcondition), MemoryProfile::MemorySafe);
    return all_messages(projected.projection).find(rule) != std::string::npos;
}

} // namespace

// SPEC: MEM-024, MEM-025
CPPL_TEST(outside_the_profile_intrinsic_names_stay_ordinary_cpp) {
    for (const std::string clause : {"owns(p)", "alive(p)", "aliases(p, q)", "disjoint(p, n, q, n)"}) {
        const Projected projected = project(unit_with(clause), MemoryProfile::Ordinary);
        CPPL_CHECK(!projected.recognized_errors);
        CPPL_CHECK(projected.projection.diagnostics.empty());
        // A plain C++ clause has no proposition probe: Clang reads the call.
        CPPL_CHECK(clause_shape(projected.projection) == nullptr);
        CPPL_CHECK(projected.projection.analysis.find("cppl_lookup") == std::string::npos);
    }
    // A nesting the profile refuses is plain C++ outside it.
    const Projected nested = project(unit_with("!owns(p) || n > 0"), MemoryProfile::Ordinary);
    CPPL_CHECK(nested.projection.diagnostics.empty());
    CPPL_CHECK(clause_shape(nested.projection) == nullptr);
    // The projection is the one the unit always had.
    const auto ordinary = project(unit_with("owns(p)"), MemoryProfile::Ordinary);
    const auto defaulted = [] {
        cppl::diagnostics::Engine engine;
        const std::string source = unit_with("owns(p)");
        const auto stream = cppl::frontend::lex(source, "intrinsics.cpp");
        const auto syntax = cppl::frontend::recognize(stream, engine);
        return cppl::frontend::project(stream, syntax, {});
    }();
    CPPL_CHECK_EQ(ordinary.projection.analysis, defaulted.analysis);
    CPPL_CHECK_EQ(ordinary.projection.runtime, defaulted.runtime);
}

// SPEC: VERIFIED-049, WORD-001
CPPL_TEST(range_validity_is_a_proof_only_grant_for_one_name) {
    for (const auto profile : {MemoryProfile::Ordinary, MemoryProfile::MemorySafe, MemoryProfile::MemorySafeStrict}) {
        const auto grant = project(unit_with("valid_range(p)"), profile);
        CPPL_CHECK(grant.projection.diagnostics.empty());
        const auto* shape = clause_shape(grant.projection);
        CPPL_CHECK(shape != nullptr);
        CPPL_CHECK(shape->kind == ProjectionKind::ValidRange);
        CPPL_CHECK(grant.projection.runtime.find("valid_range") == std::string::npos);
        for (const auto clause : {"valid_range()", "valid_range(p, n)", "valid_range(p + n)"}) {
            const auto invalid = project(unit_with(clause), profile);
            CPPL_CHECK(all_messages(invalid.projection).find("VERIFIED-049") != std::string::npos);
        }
    }
    for (const auto clause : {"::valid_range(p)", "app::valid_range(p)", "object.valid_range(p)",
                              "object->valid_range(p)", "app::readable(p)", "object.writable(p)"}) {
        const auto call = project(unit_with(clause), MemoryProfile::Ordinary);
        CPPL_CHECK(call.projection.diagnostics.empty());
        CPPL_CHECK(clause_shape(call.projection) == nullptr);
        CPPL_CHECK(call.projection.analysis.find(clause) != std::string::npos);
    }
    const auto ordinary = project("bool valid_range(int p) { return p > 0; }\n", MemoryProfile::Ordinary);
    CPPL_CHECK(ordinary.projection.diagnostics.empty());
    CPPL_CHECK(ordinary.projection.runtime.find("bool valid_range(int p)") != std::string::npos);
}

// SPEC: MEM-025, MEM-026
CPPL_TEST(in_the_profile_each_intrinsic_is_recognized_with_its_arity) {
    const std::vector<std::pair<std::string, ProjectionKind>> cases = {
        {"owns(p)", ProjectionKind::Owns},
        {"alive(p)", ProjectionKind::Alive},
        {"aliases(p, q)", ProjectionKind::Aliases},
        {"disjoint(p, n, q, n)", ProjectionKind::Disjoint},
    };
    for (const auto& [clause, kind] : cases) {
        for (const MemoryProfile profile : {MemoryProfile::MemorySafe, MemoryProfile::MemorySafeStrict}) {
            const Projected projected = project(unit_with(clause), profile);
            CPPL_CHECK(projected.projection.diagnostics.empty());
            const auto* shape = clause_shape(projected.projection);
            CPPL_CHECK(shape != nullptr);
            CPPL_CHECK(shape->kind == kind);
            // The ordinary lookup Clang makes of the name stands beside it,
            // in a lambda that is never called.
            CPPL_CHECK(projected.projection.analysis.find("cppl_lookup") != std::string::npos);
        }
    }
    const Projected borrowed = project(unit_with("borrows(result, p)", true), MemoryProfile::MemorySafe);
    CPPL_CHECK(borrowed.projection.diagnostics.empty());
    const auto* shape = clause_shape(borrowed.projection);
    CPPL_CHECK(shape != nullptr);
    CPPL_CHECK(shape->kind == ProjectionKind::Borrows);
    // Nothing of the intrinsic reaches the program run.
    CPPL_CHECK(borrowed.projection.runtime.find("borrows") == std::string::npos);
    CPPL_CHECK(borrowed.projection.runtime.find("cppl_lookup") == std::string::npos);
}

// SPEC: MEM-025
CPPL_TEST(qualified_member_template_and_misnumbered_calls_are_ordinary_cpp) {
    for (const std::string clause :
         {"::owns(p)", "ns::owns(p)", "o.alive(p)", "(o->alive(p))", "o->alive(p)", "owns<int>(p)", "owns(p, q)",
          "alive()", "aliases(p)", "disjoint(p, n, q)", "borrowed(p)", "owner(p)"}) {
        const Projected projected = project(unit_with(clause), MemoryProfile::MemorySafe);
        // Neither read as an intrinsic nor refused as one: Clang reads it.
        CPPL_CHECK(projected.projection.diagnostics.empty());
        CPPL_CHECK(clause_shape(projected.projection) == nullptr);
    }
}

// SPEC: MEM-028, MEM-029
CPPL_TEST(top_level_conjunctions_carry_resources_and_predicates_together) {
    const Projected resources = project(unit_with("owns(p) && readable(p) && alive(q)"), MemoryProfile::MemorySafe);
    CPPL_CHECK(resources.projection.diagnostics.empty());
    const auto* only = clause_shape(resources.projection);
    CPPL_CHECK(only != nullptr);
    CPPL_CHECK(only->kind == ProjectionKind::Capabilities);

    const Projected mixed =
        project(unit_with("(owns(p) && n > 0) && (disjoint(p, n, q, n))"), MemoryProfile::MemorySafe);
    CPPL_CHECK(mixed.projection.diagnostics.empty());
    const auto* shape = clause_shape(mixed.projection);
    CPPL_CHECK(shape != nullptr);
    CPPL_CHECK(shape->kind == ProjectionKind::Conjunction);
}

// SPEC: MEM-028
CPPL_TEST(a_resource_under_any_other_connective_is_refused_by_its_rule) {
    const std::string connective = "states resources, so it stands only as a top-level conjunct of the clause, never "
                                   "under '";
    for (const std::string clause :
         {"owns(p) || n > 0", "n > 0 ==> alive(p)", "(owns(p) && n > 0) || n == 1", "owns(p) <==> alive(p)",
          "forall (int i) { alive(p) }", "exists (int i) { owns(p) }"}) {
        CPPL_CHECK(refused_by(clause, connective));
    }
    const std::string inside = "(...)' stands inside an expression here, where no resource may: an intrinsic stands "
                               "only as a top-level conjunct of the clause (SPEC.md MEM-028)";
    for (const std::string clause : {"!owns(p)", "!(alive(p))", "n > 0 && !aliases(p, q)",
                                     "disjoint(p, n, q, n) == true", "static_cast<bool>(alive(p))"}) {
        CPPL_CHECK(refused_by(clause, inside));
    }
    // An entry value cannot snapshot an observation either.
    CPPL_CHECK(refused_by("old(alive(p)) && result == p", "MEM-028", true));
    // A capability under '||' in the profile names both rules it could be read by.
    CPPL_CHECK(refused_by("readable(p) || n > 0", "never under '||' (SPEC.md MEM-028, MEM-031)"));
}

// SPEC: MEM-031
CPPL_TEST(the_guarded_nullable_capability_is_one_branch_specific_resource) {
    for (const std::string clause :
         {"p == nullptr || readable(p)", "nullptr == p || writable(p)", "p != nullptr ==> readable(p)",
          "nullptr != p ==> writable(p)", "(p == nullptr || writable(p)) && (q == nullptr || readable(q))"}) {
        const Projected projected = project(unit_with(clause), MemoryProfile::MemorySafe);
        CPPL_CHECK(projected.projection.diagnostics.empty());
        const auto* shape = clause_shape(projected.projection);
        CPPL_CHECK(shape != nullptr);
        CPPL_CHECK((shape->kind == ProjectionKind::NullableCapability || shape->kind == ProjectionKind::Capabilities));
    }
    // Every other guarded form is refused until a rule of its own exists, each
    // saying which.
    const std::string intrinsic = "under a null test is refused: a guarded capability states only 'readable(p)' or "
                                  "'writable(p)' of one object, until a rule of its own is specified (SPEC.md MEM-031)";
    for (const std::string clause : {"p == nullptr || owns(p)", "p != nullptr ==> alive(p)",
                                     "p == nullptr || aliases(p, q)", "p != nullptr ==> disjoint(p, n, q, n)"}) {
        CPPL_CHECK(refused_by(clause, intrinsic));
    }
    CPPL_CHECK(refused_by("p != nullptr ==> borrows(result, p)", intrinsic, true));
    const std::string other = "of one object of the pointer its null test tests; a sized range or another pointer "
                              "is refused until a rule of its own is specified (SPEC.md MEM-031)";
    for (const std::string clause :
         {"p == nullptr || readable(p, n)", "q == nullptr || writable(p)", "p != nullptr ==> readable(q)"}) {
        CPPL_CHECK(refused_by(clause, other));
    }
    // A guard nested in another one, or under '||', is not a guarded capability.
    CPPL_CHECK(refused_by("q == nullptr || (p == nullptr || readable(p))", "MEM-028"));
}

// SPEC: MEM-025
CPPL_TEST(laws_and_refinements_never_read_an_intrinsic) {
    const std::string source = "law holds(int* p)\n    proves (alive(p));\n"
                               "type Owned = int* where (owns(self));\n";
    const Projected projected = project(source, MemoryProfile::MemorySafe);
    CPPL_CHECK(projected.projection.analysis.find("cppl_lookup") == std::string::npos);
    for (const auto& probe : projected.projection.proposition_probes) {
        CPPL_CHECK(probe.shape.kind == ProjectionKind::Expression);
    }
}

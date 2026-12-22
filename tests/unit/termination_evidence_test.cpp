// What the ordinary verification proved of a verified definition's loops, as
// the memory safety profile's admission is given it (SPEC.md MEM-060).
//
// Each case builds the verified program directly, so every condition is shown
// to refuse on its own: a precondition, a claim that is missing, partial,
// vacuous or resting on an assumption, a contract it was proven through that
// rests on one, a descent proven only relative to a premise, a descent no loop
// owes, a loop that states no measure, and a verified body Clang does not
// resolve as one definition. Overloads are kept apart by identity, a function
// declared before its definition is named where the definition stands, and a
// loop that stands once per route reaching it is named once. A loop is named by
// where its statement stands, so the last case pins that erasure keeps that
// position in the runtime program and in the analysis alike.
//
// SPEC: MEM-060, TERMINATION-004, LOOP-006, CORRECT-003, ERASE-018
// TRUST.md TCB-RES-009

#include "cppl/clang/ast.hpp"
#include "cppl/clang/resource_program.hpp"
#include "cppl/clang/runtime_domain.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/erasure/erase.hpp"
#include "cppl/frontend/projection.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/contracts.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/status.hpp"
#include "cppl/obligations/trust.hpp"
#include "cppl/source/location.hpp"
#include "cppl/testing/test.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/types.hpp"
#include "termination_evidence.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <ranges>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace {

namespace k = cppl::kernel;
namespace o = cppl::obligations;
namespace v = cppl::vir;
using cppl::source::SourceLocation;
using cppl::source::SourceRange;

const k::IntType kUnsigned32{32, k::Signedness::Unsigned};

k::Proposition fact(std::int64_t value) {
    const k::Type type = k::Type::integer(32, k::Signedness::Unsigned);
    return k::Proposition::equality(type, k::Term::literal(kUnsigned32, value), k::Term::literal(kUnsigned32, value));
}

SourceLocation at(std::uint32_t line, std::uint32_t column) {
    return SourceLocation{"f.cpp", line, column};
}

SourceRange range(std::uint32_t line, std::uint32_t column) {
    return SourceRange{at(line, column), {}};
}

v::Expr expression(SourceLocation where) {
    v::Expr made;
    made.provenance.range.begin = std::move(where);
    return made;
}

// A loop at `where` whose measure, when it states one, is written at `measure`.
v::Expr loop(SourceLocation where, std::optional<SourceRange> measure, v::Expr body) {
    v::Loop node;
    if (measure) {
        node.measures = 1;
        v::Expr written;
        written.provenance.range = *measure;
        node.operands.push_back(std::move(written));
    }
    node.operands.push_back(std::move(body));
    v::Expr made = expression(std::move(where));
    made.node = std::move(node);
    return made;
}

struct Builder {
    o::Program program;
    std::vector<o::ObligationResult> results;
    o::TrustClosure closure;
    v::Module module;
    cppl::clangbridge::TranslationUnit unit;

    o::TrustedPremise trusted(std::uint32_t law) {
        o::Obligation obligation;
        obligation.origin = o::Origin::LawProposition;
        obligation.subject = "assumed";
        obligation.law = v::LawId{law};
        obligation.trusted = true;
        obligation.goal = fact(1000 + law);
        obligation.range = range(90, 1);
        program.obligations.push_back(obligation);
        results.push_back(o::ObligationResult{obligation, o::Verdict::trusted(obligation), {}});
        return o::TrustedPremise{*obligation.law,        obligation.subject, obligation.id,
                                 obligation.range.begin, obligation.goal,    false};
    }

    // An obligation the kernel proves relative to `premises`.
    std::size_t proven(o::Origin origin, SourceRange where, std::vector<o::TrustedPremise> premises = {}) {
        o::Obligation obligation;
        obligation.origin = origin;
        obligation.subject = "f";
        obligation.range = std::move(where);
        obligation.goal = fact(static_cast<std::int64_t>(program.obligations.size()));
        k::ProofTerm evidence = k::ProofTerm::reflexivity();
        for (const o::TrustedPremise& premise : std::views::reverse(premises)) {
            evidence = k::ProofTerm::implication_introduction(premise.proposition, std::move(evidence));
        }
        const auto accepted =
            k::check(program.context, o::relative_to(premises, obligation.goal), evidence, k::CoreLimits{});
        CPPL_CHECK(accepted.has_value());
        auto verdict = o::Verdict::proven(program.context, *accepted, obligation, std::move(premises));
        CPPL_CHECK(verdict.is_proven());
        program.obligations.push_back(obligation);
        results.push_back(o::ObligationResult{obligation, std::move(verdict), "test"});
        return program.obligations.size() - 1;
    }

    // A verified definition `symbol` whose body is `body`, proven by
    // `conditions`, with a proven total contract claim.
    o::ClaimClosure& define(std::uint32_t function, const std::string& symbol, v::Expr body,
                            const std::vector<std::size_t>& conditions) {
        v::Function defined;
        defined.id = v::FunctionId{function};
        defined.qualified_name = "f";
        defined.returned_value = std::move(body);
        module.functions.push_back(std::move(defined));
        o::ContractVerification contract;
        contract.name = "f";
        contract.symbol = symbol;
        contract.function = v::FunctionId{function};
        contract.partial = true;
        contract.total = true;
        for (const std::size_t condition : conditions) {
            contract.conditions.push_back(o::VerificationCondition{condition, {}});
        }
        program.contracts.push_back(std::move(contract));
        cppl::clangbridge::Function resolved;
        resolved.usr = symbol;
        resolved.qualified_name = "f";
        resolved.has_body = true;
        resolved.location = at(function + 1, 10);
        unit.functions.push_back(std::move(resolved));
        o::ClaimClosure claim;
        claim.kind = o::ClaimKind::Contract;
        claim.subject = "f";
        claim.symbol = symbol;
        claim.total = true;
        claim.function = v::FunctionId{function};
        closure.claims.push_back(std::move(claim));
        return closure.claims.back();
    }

    [[nodiscard]] cppl::clangbridge::TerminationEvidences collect() const {
        return cppl::driver::detail::termination_evidence(program, results, closure, module, unit);
    }
};

// One measured loop at line 3, its descent proven outright.
Builder counted() {
    Builder unit;
    const std::size_t descent = unit.proven(o::Origin::LoopDescent, range(4, 20));
    unit.define(0, "c:@F@f#i#", loop(at(3, 5), range(4, 20), expression(at(6, 5))), {descent});
    return unit;
}

std::string refusal(const cppl::clangbridge::TerminationEvidences& evidences, const std::string& symbol) {
    const auto found = evidences.find(symbol);
    CPPL_CHECK(found != evidences.end());
    return found == evidences.end() ? std::string{} : found->second.refusal;
}

bool contains(const std::string& text, const std::string& part) {
    return text.find(part) != std::string::npos;
}

} // namespace

CPPL_TEST(a_measured_loop_proven_outright_is_named_where_its_statement_stands) {
    const auto evidences = counted().collect();
    CPPL_CHECK_EQ(evidences.size(), std::size_t{1});
    const auto& evidence = evidences.at("c:@F@f#i#");
    CPPL_CHECK(evidence.refusal.empty());
    CPPL_CHECK(evidence.definition == at(1, 10));
    CPPL_CHECK_EQ(evidence.loops.size(), std::size_t{1});
    CPPL_CHECK(evidence.loops.front() == at(3, 5));
}

// SPEC: MEM-060 (1). Termination proven under a precondition does not hold for
// a caller that does not establish it, whatever form the precondition takes.
CPPL_TEST(a_precondition_of_any_kind_refuses_the_loops) {
    Builder stated = counted();
    stated.program.contracts.front().preconditions.push_back(fact(7));
    CPPL_CHECK(contains(refusal(stated.collect(), "c:@F@f#i#"), "states a precondition"));

    Builder refined = counted();
    v::Refinement refinement;
    refined.module.functions.front().parameters.push_back(v::Parameter{"n", v::Type::integer(32, false)});
    refined.module.functions.front().parameters.back().type.refinements.push_back(refinement);
    CPPL_CHECK(contains(refusal(refined.collect(), "c:@F@f#i#"), "states a precondition"));

    Builder premised = counted();
    premised.module.functions.front().object_premises.push_back(expression(at(1, 1)));
    CPPL_CHECK(contains(refusal(premised.collect(), "c:@F@f#i#"), "states a precondition"));

    Builder capable = counted();
    capable.module.functions.front().contract.emplace();
    capable.module.functions.front().contract->capabilities.emplace_back();
    CPPL_CHECK(contains(refusal(capable.collect(), "c:@F@f#i#"), "states a precondition"));
}

// SPEC: MEM-060 (2). A claim that is missing, partial, vacuous or resting on
// anything assumed establishes no loop.
CPPL_TEST(a_claim_not_proven_outright_refuses_the_loops) {
    Builder missing = counted();
    missing.closure.claims.clear();
    CPPL_CHECK(contains(refusal(missing.collect(), "c:@F@f#i#"), "not proven in this compilation"));

    Builder partial = counted();
    partial.closure.claims.front().total = false;
    partial.program.contracts.front().unmeasured_loops.push_back(at(3, 5));
    CPPL_CHECK(contains(refusal(partial.collect(), "c:@F@f#i#"), "states no measure ('decreases')"));

    Builder vacuous = counted();
    vacuous.closure.claims.front().vacuous = true;
    CPPL_CHECK(contains(refusal(vacuous.collect(), "c:@F@f#i#"), "vacuously"));

    Builder assumed = counted();
    assumed.closure.claims.front().premises.push_back(assumed.trusted(0));
    CPPL_CHECK(contains(refusal(assumed.collect(), "c:@F@f#i#"), "trusted law 'assumed'"));

    Builder unsafe = counted();
    unsafe.closure.claims.front().unsafe.push_back(o::UnsafeDependency{at(5, 1), true});
    CPPL_CHECK(contains(refusal(unsafe.collect(), "c:@F@f#i#"), "unsafe block"));

    Builder imported = counted();
    o::ImportedDependency other;
    other.name = "g";
    imported.closure.claims.front().imported.push_back(other);
    CPPL_CHECK(contains(refusal(imported.collect(), "c:@F@f#i#"), "another unit recorded"));

    Builder modeled = counted();
    modeled.closure.claims.front().library.push_back(o::LibraryDependency{});
    CPPL_CHECK(contains(refusal(modeled.collect(), "c:@F@f#i#"), "standard-library model"));

    Builder validated = counted();
    validated.closure.claims.front().runtime.push_back(o::RuntimeCheck{});
    CPPL_CHECK(contains(refusal(validated.collect(), "c:@F@f#i#"), "runtime validation"));

    Builder floating = counted();
    floating.closure.claims.front().floating_environment = true;
    CPPL_CHECK(contains(refusal(floating.collect(), "c:@F@f#i#"), "floating-point environment"));
}

// SPEC: MEM-060 (2). A contract it was proven through counts only if it is
// proven outright itself; a recursion group stands together.
CPPL_TEST(a_contract_proven_through_another_needs_that_one_outright) {
    Builder calls = counted();
    const std::size_t descent = calls.proven(o::Origin::LoopDescent, range(14, 20));
    o::ClaimClosure& callee =
        calls.define(1, "c:@F@g#i#", loop(at(13, 5), range(14, 20), expression(at(15, 5))), {descent});
    callee.premises.push_back(calls.trusted(0));
    calls.closure.claims.front().uses.push_back(o::ClaimUse{o::ClaimKind::Contract, "g", at(12, 1), "c:@F@g#i#"});
    const auto evidences = calls.collect();
    CPPL_CHECK(contains(refusal(evidences, "c:@F@f#i#"), "proven through the contract of 'g'"));
    CPPL_CHECK(contains(refusal(evidences, "c:@F@g#i#"), "trusted law"));

    Builder unknown = counted();
    unknown.closure.claims.front().uses.push_back(o::ClaimUse{o::ClaimKind::Contract, "h", at(12, 1), "c:@F@h#"});
    CPPL_CHECK(contains(refusal(unknown.collect(), "c:@F@f#i#"), "no proven claim of this compilation"));

    Builder group = counted();
    const std::size_t other = group.proven(o::Origin::LoopDescent, range(14, 20));
    o::ClaimClosure& partner =
        group.define(1, "c:@F@g#i#", loop(at(13, 5), range(14, 20), expression(at(15, 5))), {other});
    partner.uses.push_back(o::ClaimUse{o::ClaimKind::Contract, "f", at(1, 1), "c:@F@f#i#"});
    group.closure.claims.front().uses.push_back(o::ClaimUse{o::ClaimKind::Contract, "g", at(12, 1), "c:@F@g#i#"});
    const auto together = group.collect();
    CPPL_CHECK(refusal(together, "c:@F@f#i#").empty());
    CPPL_CHECK(refusal(together, "c:@F@g#i#").empty());
}

// SPEC: MEM-060 (3). Every obligation of the body is PROVEN relative to no
// premise, and every descent belongs to a loop of the body.
CPPL_TEST(a_descent_not_proven_outright_or_owed_by_no_loop_refuses) {
    Builder relative;
    const o::TrustedPremise premise = relative.trusted(0);
    const std::size_t descent = relative.proven(o::Origin::LoopDescent, range(4, 20), {premise});
    relative.define(0, "c:@F@f#i#", loop(at(3, 5), range(4, 20), expression(at(6, 5))), {descent});
    CPPL_CHECK(contains(refusal(relative.collect(), "c:@F@f#i#"), "is not PROVEN outright"));

    Builder stray;
    const std::size_t elsewhere = stray.proven(o::Origin::LoopDescent, range(8, 20));
    stray.define(0, "c:@F@f#i#", loop(at(3, 5), range(4, 20), expression(at(6, 5))), {elsewhere});
    CPPL_CHECK(contains(refusal(stray.collect(), "c:@F@f#i#"), "belongs to no loop"));

    Builder unresolved = counted();
    unresolved.results.front().verdict = o::Verdict::unresolved("no evidence");
    CPPL_CHECK(contains(refusal(unresolved.collect(), "c:@F@f#i#"), "is not PROVEN outright"));
}

// SPEC: MEM-060 (3), (5). A loop that states no measure is not named, even
// where another loop of the body is; nested loops are named each.
CPPL_TEST(only_loops_stating_a_measure_are_named) {
    Builder nested;
    const std::size_t outer = nested.proven(o::Origin::LoopDescent, range(4, 20));
    const std::size_t inner = nested.proven(o::Origin::LoopDescent, range(6, 24));
    nested.define(0, "c:@F@f#i#", loop(at(3, 5), range(4, 20), loop(at(5, 9), range(6, 24), expression(at(7, 9)))),
                  {outer, inner});
    const auto both = nested.collect().at("c:@F@f#i#");
    CPPL_CHECK(both.refusal.empty());
    CPPL_CHECK_EQ(both.loops.size(), std::size_t{2});

    Builder open;
    const std::size_t measured = open.proven(o::Origin::LoopDescent, range(4, 20));
    open.define(0, "c:@F@f#i#", loop(at(3, 5), range(4, 20), loop(at(5, 9), std::nullopt, expression(at(7, 9)))),
                {measured});
    const auto one = open.collect().at("c:@F@f#i#");
    CPPL_CHECK(one.refusal.empty());
    CPPL_CHECK_EQ(one.loops.size(), std::size_t{1});
    CPPL_CHECK(one.loops.front() == at(3, 5));
}

// SPEC: MEM-060 (4). A loop after a branch stands once per route reaching it,
// and is one statement; where one of its copies states no measure, it is not
// named.
CPPL_TEST(a_loop_standing_once_per_route_is_one_statement) {
    Builder routes;
    const std::size_t first = routes.proven(o::Origin::LoopDescent, range(4, 20));
    v::Expr branch = expression(at(2, 5));
    v::Conditional both;
    both.operands.push_back(expression(at(2, 9)));
    both.operands.push_back(loop(at(3, 5), range(4, 20), expression(at(6, 5))));
    both.operands.push_back(loop(at(3, 5), range(4, 20), expression(at(6, 5))));
    branch.node = std::move(both);
    routes.define(0, "c:@F@f#i#", std::move(branch), {first});
    const auto named = routes.collect().at("c:@F@f#i#");
    CPPL_CHECK(named.refusal.empty());
    CPPL_CHECK_EQ(named.loops.size(), std::size_t{1});

    Builder mixed;
    const std::size_t descent = mixed.proven(o::Origin::LoopDescent, range(4, 20));
    v::Expr split = expression(at(2, 5));
    v::Conditional arms;
    arms.operands.push_back(expression(at(2, 9)));
    arms.operands.push_back(loop(at(3, 5), range(4, 20), expression(at(6, 5))));
    arms.operands.push_back(loop(at(3, 5), std::nullopt, expression(at(6, 5))));
    split.node = std::move(arms);
    mixed.define(0, "c:@F@f#i#", std::move(split), {descent});
    CPPL_CHECK(mixed.collect().at("c:@F@f#i#").loops.empty());
}

// SPEC: MEM-060 (4). Overloads share a qualified name, and each is keyed by
// its own identity; a definition Clang does not resolve once is refused.
CPPL_TEST(overloads_are_kept_apart_and_a_definition_is_resolved_once) {
    Builder overloads = counted();
    overloads.define(1, "c:@F@f#i#i#", loop(at(13, 5), std::nullopt, expression(at(15, 5))), {});
    overloads.closure.claims.back().total = false;
    overloads.program.contracts.back().unmeasured_loops.push_back(at(13, 5));
    const auto evidences = overloads.collect();
    CPPL_CHECK(refusal(evidences, "c:@F@f#i#").empty());
    CPPL_CHECK(contains(refusal(evidences, "c:@F@f#i#i#"), "states no measure"));

    Builder twice = counted();
    twice.unit.functions.push_back(twice.unit.functions.front());
    twice.unit.functions.back().location = at(30, 10);
    CPPL_CHECK(contains(refusal(twice.collect(), "c:@F@f#i#"), "not one definition of this unit"));

    Builder unresolved = counted();
    unresolved.unit.functions.clear();
    CPPL_CHECK(contains(refusal(unresolved.collect(), "c:@F@f#i#"), "not one definition of this unit"));

    Builder repeated = counted();
    repeated.program.contracts.push_back(repeated.program.contracts.front());
    CPPL_CHECK(contains(refusal(repeated.collect(), "c:@F@f#i#"), "two verified definitions"));
}

// SPEC: MEM-060 (4), TU-003. Each verified declaration of a function has a
// record, and each carries the body of the definition it resolves to. The
// place named is the definition's, wherever the declaration stands, since the
// runtime definition is compared with it; records whose bodies stand at two
// places are not one definition.
CPPL_TEST(a_declaration_before_its_definition_names_the_definition) {
    const auto stating = [](SourceLocation definition) {
        cppl::clangbridge::StatedResourceContract stated;
        stated.definition = std::move(definition);
        return stated;
    };
    // Only the forward declaration is verified: one record, standing where
    // the declaration does, with the body of the definition at line 9.
    Builder declared = counted();
    declared.unit.functions.front().resource_contract = stating(at(9, 10));
    const auto forward = declared.collect().at("c:@F@f#i#");
    CPPL_CHECK(forward.refusal.empty());
    CPPL_CHECK(forward.definition == at(9, 10));
    CPPL_CHECK_EQ(forward.loops.size(), std::size_t{1});

    // The declaration and the definition are both verified: two records of
    // one definition, in either order.
    Builder both = counted();
    both.unit.functions.front().resource_contract = stating(at(9, 10));
    both.unit.functions.push_back(both.unit.functions.front());
    both.unit.functions.back().location = at(9, 10);
    const auto restated = both.collect().at("c:@F@f#i#");
    CPPL_CHECK(restated.refusal.empty());
    CPPL_CHECK(restated.definition == at(9, 10));
    CPPL_CHECK_EQ(restated.loops.size(), std::size_t{1});
    std::ranges::reverse(both.unit.functions);
    const auto reversed = both.collect().at("c:@F@f#i#");
    CPPL_CHECK(reversed.refusal.empty());
    CPPL_CHECK(reversed.definition == at(9, 10));

    // Two records whose bodies are definitions at two places.
    Builder apart = counted();
    apart.unit.functions.front().resource_contract = stating(at(9, 10));
    apart.unit.functions.push_back(apart.unit.functions.front());
    apart.unit.functions.back().resource_contract = stating(at(30, 10));
    const auto two = apart.collect().at("c:@F@f#i#");
    CPPL_CHECK(contains(two.refusal, "not one definition of this unit"));
    CPPL_CHECK(two.loops.empty());

    // A record naming no definition's place stands for where it is, which is
    // not where the other's definition is.
    Builder unplaced = counted();
    unplaced.unit.functions.push_back(unplaced.unit.functions.front());
    unplaced.unit.functions.front().resource_contract = stating(at(9, 10));
    CPPL_CHECK(contains(refusal(unplaced.collect(), "c:@F@f#i#"), "not one definition of this unit"));
}

// SPEC: ERASE-018, MEM-060 (4). Each loop statement keeps its byte offset in
// the runtime program and its presumed line and column in the analysis: clauses
// spanning lines, clauses between two loops on one line, and a loop after a
// contract's clauses.
CPPL_TEST(erasure_keeps_every_loop_statement_where_it_stands) {
    const std::string source =
        "# 1 \"loops.cpp\"\n"
        "verified unsigned spanning(unsigned n)\n"
        "    ensures (result == n)\n"
        "{\n"
        "    unsigned i = 0u;\n"
        "    while (i < n)\n"
        "        invariant (i <= n)\n"
        "        decreases (n - i)\n"
        "    {\n"
        "        i = i + 1u;\n"
        "    }\n"
        "    unsigned j = 0u; while (j < n) invariant (j <= n) decreases (n - j) { j = j + 1u; } "
        "for (unsigned k = 0u; k < n; k = k + 1u) decreases (n - k) { }\n"
        "    do { j = j - 1u; } while (j > 100u);\n"
        "    return i;\n"
        "}\n";
    cppl::diagnostics::Engine engine;
    const cppl::frontend::TokenStream stream = cppl::frontend::lex(source, "loops.cpp");
    const cppl::frontend::Syntax syntax = cppl::frontend::recognize(stream, engine);
    CPPL_CHECK(!engine.has_errors());
    const cppl::frontend::Projection projection = cppl::frontend::project(stream, syntax, {});
    const cppl::erasure::Erased erased = cppl::erasure::erase(stream, syntax, projection, engine);
    CPPL_CHECK(erased.report.preserved());
    CPPL_CHECK(!engine.has_errors());
    // The line and column a compiler presumes at an offset, honouring line
    // directives ('# N "file"' and '#line N "file"').
    const auto presumed = [](std::string_view text, std::size_t offset) {
        std::size_t line = 1;
        std::size_t start = 0;
        while (true) {
            const std::size_t end = text.find('\n', start);
            if (end == std::string_view::npos || end >= offset)
                break;
            const std::string_view current = text.substr(start, end - start);
            std::string_view directive;
            if (current.starts_with("#line "))
                directive = current.substr(6);
            else if (current.starts_with("# "))
                directive = current.substr(2);
            if (!directive.empty() && directive.front() >= '0' && directive.front() <= '9') {
                line = 0;
                for (std::size_t digit = 0;
                     digit < directive.size() && directive[digit] >= '0' && directive[digit] <= '9'; ++digit)
                    line = line * 10 + static_cast<std::size_t>(directive[digit] - '0');
            } else {
                ++line;
            }
            start = end + 1;
        }
        return std::pair{line, offset - start + 1};
    };
    std::size_t loops = 0;
    for (const std::string_view keyword : {std::string_view("while ("), std::string_view("for (")}) {
        std::size_t analysed = projection.analysis.find(keyword);
        for (std::size_t offset = source.find(keyword); offset != std::string::npos;
             offset = source.find(keyword, offset + 1)) {
            ++loops;
            // The runtime program keeps every byte where it stands.
            CPPL_CHECK(erased.runtime.substr(offset, keyword.size()) == keyword);
            CPPL_CHECK(presumed(erased.runtime, offset) == presumed(source, offset));
            // The analysis keeps every loop statement's presumed line and column.
            CPPL_CHECK(analysed != std::string::npos);
            if (analysed == std::string::npos)
                break;
            CPPL_CHECK(presumed(projection.analysis, analysed) == presumed(source, offset));
            analysed = projection.analysis.find(keyword, analysed + 1);
        }
        CPPL_CHECK(analysed == std::string::npos);
    }
    CPPL_CHECK_EQ(loops, std::size_t{4});
}

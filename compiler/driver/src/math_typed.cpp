// SPEC: SCHEMA-001 to SCHEMA-005, SCHEMA-009 to SCHEMA-011, SCHEMA-030, SCHEMA-066, SCHEMA-067
#include "math_typed.hpp"

#include "cppl/artifact/evidence.hpp"
#include "cppl/automation/evidence.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/obligations/interface.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/source/location.hpp"
#include "math_elaboration.hpp"
#include "math_encode.hpp"
#include "math_notation.hpp"
#include "math_schema.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <deque>
#include <expected>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::driver::math {
namespace {
using N = artifact::SchemaNode;
using P = kernel::Proposition;
using E = kernel::ProofTerm;
using detail::check;
using detail::reject;

struct Search {
    std::size_t fuel{4096};
    bool introduce_first{};
    bool local_negations{};
    std::deque<P> hypotheses = {};
    std::vector<const P*> active = {};

    std::optional<E> introduce(const P& premise, const P& goal, std::size_t depth) {
        hypotheses.push_back(premise);
        auto proof = prove(goal, depth + 1);
        hypotheses.pop_back();
        if (proof)
            return E::implication_introduction(premise, std::move(*proof));
        return {};
    }

    // Project from a conjunction, or use an implication only after
    // constructing evidence of its premise in this invocation's context.
    std::optional<E> use(const P& fact, E proof, const P& goal, std::size_t depth, bool eliminate) {
        if (!fuel || depth > 64)
            return {};
        --fuel;
        if (fact == goal)
            return proof;
        if (std::holds_alternative<kernel::Falsity>(fact.node))
            return E::falsity_elimination(std::move(proof));
        if (const auto* both = std::get_if<kernel::And>(&fact.node)) {
            if (auto left =
                    use(*both->left, E::conjunction_elimination(fact, proof, false), goal, depth + 1, eliminate))
                return left;
            return use(*both->right, E::conjunction_elimination(fact, std::move(proof), true), goal, depth + 1,
                       eliminate);
        }
        if (!eliminate)
            return {};
        const bool pending = std::ranges::find(active, &fact) != active.end();
        if (const auto* arrow = std::get_if<kernel::Implies>(&fact.node)) {
            const auto& result = *arrow->conclusion;
            if (result != goal && !std::holds_alternative<kernel::Implies>(result.node) &&
                !std::holds_alternative<kernel::And>(result.node) && !std::holds_alternative<kernel::Or>(result.node) &&
                !std::holds_alternative<kernel::Falsity>(result.node))
                return {};
            active.push_back(&fact);
            // A nested introduction may now supply this premise. On a
            // repeated arrow permit only a hypothesis or its projection,
            // never another recursive search for the same premise.
            // A negation can send the search back through a disjunction
            // that is about to supply its premise. On the final pass take
            // only a local contradiction, leaving both cases to the split.
            const bool local = pending || (local_negations && std::holds_alternative<kernel::Falsity>(result.node));
            auto premise = local ? lookup(*arrow->premise, depth + 1, false) : prove(*arrow->premise, depth + 1);
            std::optional<E> conclusion;
            if (premise) {
                auto applied = E::implication_elimination(fact, std::move(proof), std::move(*premise));
                conclusion = use(result, std::move(applied), goal, depth + 1, true);
            }
            active.pop_back();
            return conclusion;
        }
        if (pending)
            return {};
        if (const auto* disjunction = std::get_if<kernel::Or>(&fact.node)) {
            // Both implications start in the original environment. The
            // split itself remains in scope but cannot trigger a cycle.
            active.push_back(&fact);
            auto left = introduce(*disjunction->left, goal, depth + 1);
            auto right = left ? introduce(*disjunction->right, goal, depth + 1) : std::nullopt;
            active.pop_back();
            if (left && right)
                return E::disjunction_elimination(fact, std::move(proof), std::move(*left), std::move(*right));
        }
        return {};
    }

    std::optional<E> lookup(const P& goal, std::size_t depth, bool eliminate) {
        for (std::size_t i = hypotheses.size(); i > 0 && fuel; --i) {
            auto p = E::hypothesis({static_cast<std::uint32_t>(hypotheses.size() - i)});
            if (auto found = use(hypotheses[i - 1], std::move(p), goal, depth + 1, eliminate))
                return found;
        }
        return {};
    }

    std::optional<E> prove(const P& goal, std::size_t depth = 0) {
        if (!fuel || depth > 96)
            return {};
        --fuel;
        if (const auto* all = std::get_if<kernel::Forall>(&goal.node)) {
            if (auto body = prove(*all->body, depth + 1))
                return E::forall_introduction(all->binder, std::move(*body));
            return {};
        }
        // A choice produces two implications. Introduce their guards
        // before exploring unrelated instances of a reflected decision.
        for (const bool eliminate : {false, true}) {
            // Before chasing implications in the fallback search, try
            // both disjuncts against just the local facts and projections.
            if (eliminate && introduce_first) {
                if (std::holds_alternative<kernel::Implies>(goal.node) ||
                    std::holds_alternative<kernel::And>(goal.node))
                    break;
                if (const auto* either = std::get_if<kernel::Or>(&goal.node)) {
                    if (auto left = lookup(*either->left, depth + 1, false))
                        return E::disjunction_introduction(std::move(*left), false);
                    if (auto right = lookup(*either->right, depth + 1, false))
                        return E::disjunction_introduction(std::move(*right), true);
                }
            }
            if (auto found = lookup(goal, depth, eliminate))
                return found;
        }
        if (const auto* arrow = std::get_if<kernel::Implies>(&goal.node))
            return introduce(*arrow->premise, *arrow->conclusion, depth);
        if (const auto* both = std::get_if<kernel::And>(&goal.node)) {
            if (auto left = prove(*both->left, depth + 1))
                if (auto right = prove(*both->right, depth + 1))
                    return E::conjunction_introduction(std::move(*left), std::move(*right));
        }
        if (const auto* either = std::get_if<kernel::Or>(&goal.node)) {
            if (auto left = prove(*either->left, depth + 1))
                return E::disjunction_introduction(std::move(*left), false);
            if (auto right = prove(*either->right, depth + 1))
                return E::disjunction_introduction(std::move(*right), true);
        }
        return {};
    }
};

} // namespace

bool structural(const Node& n) {
    if (n.form == Form::Binary && n.text != "==" && n.text != "!=" && n.text != "&&" && n.text != "||" &&
        n.text != "==>" && n.text != "<==>" && n.text != "<" && n.text != "<=" && n.text != ">" && n.text != ">=" &&
        n.text != "+" && n.text != "-" && n.text != "*")
        return false;
    if (n.form == Form::Type && n.text != "@Fn" && n.text != "@Type" && n.text != "@Prop" && n.text != "@N" &&
        n.text != "@Z" && n.text != "@Level" && n.text != "@Instance" && n.text != "@Seq" && n.text != "@Map" &&
        n.text != "@Set" && n.text != "@Fin" && n.text != "@Sized" && n.text != "@Subtype" && n.text != "@Sigma" &&
        n.text != "@Family" && n.text != "@Pi")
        return false;
    if (n.form == Form::Apply && n.text.starts_with("@") && n.text != "@N" && n.text != "@Z")
        return false;
    return std::ranges::all_of(n.parts, structural);
}

namespace {
// SCHEMA-068. Only the choice of encoding: the kernel proves either one.
bool arithmetic_term(const N& n) {
    return n.tag == "add" || n.tag == "sub" || n.tag == "mul" || n.tag == "nat_lit" || n.tag == "int_lit" ||
           n.tag == "toInt" || (detail::model_operation(n.tag) && n.tag != "contains");
}

bool numeric(const N& n) {
    return arithmetic_term(n) || n.tag == "le" || n.tag == "lt" || std::ranges::any_of(n.parts, numeric);
}

// An operation or inclusive order is computed, not only compared or
// written as a literal, such as a literal bound of a finite domain.
bool calculated(const N& n) {
    return n.tag == "add" || n.tag == "sub" || n.tag == "mul" || n.tag == "le" ||
           (detail::model_operation(n.tag) && n.tag != "contains") || std::ranges::any_of(n.parts, calculated);
}

// A comparison of scalar terms, possibly negated or combined. It decides
// no predicate, proposition parameter or opaque value.
bool scalar_claim(const N& goal) {
    if (goal.tag == "lt" || goal.tag == "le")
        return true;
    if (goal.tag == "imp" && goal.parts.size() == 2 && goal.parts[1].tag == "bottom")
        return scalar_claim(goal.parts[0]);
    if (goal.tag == "and" || goal.tag == "or")
        return std::ranges::all_of(goal.parts, scalar_claim);
    return goal.tag == "eq" &&
           std::ranges::any_of(goal.parts, [](const N& side) { return arithmetic_term(side) || side.tag == "value"; });
}

// PROOFFAIL-001. A reduction that checked the proposition but cannot
// encode it this way leaves the obligation unresolved.
bool unresolved(const std::string& reason) {
    return reason == "typed atom limit" || reason == "quantified reduction limit" ||
           reason == "quantified branch limit" || reason == "expected a scalar observation" ||
           reason == "expected scalar finite index property" || reason == "expected scalar natural witness property" ||
           reason == "unproved non-scalar observation equality" ||
           reason == "expected a scalar proposition under observation" || reason == "constructor case expansion limit";
}

// SPEC: SCHEMA-023, SCHEMA-063. Propose only a dictionary, field
// ordinals and premise references. The artifact reader reconstructs
// the equations and both sides of the claimed permutation.
std::optional<N> product_edge(const N& law, const std::vector<artifact::SchemaClaim>& prefix) {
    const auto& given = law.parts[1].parts;
    if (given.size() < 4 || law.parts[2].tag != "eq" || law.parts[3].tag != "direct")
        return {};
    std::size_t trials = 0;
    for (const auto& premise : given) {
        const auto& p = premise.tag == "named" ? premise.parts.front() : premise;
        if (p.tag != "all" || p.parts[1].tag != "eq")
            continue;
        const auto& lhs = p.parts[1].parts[0];
        if (lhs.tag != "invoke" || lhs.parts.size() != 3 || lhs.parts[1].tag != "member")
            continue;
        const auto& unit = lhs.parts[1];
        const auto try_edge = [&](N action) -> std::optional<N> {
            if (trials >= 16)
                return {};
            ++trials;
            N edge{"factors",
                   lhs.slot,
                   {N{"operation", lhs.parts[0].slot}, N{"neutral", unit.parts[0].slot}, std::move(action)}};
            auto candidate = law;
            candidate.parts[3] = edge;
            const auto schema = artifact::encode_schema(candidate);
            if (!schema.empty() && artifact::reduce_schema(schema, prefix))
                return edge;
            return {};
        };
        std::vector<N> insertions;
        for (std::size_t i = 0; i < given.size(); ++i) {
            const auto& fact = given[i].tag == "named" ? given[i].parts[0] : given[i];
            if (fact.tag == "eq" && fact.parts[1] == unit)
                insertions.push_back({"insert", i});
            if (fact.tag == "all" && fact.parts[1].tag == "eq" && fact.parts[1].parts[1] == unit) {
                const auto& call = fact.parts[1].parts[0];
                if (call.tag == "invoke" && call.parts.size() == 3 && call.parts[1] == N{"nat_lit"})
                    if (auto edge = try_edge({"iterate", call.parts[0].slot}))
                        return edge;
            }
        }
        for (const auto& a : insertions)
            for (const auto& b : insertions)
                if (auto edge = try_edge({"balance", 0, {a, b}}))
                    return edge;
    }
    return {};
}

bool conditional(const N& n) {
    return n.tag == "choice" || std::ranges::any_of(n.parts, conditional);
}

bool has_decision(const N& n) {
    return n.tag == "choice" || (n.tag == "iff" && n.parts.size() == 2 && n.parts.front().tag == "holds") ||
           std::ranges::any_of(n.parts, has_decision);
}

bool has_disjunction(const N& n) {
    return n.tag == "or" || std::ranges::any_of(n.parts, has_disjunction);
}

bool includes_finite(const N& n) {
    return n.tag == "fin" || std::ranges::any_of(n.parts, includes_finite);
}

bool includes_pair(const N& n) {
    return n.tag == "sigma" || std::ranges::any_of(n.parts, includes_pair);
}

bool includes_existential(const N& n) {
    return n.tag == "some" || std::ranges::any_of(n.parts, includes_existential);
}

bool quantified(const N& n) {
    return n.tag == "all" || n.tag == "some" || std::ranges::any_of(n.parts, quantified);
}

bool quantifies_finite(const N& n) {
    if ((n.tag == "all" || n.tag == "some") && n.parts.size() == 2 && n.parts[0].tag == "fin")
        return true;
    return std::ranges::any_of(n.parts, quantifies_finite);
}

bool witness_search(const N& goal) {
    if (goal.tag == "all" || goal.tag == "imp")
        return witness_search(goal.parts.back());
    if (goal.tag != "some")
        return false;
    const auto& domain = goal.parts.front();
    return domain.tag == "natural" || (domain.tag == "fin" && domain.parts.front() != N{"nat_lit"});
}

bool mixed_signature(const N& binder) {
    if (binder.tag != "fn")
        return false;
    bool has_scalar = false;
    bool has_opaque = false;
    for (std::size_t i = 0; i + 1 < binder.parts.size(); ++i) {
        const auto& tag = binder.parts[i].tag;
        if (tag == "integer" || tag == "natural" || tag == "boolean")
            has_scalar = true;
        else
            has_opaque = true;
    }
    return has_scalar && has_opaque;
}

bool collection_goal(const N& goal, const N& context) {
    if (goal.tag != "eq" && goal.tag != "heq")
        return false;
    for (const auto& operand : goal.parts) {
        if (operand.tag != "ref" || operand.slot >= context.parts.size())
            continue;
        const auto& carrier = context.parts[operand.slot].tag;
        if (carrier == "seq" || carrier == "sized" || carrier == "map" || carrier == "set")
            return true;
    }
    return false;
}

void import_candidate(obligations::Obligation& law, const obligations::ImportedLaw& candidate) {
    auto doc = artifact::read_evidence(candidate.record.evidence);
    if (!doc || doc->kernel != kernel::kKernelVersion || doc->core != kernel::kFormalCoreVersion ||
        !doc->definitions.empty() || doc->obligations.size() != 1)
        throw ProofFailure("invalid typed Law interface evidence");
    auto& entry = doc->obligations.front();
    // reduce_schema has already reconstructed the typed declaration
    // against this unit's prefix. The kernel still checks the candidate.
    if (entry.schema != law.schema || entry.id != artifact::schema_id(law.schema, law.id.digest.to_hex()) ||
        entry.subject != candidate.record.name || entry.origin != "law proposition" || !entry.premises.empty() ||
        entry.goal != law.goal || !entry.proof ||
        (!law.schema.starts_with("schema1 (numeric ") && !artifact::uniform_schema_proof(law.goal, *entry.proof)))
        throw ProofFailure("typed Law interface does not match local declaration");
    law.schema_origin = candidate.origin;
    law.evidence = std::move(entry.proof);
}
} // namespace

source::Digest certificate_identity(std::string_view certificate) {
    source::Hasher identity;
    identity.update_field(kernel::kKernelVersion);
    identity.update_field(kernel::kFormalCoreVersion);
    identity.update_field(certificate);
    return identity.finish();
}

bool unnamed(const frontend::Syntax& syntax, std::size_t offset) {
    return std::ranges::any_of(syntax.namespaces, [&](const auto& scope) {
        return scope.body.offset <= offset && offset < scope.body.end() &&
               std::ranges::any_of(scope.path, [](const auto& step) { return step.name.empty(); });
    });
}

TypedLaws::TypedLaws(const frontend::Syntax& syntax, const obligations::Imports* imports)
    : source_syntax(syntax),
      interfaces(imports) {
    if (imports)
        for (const auto& candidate : imports->laws) {
            candidates.emplace(candidate.record.statement.to_hex(), &candidate);
            recorded.emplace(candidate.record.name, &candidate);
            for (const auto& name : candidate.record.aliases)
                recorded.emplace(name, &candidate);
        }
}

void Attempt::undo() const {
    laws.claims.erase(laws.claims.begin() + static_cast<std::ptrdiff_t>(claims), laws.claims.end());
    obligations.erase(obligations.begin() + static_cast<std::ptrdiff_t>(owed), obligations.end());
    laws.available = budget;
}

void TypedLaws::remember_definition(std::size_t index, const Node& definition) {
    if (structural(definition))
        definitions.emplace(definition.text, std::pair{index, &definition});
}

bool TypedLaws::accepts(const Node& law, const frontend::ProofDeclaration* proof) const {
    if (law.form != Form::Schema)
        return false;
    if (proof) {
        const auto& steps = proof->statements;
        // SCHEMA-098. No ordinary application reaches a concrete Law, which a
        // typed claim cites. A Law read as mathematical that is no typed claim
        // keeps its ordinary applications, whatever has cited it before.
        if (steps.size() == 1) {
            const auto ordinary = untyped.find(steps.front().reference);
            if (ordinary == untyped.end() ? positions.contains(steps.front().reference) : !ordinary->second.read)
                return true;
        }
        // One exact of a Law that is not a typed claim stays an ordinary application.
        const bool application =
            steps.size() == 1 && steps.front().kind == frontend::ProofStatementKind::Exact &&
            std::ranges::none_of(law[1].parts, [&](const Node& p) { return p.text == steps.front().reference; });
        if (!application)
            return structural(law);
    }
    const auto uses = [&](const auto& self, const Node& n) -> bool {
        if (n.form == Form::Type && n.text == "@Fin")
            return true;
        // COLLECTION-005. Only a typed Law reads a collection literal.
        if (collection_literal(n))
            return true;
        if (n.form == Form::Apply && (definitions.contains(n.text) || n.text == "branch"))
            return true;
        if ((n.form == Form::Name || n.form == Form::Apply) &&
            (inductives.contains(n.text) || constructors.contains(n.text)))
            return true;
        return std::ranges::any_of(n.parts, [&](const Node& part) { return self(self, part); });
    };
    return structural(law) &&
           (uses(uses, law) || std::ranges::any_of(law[1].parts, [](const Node& n) { return !n.text.empty(); }) ||
            std::ranges::any_of(law[0].parts, [](const Node& n) {
                return n[0].text == "@Type" || n[0].text == "@Fn" || n[0].text == "@Prop" || n[0].text == "@Level" ||
                       n[0].text == "@Seq" || n[0].text == "@Map" || n[0].text == "@Set" || n[0].text == "@Instance" ||
                       n[0].text == "@Fin" || n[0].text == "@Sized" || n[0].text == "@Sigma" ||
                       n[0].text == "@Subtype" || n[0].text == "@Family" || n[0].text == "@Pi";
            }));
}

void encode_sequent(const Sequent& sequent, Encode& encoder, N& context, N& given, N& goal) {
    for (const auto* binder : sequent.binders)
        context.parts.push_back(encoder.bind(*binder));
    for (const auto& premise : sequent.premises) {
        const Node named{Form::Name, premise.name, premise.proposition ? premise.proposition->line : 0};
        N condition;
        if (premise.established) {
            // SCHEMA-077. Binders introduced since take the slots after the
            // context, so the binders inside the proposition move past them.
            auto restated = artifact::rebase_schema(*premise.established, premise.scope, sequent.binders.size());
            check(restated.has_value(), named, restated ? "" : restated.error());
            condition = std::move(*restated);
        } else if (premise.proposition == nullptr) {
            reject(named, "a premise states a proposition");
        } else {
            condition = encoder.expr(*premise.proposition);
        }
        if (!premise.name.empty()) {
            detail::bind_name(encoder.names, named, {});
            encoder.witnesses.emplace(premise.name, given.parts.size());
            encoder.facts.emplace(premise.name, condition);
            condition = N{"named", 0, {condition}};
        }
        given.parts.push_back(std::move(condition));
    }
    if (sequent.established)
        goal = *sequent.established;
    else
        goal = sequent.goal ? encoder.expr(*sequent.goal) : N{"top"};
    state_over_carriers(sequent, encoder, context, given, goal);
}

namespace {
// SCHEMA-066. The edge of an earlier Law used at written arguments. Without
// arguments it stands at the parameters of the Law in which it is used, and
// an earlier Law that declares no value parameter takes none.
N applied(const Node& law, const TypedLaws& laws, const Sequent& sequent, const Application& application,
          Encode& encoder, const N& context) {
    if (application.claim) {
        // SCHEMA-097. A claim over the binders of this sequent stands at each of them.
        N edge{"forall_elim", *application.claim, {N{"d" + laws.claims.at(*application.claim).identity}}};
        for (std::size_t binder = 0; binder < context.parts.size(); ++binder)
            edge.parts.push_back({"ref", binder});
        return edge;
    }
    const auto it = laws.positions.find(std::string(application.law));
    check(it != laws.positions.end(), law, "incompatible parametric Law application");
    const auto& prior = laws.claims.at(it->second);
    N edge{"forall_elim", it->second, {N{"d" + prior.identity}}};
    if (application.arguments->empty()) {
        const auto value = [](const N& formal) {
            return formal.tag != "sort";
        };
        if (std::ranges::any_of(prior.statement.parts.at(0).parts, value))
            for (std::size_t i = 0; i < sequent.parameters; ++i)
                if (value(context.parts[i]))
                    edge.parts.push_back({"ref", i});
        return edge;
    }
    for (const auto& actual : *application.arguments) {
        if (actual.form == Form::Number)
            edge.parts.push_back({"numeral", Encode::numeral(actual)});
        else if ((actual.form == Form::Type && !collection_literal(actual)) || actual.text == "bool" ||
                 laws.inductives.contains(actual.text))
            edge.parts.push_back(encoder.type(actual));
        else {
            check(structural(actual), actual, "unsupported mathematical argument");
            if (actual.form == Form::Name && actual.text != "true" && actual.text != "false")
                check(encoder.slots.contains(actual.text) || laws.constructors.contains(actual.text), actual,
                      "expected a bound parametric argument");
            edge.parts.push_back(encoder.evidence_term(actual));
        }
    }
    return edge;
}
} // namespace

artifact::SchemaNode TypedLaws::concluded(const Node& law, const Sequent& sequent, const Application& application) {
    Encode encoder;
    EncodeHelpers helpers{*this};
    encoder.helpers = &helpers;
    encoder.structures = &structures;
    N context{"context"}, given{"given"}, goal;
    auto open = sequent;
    open.goal = nullptr;
    open.established = nullptr;
    encode_sequent(open, encoder, context, given, goal);
    auto edge = applied(law, *this, sequent, application, encoder, context);
    N statement{"law", 0, {std::move(context), std::move(given), std::move(goal), std::move(edge)}};
    add_definitions(statement, helpers);
    const auto schema = artifact::encode_schema(statement);
    check(!schema.empty() && schema.size() <= available, law, "typed Law reduction limit");
    auto result = artifact::applied_schema(schema, claims);
    if (!result)
        reject(law, result.error());
    return std::move(*result);
}

bool TypedLaws::observable(const Sequent& sequent) {
    Encode encoder;
    EncodeHelpers helpers{*this};
    encoder.helpers = &helpers;
    encoder.structures = &structures;
    N context{"context"}, given{"given"}, goal;
    encode_sequent(sequent, encoder, context, given, goal);
    N statement{"numeric", 0, {std::move(context), std::move(given), std::move(goal), N{"direct"}}};
    statement.slot = std::ranges::any_of(statement.parts[0].parts, mixed_signature) ? 1 : 0;
    add_definitions(statement, helpers);
    const auto schema = artifact::encode_schema(statement);
    return !schema.empty() && schema.size() <= available && artifact::reduce_schema(schema, claims).has_value();
}

Sequent declared_sequent(const Node& law) {
    Sequent sequent{.law = &law};
    for (const auto& binder : law[0].parts) {
        check(binder.text != law.text, binder, "binder shadows Law name");
        sequent.binders.push_back(&binder);
    }
    sequent.parameters = sequent.binders.size();
    for (const auto& premise : law[1].parts)
        sequent.premises.push_back({premise.text, &premise[0]});
    sequent.goal = &law[2];
    return sequent;
}

void TypedLaws::publish(const Node& law, std::size_t position) {
    check(positions.emplace(law.text, position).second, law, "ambiguous parametric Law name");
    written.emplace(law.text, &law);
}

void TypedLaws::add(const frontend::TokenStream& stream, const Node& law, const frontend::ProofDeclaration* proof,
                    source::SourceLocation& location, source::ByteSpan& span,
                    std::vector<obligations::Obligation>& obligations) {
    check(structural(law), law, "unsupported expression in typed Law application");
    const auto sequent = declared_sequent(law);
    if (proof) {
        check(proof->body.offset == span.end() && proof->body.end() <= stream.text().size(), law,
              "parametric proof span mismatch");
        span.length += proof->body.length;
        check(!stream.spelling(span).contains('#'), law, "directive inside a parametric proof");
    }
    const source::SourceRange range{location, span};
    publish(law, proof ? prove(stream, law, sequent, proof->statements, location, range, obligations)
                       : bodiless(stream, law, sequent, location, range, obligations));
}

// SCHEMA-070. The proof of a written body is a cut over claims that were each
// checked on their own. Its last lemma states the goal that remained.
std::size_t TypedLaws::conclude(const Node& law, const Sequent& sequent, std::vector<artifact::SchemaNode> steps,
                                const source::SourceRange& range, std::vector<obligations::Obligation>& obligations,
                                const Terminal* terminal) {
    Encode encoder;
    EncodeHelpers helpers{*this};
    encoder.helpers = &helpers;
    encoder.structures = &structures;
    N context{"context"}, given{"given"}, goal, edge{"cut", 0, {N{"assumption"}}};
    encode_sequent(sequent, encoder, context, given, goal);
    if (terminal) {
        N closing{terminal->tag, terminal->slot};
        for (const auto& term : terminal->terms)
            closing.parts.push_back(encoder.evidence_term(term));
        for (const auto& term : terminal->read)
            closing.parts.push_back(term);
        edge = steps.empty() ? std::move(closing) : N{"cut", 0, {std::move(closing)}};
    }
    obligations::Obligation result;
    result.subject = law.text;
    result.range = range;
    result.local_schema = unnamed(source_syntax, range.span.offset);
    for (auto& step : steps) {
        if (step.tag == "lemma")
            result.local_schema |= obligations.at(step.slot).local_schema;
        edge.parts.push_back(std::move(step));
    }
    N statement{"law", 0, {std::move(context), std::move(given), std::move(goal), std::move(edge)}};
    add_definitions(statement, helpers);
    result.schema = artifact::encode_schema(statement);
    check(!result.schema.empty() && result.schema.size() <= available, law, "typed Law reduction limit");
    auto claim = artifact::reduce_schema(result.schema, claims);
    if (!claim)
        reject(law, claim.error());
    result.goal = claim->goal;
    result.id = {certificate_identity(result.schema)};
    result.evidence = E::implication_introduction(P::falsity(), E::hypothesis({0}));
    available -= result.schema.size();
    claims.push_back(std::move(*claim));
    obligations.push_back(std::move(result));
    return claims.size() - 1;
}

std::optional<std::size_t> TypedLaws::emit(const Node& law, const Sequent& sequent, const Application* application,
                                           bool attempt, const source::SourceRange& range,
                                           std::vector<obligations::Obligation>& obligations) {
    Encode encoder;
    EncodeHelpers helpers{*this};
    encoder.helpers = &helpers;
    encoder.structures = &structures;
    N context{"context"}, given{"given"}, goal, proof{"direct"};
    encode_sequent(sequent, encoder, context, given, goal);
    if (application)
        proof = applied(law, *this, sequent, *application, encoder, context);
    obligations::Obligation result;
    result.subject = law.text;
    result.range = range;
    N statement{"law", 0, {context, given, goal, std::move(proof)}};
    add_definitions(statement, helpers);
    const auto edge = statement.parts[3];
    // Arithmetic in the bound alone does not make an arbitrary
    // predicate on finite indices into a scalar predicate.
    // At an exact application the only finite domain may occur in a
    // prerequisite of the earlier Law, even with no index at the call.
    const bool finite =
        includes_finite(statement) || (edge.tag == "forall_elim" && claims.at(edge.slot).statement.tag == "law" &&
                                       quantifies_finite(claims.at(edge.slot).statement.parts.at(1)));
    if (auto planned = product_edge(statement, claims))
        statement.parts[3] = std::move(*planned);
    const bool product =
        statement.parts[3].tag == "factors" || (edge.tag == "forall_elim" && claims[edge.slot].statement.tag == "law" &&
                                                claims[edge.slot].statement.parts[3].tag == "factors");
    // SCHEMA-007, SCHEMA-036. A match on a binder of an inductive type is
    // opaque to the scalar reading: such a statement is read structurally,
    // where it gets the cases of that binder (TypedLaws::automatic). The
    // scalar reading stays the last resort.
    const auto scrutinizes = [&](const auto& self, const N& n) -> bool {
        if (n.tag == "match" && !n.parts.empty() && n.parts[0].tag == "ref" && n.parts[0].slot < context.parts.size() &&
            context.parts[n.parts[0].slot].tag == "data")
            return true;
        return std::ranges::any_of(n.parts, [&](const N& part) { return self(self, part); });
    };
    const bool opaque = !scalar_matches && (scrutinizes(scrutinizes, given) || scrutinizes(scrutinizes, goal));
    opaque_matches |= opaque;
    const bool arithmetic = !product && !opaque && numeric(statement) && !collection_goal(goal, context);
    // A statement that only compares or writes literals is read
    // structurally first. Without a structural proof it turns scalar below.
    if (arithmetic && calculated(statement) && !finite && !conditional(statement)) {
        statement.tag = "numeric";
        statement.slot = std::ranges::any_of(context.parts, mixed_signature) ? 1 : 0;
    }
    result.local_schema = unnamed(source_syntax, range.span.offset) ||
                          (edge.tag == "forall_elim" && obligations.at(edge.slot).local_schema);
    N required;
    auto prepare = [&](bool trial = false) -> std::expected<artifact::SchemaClaim, std::string> {
        auto schema = artifact::encode_schema(statement);
        if (trial && (schema.empty() || schema.size() > available))
            return std::unexpected("typed Law reduction limit");
        check(!schema.empty() && schema.size() <= available, law, "typed Law reduction limit");
        auto claim = artifact::reduce_schema(schema, claims, required.tag.empty() ? &required : nullptr);
        if (trial && !claim)
            return claim;
        // PROOFFAIL-001. These failures occur after checking the typed
        // proposition. They leave the proof obligation unresolved.
        if (!claim && unresolved(claim.error()))
            throw ProofFailure("typed Law is not proven (" + claim.error() + ")");
        if (!claim)
            reject(law, claim.error());
        result.schema = std::move(schema);
        result.goal = claim->goal;
        result.id = {certificate_identity(result.schema)};
        const auto candidate = candidates.find(claim->identity);
        if (!result.local_schema && candidate != candidates.end())
            import_candidate(result, *candidate->second);
        else if (statement.tag == "law") {
            result.evidence = Search{}.prove(result.goal);
            if (!result.evidence &&
                (statement.slot == 1 || statement.parts[3].tag == "focus" || statement.parts[3].tag == "branches"))
                result.evidence = Search{.introduce_first = true}.prove(result.goal);
            if (!result.evidence && statement.slot == 1 && has_disjunction(claim->statement))
                result.evidence = Search{.introduce_first = true, .local_negations = true}.prove(result.goal);
        }
        return claim;
    };
    const bool first_numeric = statement.tag == "numeric";
    bool selectable = statement.tag == "law" && !product && quantified(statement);
    auto claim = prepare(selectable || attempt || first_numeric);
    // SCHEMA-068. A statement that only looks scalar keeps its structural
    // reading when the scalar one cannot encode it. Its own scalar
    // failure is reported again below if the structural proof fails too.
    if (!claim && first_numeric && unresolved(claim.error())) {
        statement.tag = "law";
        statement.slot = 0;
        selectable = !product && quantified(statement);
        claim = prepare(selectable || attempt);
    }
    if (!claim && attempt && claim.error() == "instantiated result differs from the requested goal")
        return std::nullopt;
    // SCHEMA-006. Match against the checked expansion, including named
    // properties. An empty selection avoids enumerating the entire product
    // of instantiations just to recover the normalized statement.
    if (!claim && (claim.error() == "typed atom limit" || claim.error() == "quantified reduction limit")) {
        statement.parts[3] = N{"focus", 0, {edge}};
        claim = prepare(true);
        if (!result.evidence)
            statement.parts[3] = edge;
    }
    if (!claim)
        claim = prepare();
    // Keep the original sequent and its proof identity whenever it works.
    // Splitting a choice only in positive position can lose an opaque
    // equation that previously matched a local hypothesis.
    if (statement.tag == "law" && !result.evidence && has_decision(claim->statement)) {
        statement.slot = 1;
        claim = prepare();
    }
    if (!product && finite && statement.tag == "law" && !result.evidence &&
        (edge.tag == "forall_elim" || quantifies_finite(claim->statement))) {
        const auto previous = statement.slot;
        statement.slot = 0;
        statement.parts[3] = N{"finite", 0, {edge}};
        auto projected = prepare(true);
        if (!projected || !result.evidence) {
            statement.parts[3] = N{"finite_unit", 0, {edge}};
            projected = prepare(true);
        }
        if (projected && result.evidence)
            claim = std::move(projected);
        else {
            statement.parts[3] = edge;
            statement.slot = previous;
        }
    }
    const auto project = [&](N proposal) {
        if (proposal.tag.empty())
            return;
        const auto previous = statement.slot;
        statement.slot = 0;
        statement.parts[3] = std::move(proposal);
        auto projected = prepare(true);
        if (projected && result.evidence)
            claim = std::move(projected);
        else {
            statement.parts[3] = edge;
            statement.slot = previous;
        }
    };
    if (!product && statement.tag == "law" && !result.evidence && includes_pair(statement))
        project(N{"components", 0, {edge}});
    if (!product && statement.tag == "law" && !result.evidence && includes_existential(statement))
        project(N{"unpack", 0, {edge}});
    if (!product && statement.tag == "law" && !result.evidence && (quantified(goal) || edge.tag == "forall_elim"))
        project(N{"branches", 0, {edge}});
    if (!product && statement.tag == "law" && !result.evidence &&
        (includes_existential(statement) || edge.tag == "forall_elim")) {
        for (const auto& call : witness_calls(context, goal)) {
            project(N{"supply", 0, {edge, call}});
            if (result.evidence)
                break;
        }
    }
    if (!product && statement.tag == "law" && !result.evidence &&
        (quantified(statement) || edge.tag == "forall_elim")) {
        project(N{"combined", 0, {edge}});
        if (!result.evidence && finite)
            project(N{"combined", 1, {edge}});
        if (!result.evidence && edge.tag == "direct" && includes_existential(goal)) {
            auto plan = branch_calls(context, goal, edge);
            if (plan.parts.size() > 1) {
                project(plan);
                if (!result.evidence && finite) {
                    plan.slot = 1;
                    project(std::move(plan));
                }
            }
        }
    }
    if (selectable && !result.evidence) {
        project(select_instances(claim->statement, edge, required, false));
        if (!result.evidence && required.tag == "all")
            project(select_binders(claim->statement, edge, required));
        if (!result.evidence && required.tag == "and")
            project(select_instances(claim->statement, edge, required, true));
    }
    // A finite statement turns scalar for a computation or a scalar claim,
    // not for a literal bound or a strict order inside a quantifier.
    if (statement.tag == "law" && !result.evidence &&
        ((arithmetic && (!finite || calculated(statement))) ||
         (edge.tag == "direct" && (witness_search(goal) || (finite && scalar_claim(goal)))))) {
        // A comparison or literal alone only offers the scalar reading: a
        // statement it cannot encode stays an unproven structural Law.
        const bool offered = !calculated(statement) && !(edge.tag == "direct" && witness_search(goal));
        const auto previous = statement.slot;
        statement.tag = "numeric";
        statement.slot = std::ranges::any_of(context.parts, mixed_signature) ? 1 : 0;
        auto scalar = prepare(true);
        // SCHEMA-094. Where an equality of reads or calls at a type without
        // a scalar reading stops the plain reading, the congruent reading
        // requires the equality of their operands instead, and falsity where
        // nothing relates the two sides. It is kept only with a proof that
        // the kernel accepts: a Law it leaves unproven is refused as the
        // plain reading refuses it, by the reason given below. The plain
        // reading reports such an equality by its own reason, by the branch
        // limit of the conjunctions that only it splits, or, beside an
        // assumed quantifier, by the refusal of its reading without SCHEMA-068.
        if (!scalar && (scalar.error() == "unproved non-scalar observation equality" ||
                        scalar.error() == "quantified branch limit" ||
                        scalar.error() == "expected a scalar proposition under observation")) {
            statement.slot += 2;
            auto congruent = prepare(true);
            if (congruent && !result.evidence)
                if (auto found = automation::propose(kernel::Context{}, result.goal); found && found->acceptance)
                    result.evidence = std::move(found->proof);
            if (congruent && result.evidence)
                scalar = std::move(congruent);
            else
                statement.slot -= 2;
        }
        if (!scalar && !offered)
            scalar = prepare();
        if (scalar)
            claim = std::move(scalar);
        else {
            statement.tag = "law";
            statement.slot = previous;
        }
    }
    // SCHEMA-007. Only a binder of an inductive type or `bool` that the
    // sequent reads, or a leading binder of the goal, is a case subject: a
    // declaration of the unit that the Law does not mention changes nothing
    // about its proof.
    const auto subject = [&](const char* tag) {
        const auto read = [&](const auto& self, const N& n, std::size_t slot) -> bool {
            return (n.tag == "ref" && n.slot == slot) ||
                   std::ranges::any_of(n.parts, [&](const N& part) { return self(self, part, slot); });
        };
        for (std::size_t slot = 0; slot < context.parts.size(); ++slot)
            if (context.parts[slot].tag == tag && (read(read, given, slot) || read(read, goal, slot)))
                return true;
        for (const N* leading = &goal; leading->tag == "all" && leading->parts.size() == 2;
             leading = &leading->parts[1])
            if (leading->parts[0].tag == tag)
                return true;
        return false;
    };
    const bool inductive = subject("data");
    if (statement.tag == "law" && !result.evidence && edge.tag == "direct" && (inductive || subject("boolean"))) {
        // A written exact edge must survive even if case analysis alone
        // could prove the requested conclusion.
        statement.parts[3].tag = "cases";
        // SCHEMA-007. A `bool` parameter alone only offers its two cases.
        if (inductive)
            claim = prepare();
        else if (auto split = prepare(true))
            claim = std::move(split);
        else
            statement.parts[3].tag = "direct";
    }
    available -= result.schema.size();
    if (statement.tag == "law" && !result.evidence) {
        auto reason = std::string("typed Law is not proven");
        if (goal.tag == "all" || goal.tag == "some")
            reason += " (quantified parametric goal)";
        if (std::ranges::any_of(context.parts, [](const auto& t) { return t.tag == "prop"; }))
            reason += " (the automatic case split decides no @Prop parameter)";
        throw ProofFailure(reason);
    }
    claims.push_back(std::move(*claim));
    obligations.push_back(std::move(result));
    return claims.size() - 1;
}
} // namespace cppl::driver::math

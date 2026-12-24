// SPEC: SCHEMA-070 to SCHEMA-075, SCHEMA-077, SCHEMA-078, SCHEMA-086, PROOF-006 to PROOF-016, PROOF-018
// The written proof of a mathematical Law (GRAMMAR.md 3.1, 5). Every statement
// becomes a claim over the sequent that stands where it is written. The Law's
// own claim is the cut over those claims. Nothing here decides validity: the
// reader and the kernel check each claim and each step again.
#include "cppl/artifact/evidence.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/location.hpp"
#include "math_elaboration.hpp"
#include "math_encode.hpp"
#include "math_proof_body.hpp"
#include "math_schema.hpp"
#include "math_typed.hpp"
#include "math_typed_quotient.hpp"

#include <algorithm>
#include <cstddef>
#include <exception>
#include <iterator>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace cppl::driver::math {
namespace proof {
using Kind = frontend::ProofStatementKind;
using detail::check;
using detail::reject;

Node rebuilt(const Node& n, std::vector<Node> parts) {
    Node out{n.form, n.text, n.line};
    out.offset = n.offset;
    for (auto& part : parts)
        out.add(std::move(part));
    return out;
}

// The part of a member access that is a label and no variable: the member
// name, which follows a computed receiver and stands first after a named one.
std::size_t label(const Node& n) {
    return n.form != Form::Member ? n.parts.size() : n.text.empty() ? 1 : 0;
}

// Every occurrence of a name bound inside a premise. A member label and the
// constructor of a match arm are not variables.
Node renamed(const Node& n, const std::string& from, const std::string& to) {
    std::vector<Node> parts;
    parts.reserve(n.parts.size());
    for (std::size_t i = 0; i < n.parts.size(); ++i)
        parts.push_back(i == label(n) ? n.parts[i] : renamed(n.parts[i], from, to));
    auto out = rebuilt(n, std::move(parts));
    const bool variable =
        n.form == Form::Name || n.form == Form::Apply || n.form == Form::Member || n.form == Form::Binder;
    if (variable && n.text == from)
        out.text = to;
    return out;
}

namespace {
bool mentions(const Node& n, const std::string& name) {
    return n.text == name || std::ranges::any_of(n.parts, [&](const Node& part) { return mentions(part, name); });
}
} // namespace

// A use of a name from the scope around an expression. A binding list or a
// match arm that carries the name hides it.
bool uses(const Node& n, const std::string& name) {
    if (n.form == Form::Arm && n.parts.size() == 2 && n[0].text == name)
        return false;
    for (const auto& part : n.parts)
        if (part.form == Form::List && std::ranges::any_of(part.parts, [&](const Node& binder) {
                return binder.form == Form::Binder && binder.text == name;
            }))
            return false;
    if ((n.form == Form::Name || n.form == Form::Apply || n.form == Form::Member) && n.text == name)
        return true;
    for (std::size_t i = 0; i < n.parts.size(); ++i)
        if (i != label(n) && uses(n.parts[i], name))
            return true;
    return false;
}

// SCHEMA-078. An expression with a definition in place of every free use of
// its name. A binder of the expression that the definition mentions is
// renamed first, so nothing of the definition is captured. An applied name
// stands for a function name or for a lambda, which is then reduced.
Node unfolded(const Node& n, const std::string& name, const Node& value, std::size_t& renamings) {
    if (!uses(n, name))
        return n;
    if (n.form == Form::Name)
        return value;
    const bool branch = n.form == Form::Apply && n.text == "branch" && !n.parts.empty() && n[0].parts.size() == 4;
    if (branch && n[0][1].text == name) {
        auto arguments = n[0].parts;
        arguments[0] = unfolded(arguments[0], name, value, renamings);
        std::vector<Node> list;
        list.push_back(rebuilt(n[0], std::move(arguments)));
        return rebuilt(n, std::move(list));
    }
    auto current = n;
    const auto avoid = [&](const std::string& binder) {
        if (uses(value, binder))
            current = renamed(current, binder, binder + "'" + std::to_string(++renamings));
    };
    for (const auto& part : n.parts)
        if (part.form == Form::List)
            for (const auto& binder : part.parts)
                if (binder.form == Form::Binder)
                    avoid(binder.text);
    if (n.form == Form::Arm && n.parts.size() == 2)
        avoid(n[0].text);
    if (branch)
        avoid(n[0][1].text);
    std::vector<Node> parts;
    parts.reserve(current.parts.size());
    for (std::size_t i = 0; i < current.parts.size(); ++i)
        parts.push_back(i == label(current) ? current.parts[i] : unfolded(current.parts[i], name, value, renamings));
    auto out = rebuilt(current, std::move(parts));
    if (current.text != name)
        return out;
    if (current.form == Form::Member) {
        Node member{Form::Member, "", current.line};
        member.offset = current.offset;
        member.add(value);
        for (auto& part : out.parts)
            member.add(std::move(part));
        return member;
    }
    if (current.form != Form::Apply)
        return out;
    if (value.form == Form::Name) {
        out.text = value.text;
        return out;
    }
    check(value.form == Form::Lambda && value.parts.size() == 2 && out.parts.size() == 1 &&
              value[0].parts.size() == out[0].parts.size(),
          n, "the definition '" + name + "' is applied to arguments that it does not take");
    auto body = value[1];
    std::vector<std::string> formals;
    for (const auto& binder : value[0].parts) {
        formals.push_back(binder.text + "'" + std::to_string(++renamings));
        body = renamed(body, binder.text, formals.back());
    }
    for (std::size_t i = 0; i < formals.size(); ++i)
        body = unfolded(body, formals[i], out[0][i], renamings);
    return body;
}

namespace {
// SCHEMA-077. The reader's form of a guarded read holds the condition of the
// read where the written form names what states it. Stated again, the read
// names the case of a choice around it, else the named fact in scope, else
// the guard around it, that states exactly that condition. A choice around a
// read is written as the branch that binds its case.
struct Restated {
    const N& facts;
    const std::vector<Premise>& premises;
    std::vector<N> cases{};
    // SCHEMA-076. The conjuncts of the guards in scope, as the reader lists them.
    std::vector<N> guards{};
    bool complete{true};

    void enter(const N& guard) {
        if (guard.tag == "and" && !guard.slot && guard.parts.size() == 2) {
            enter(guard.parts[0]);
            enter(guard.parts[1]);
        } else if (guards.size() < 32)
            guards.push_back(guard);
    }

    // The body of a collection term is guarded by the condition of its
    // `within` as a consequent is by its antecedent (COLLTERM-001).
    bool apply(N& n) {
        if (!n.slot && n.parts.size() == 2 &&
            (n.tag == "imp" || n.tag == "within" || n.tag == "and" || n.tag == "or")) {
            const auto& first = n.parts[0];
            const bool negation =
                first.tag == "imp" && !first.slot && first.parts.size() == 2 && first.parts[1] == N{"bottom"};
            const N guard = n.tag != "or" ? first : negation ? first.parts[0] : N{"imp", 0, {first, N{"bottom"}}};
            const bool before = apply(n.parts[0]);
            const auto outer = guards.size();
            enter(guard);
            const bool inside = apply(n.parts[1]);
            guards.resize(outer);
            return before || inside;
        }
        if (n.tag == "choice" && !n.slot && n.parts.size() == 3) {
            auto guard = n.parts[0];
            const bool before = apply(n.parts[0]);
            cases.push_back(guard);
            bool inside = apply(n.parts[1]);
            cases.back() = N{"imp", 0, {std::move(guard), N{"bottom"}}};
            inside |= apply(n.parts[2]);
            cases.pop_back();
            if (inside)
                n.tag = "branch";
            return before || inside;
        }
        const bool read = (n.tag == "at" || n.tag == "transport") && n.parts.size() == 3;
        bool found = read;
        for (std::size_t i = 0; i + (read ? 1 : 0) < n.parts.size(); ++i)
            found |= apply(n.parts[i]);
        if (read)
            n.parts[2] = witness(n.parts[2]);
        return found;
    }

    N witness(const N& condition) {
        for (std::size_t i = cases.size(); i-- > 0;)
            if (cases[i] == condition)
                return {"case_witness", i};
        for (std::size_t i = 0; i < facts.parts.size(); ++i)
            if (!premises.at(i).name.empty() && facts.parts[i] == condition)
                return {"witness", i};
        for (std::size_t i = guards.size(); i-- > 0;)
            if (guards[i] == condition)
                return {"guard_witness", i};
        complete = false;
        return condition;
    }
};
} // namespace

const Node& Body::keep(Node n) {
    check(structural(n), n, "unsupported expression in the proof of a mathematical Law");
    written.push_back(std::move(n));
    return written.back();
}

// An expression of the body as written, with each definition in scope in
// place of its name.
Node Body::parsed(const source::ByteSpan& span) {
    auto node = parse_argument(stream.spelling(span));
    detail::check_scope(node, laws.hidden);
    for (const auto& [name, value] : definitions)
        node = unfolded(node, name, value, renamings);
    return node;
}

std::vector<Node> Body::actuals(const std::vector<frontend::ProofArgument>& arguments) {
    std::vector<Node> result;
    result.reserve(arguments.size());
    for (const auto& argument : arguments)
        result.push_back(parsed(argument.span));
    return result;
}

// Identity of two propositions in the scope of a sequent, up to the names
// of their bound variables.
bool Body::same(const Sequent& frame, const Node& a, const Node& b) {
    Encode encoder;
    EncodeHelpers helpers{laws};
    encoder.helpers = &helpers;
    encoder.structures = &laws.structures;
    N context{"context"}, given{"given"}, goal;
    auto scoped = frame;
    scoped.goal = nullptr;
    scoped.established = nullptr;
    encode_sequent(scoped, encoder, context, given, goal);
    const auto first = encoder.expr(a);
    return first == encoder.expr(b);
}

// SCHEMA-077. A sequent, and written terms of its scope, as the reader
// reads them. Propositions are compared and instantiated in this form.
// A type written in that scope is read with them (SCHEMA-078).
artifact::SchemaReading Body::read(const Sequent& frame, const std::vector<Node>& arguments, const Node* sort) {
    Encode encoder;
    EncodeHelpers helpers{laws};
    encoder.helpers = &helpers;
    encoder.structures = &laws.structures;
    N context{"context"}, given{"given"}, goal;
    encode_sequent(frame, encoder, context, given, goal);
    std::vector<N> terms;
    for (const auto& actual : arguments) {
        check(structural(actual), actual, "unsupported mathematical argument");
        terms.push_back(encoder.evidence_term(actual));
    }
    std::vector<N> sorts;
    if (sort)
        sorts.push_back(encoder.type(*sort));
    N statement{"law", 0, {std::move(context), std::move(given), std::move(goal), N{"direct"}}};
    add_definitions(statement, helpers, terms);
    const auto schema = artifact::encode_schema(statement);
    check(!schema.empty() && schema.size() <= laws.available, law, "typed Law reduction limit");
    auto reading = artifact::expanded_schema(schema, laws.claims, std::move(terms), std::move(sorts));
    if (!reading)
        reject(law, reading.error());
    return std::move(*reading);
}

// SCHEMA-074. What the fact at `index` states at the written terms: each
// term takes the place of the fact's leading binder, whose domain is the
// term's type.
N Body::stated(const artifact::SchemaReading& reading, std::size_t index, std::size_t scope) {
    auto result = reading.statement.parts.at(1).parts.at(index);
    for (std::size_t i = 0; i < reading.terms.size(); ++i) {
        check(result.tag == "all" && result.parts.size() == 2, law,
              i == 0 ? "this fact is not universally quantified and takes no arguments"
                     : "more arguments than this fact quantifies");
        check(reading.types.at(i) == result.parts[0], law, "an argument is not of the domain that the fact quantifies");
        auto body = artifact::rebase_schema(result.parts[1], scope, scope, &reading.terms[i]);
        if (!body)
            reject(law, body.error());
        result = std::move(*body);
    }
    return result;
}

// SCHEMA-074. An instance of a fact as the reader reads it where it stands:
// what observes a variable of the fact computes at the term that takes its
// place. Nothing when no fact or guard in scope states the condition of a
// read in it.
std::optional<N> Body::computed(const Sequent& frame, const artifact::SchemaReading& reading, N instance) {
    Restated restated{reading.statement.parts.at(1), frame.premises};
    restated.apply(instance);
    if (!restated.complete)
        return {};
    auto claim = frame;
    claim.goal = nullptr;
    claim.established = &instance;
    return std::move(read(claim, {}).statement.parts.at(2));
}

std::optional<std::size_t> Body::fact(const Sequent& frame, const std::string& name) const {
    const auto found = std::ranges::find_if(frame.premises.rbegin(), frame.premises.rend(),
                                            [&](const Premise& premise) { return premise.name == name; });
    if (found == frame.premises.rend())
        return {};
    return static_cast<std::size_t>(frame.premises.rend() - found) - 1;
}

void Body::unqualified(const std::vector<std::string>& scope) const {
    check(scope.empty(), law, "a qualified name is not evidence in the proof of a mathematical Law");
}

// SCHEMA-077. The proposition that evidence establishes where it is
// written: a fact at its terms, or an earlier Law at its arguments. The
// reader computes it. Nothing is taken from how the evidence is spelled.
N Body::inferred(const Sequent& frame, const std::string& evidence, const std::vector<std::string>& scope,
                 const std::vector<frontend::ProofArgument>& arguments, const std::string& example) {
    unqualified(scope);
    const auto index = fact(frame, evidence);
    if (!index)
        check(laws.cite(stream, law, evidence, obligations), law,
              "incompatible parametric Law application: '" + evidence +
                  "' is neither a fact in scope nor an earlier Law");
    const auto terms = actuals(arguments);
    const auto reading = read(frame, index ? terms : std::vector<Node>{});
    auto result = index ? stated(reading, *index, frame.binders.size())
                        : laws.concluded(law, frame, Application{evidence, &terms});
    Restated restated{reading.statement.parts.at(1), frame.premises};
    restated.apply(result);
    check(restated.complete, law,
          "the proposition that '" + evidence +
              "' establishes reads an element under a condition that no named fact in scope states: write "
              "the proposition, as in '" +
              example + "'");
    return result;
}

void Body::fresh(const Sequent& frame, const std::string& name) {
    const bool bound =
        name == law.text ||
        std::ranges::any_of(frame.binders, [&](const Node* binder) { return binder->text == name; }) ||
        std::ranges::any_of(frame.premises, [&](const Premise& premise) { return premise.name == name; }) ||
        std::ranges::any_of(definitions, [&](const auto& definition) { return definition.first == name; });
    check(!name.empty() && !bound, law, "the name '" + name + "' is already bound in this proof");
}

// SCHEMA-078. Whether the annotation of a `let` writes a type: a type
// former, `bool`, an inductive type, a type parameter in scope or a type
// family in scope at its indices. Any other annotation is a proposition.
// SCHEMA-086. A quotient, or a type former that names one, is refused here.
bool Body::type(const Sequent& frame, const Node& annotation) const {
    if (annotation.form == Form::Type || (annotation.form == Form::Name && typed_quotient(laws, annotation.text))) {
        refuse_quotient_type(laws, annotation);
        return true;
    }
    if (annotation.form != Form::Name && annotation.form != Form::Apply)
        return false;
    const bool applied = annotation.form == Form::Apply;
    if (!applied && (annotation.text == "bool" || laws.inductives.contains(annotation.text)))
        return true;
    const auto binder = std::find_if(frame.binders.rbegin(), frame.binders.rend(),
                                     [&](const Node* candidate) { return candidate->text == annotation.text; });
    return binder != frame.binders.rend() && (**binder)[0].form == Form::Type &&
           (**binder)[0].text == (applied ? "@Family" : "@Type");
}

// SCHEMA-078. `let name : D = init;` names a term of the type written.
// The reader checks the type. Every later statement of the body reads
// the name as the term: no claim, no premise and no binder is added.
void Body::define(const Sequent& frame, const std::string& name, const Node& domain, const Node& value) {
    const auto reading = read(frame, {value}, &domain);
    check(reading.types.at(0) == reading.sorts.at(0), law,
          "the initializer of '" + name + "' is not of the type written");
    definitions.emplace_back(name, value);
}

// SCHEMA-071. A binder of the goal becomes the next binder in scope. A
// premise that binds a variable of the same name names it otherwise.
void Body::introduce(Sequent& frame, const Node& binder, std::vector<N>& steps) {
    fresh(frame, binder.text);
    for (auto& premise : frame.premises)
        if (premise.proposition && mentions(*premise.proposition, binder.text))
            premise.proposition =
                &keep(renamed(*premise.proposition, binder.text, binder.text + "'" + std::to_string(++renamings)));
    frame.binders.push_back(&binder);
    steps.push_back(N{"intro"});
}

// GRAMMAR.md 5.10. The leading quantifiers of the goal are introduced
// before a statement that works on what they quantify.
void Body::open(Sequent& frame, std::vector<N>& steps) {
    while (frame.goal->form == Form::Forall) {
        for (const auto& binder : (*frame.goal)[0].parts)
            introduce(frame, binder, steps);
        frame.goal = &(*frame.goal)[1];
    }
}

// PROOF-008. The antecedent of the goal and what remains after it.
std::optional<std::pair<const Node*, const Node*>> Body::antecedent(const Node& goal) {
    if (goal.form == Form::Binary && goal.text == "==>")
        return std::pair{&goal[0], &goal[1]};
    const bool negation = goal.form == Form::Unary && goal.text == "!";
    if (!negation && (goal.form != Form::Binary || goal.text != "!="))
        return {};
    const auto& absurd = keep(Node{Form::Name, "false", goal.line});
    if (negation)
        return std::pair{&goal[0], &absurd};
    Node equation{Form::Binary, "==", goal.line};
    equation.add(goal[0]);
    equation.add(goal[1]);
    return std::pair{&keep(std::move(equation)), &absurd};
}

// PROOF-012, SCHEMA-073. Evidence is a fact in scope, at written terms, or
// an earlier Law at written arguments. Nothing is returned when the
// evidence states another proposition than the goal. A fact stated at a
// variable that the goal still quantifies is read after the introduction.
std::optional<std::size_t> Body::close(const Sequent& frame, const std::string& name,
                                       const std::vector<std::string>& scope, const std::vector<Node>& arguments,
                                       const source::SourceRange& range, bool attempt) {
    unqualified(scope);
    if (const auto index = fact(frame, name)) {
        if (attempt)
            return {};
        const auto reading = read(frame, arguments);
        // PROOF-016. The number of antecedents before the goal in what the
        // fact states. A conclusion behind antecedents is used only where
        // the claim that follows establishes each of them.
        const auto before = [&](N conclusion) -> std::optional<std::size_t> {
            std::size_t count = 0;
            while (conclusion != reading.statement.parts.at(2)) {
                if (conclusion.tag != "imp" || conclusion.parts.size() != 2)
                    return {};
                auto rest = std::move(conclusion.parts[1]);
                conclusion = std::move(rest);
                ++count;
            }
            return count;
        };
        auto whole = stated(reading, *index, frame.binders.size());
        auto antecedents = before(whole);
        if (!antecedents && !arguments.empty())
            if (auto instance = computed(frame, reading, whole))
                antecedents = before(std::move(*instance));
        if (!antecedents)
            return {};
        if (arguments.empty() && *antecedents != 0)
            return laws.emit(law, frame, nullptr, false, range, obligations);
        // SCHEMA-091. The automation instantiates a fact only at the terms
        // it collects; otherwise the reader's `instance` edge states it. A
        // claim that the scalar reading leaves to the kernel is proven here,
        // so that the edge is taken where that proof is not found either.
        const Attempt direct{laws, obligations};
        try {
            const auto position = laws.emit(law, frame, nullptr, false, range, obligations);
            settle(direct.owed);
            return position;
        } catch (const ProofFailure&) {
            direct.undo();
            // SCHEMA-073. A fact without terms is the goal itself: one of the
            // premises, whatever a reading keeps of either.
            if (arguments.empty()) {
                const TypedLaws::Terminal edge{"assumption"};
                return laws.conclude(law, frame, {}, range, obligations, &edge);
            }
            // SCHEMA-077. The claim reads the instance again: each read
            // names its witness, as the reader resolves it.
            Restated restated{reading.statement.parts.at(1), frame.premises};
            restated.apply(whole);
            if (!restated.complete)
                throw ProofFailure("typed Law is not proven");
            return instantiated(frame, *index, arguments, std::move(whole), *antecedents == 0, range);
        }
    }
    check(laws.cite(stream, law, name, obligations), law,
          "incompatible parametric Law application: '" + name + "' is neither a fact in scope nor an earlier Law");
    const Application application{name, &arguments};
    return laws.emit(law, frame, &application, attempt, range, obligations);
}

std::size_t Body::instantiated(const Sequent& frame, std::size_t index, const std::vector<Node>& terms, N whole,
                               bool exact, const source::SourceRange& range) {
    established.push_back(std::move(whole));
    auto claim = frame;
    claim.goal = nullptr;
    claim.established = &established.back();
    const TypedLaws::Terminal edge{"instance", index, terms};
    const auto position = laws.conclude(law, claim, {}, range, obligations, &edge);
    if (exact) {
        // SCHEMA-086. The claim of a computed instance about quotient values
        // is stated over their carriers. A goal that the source writes is
        // claimed as written, with the quotients that its Law declares.
        const bool over_quotient = std::ranges::any_of(
            frame.binders, [&](const Node* binder) { return typed_quotient(laws, (*binder)[0].text); });
        return frame.goal && over_quotient ? laws.conclude(law, frame, {lemma(position)}, range, obligations)
                                           : position;
    }
    auto inner = frame;
    inner.premises.push_back({{}, nullptr, &established.back(), frame.binders.size()});
    const auto last = proven(inner, range);
    return laws.conclude(law, frame, {lemma(position), lemma(last)}, range, obligations);
}

// SCHEMA-092. The conclusion of an earlier Law as written, its value
// parameters replaced by the arguments, all at once. Nothing when a type
// parameter would have to be read in it: the reader alone infers those.
std::optional<Node> Body::concluding(const std::string& name, const std::vector<Node>& arguments) {
    const auto found = laws.written.find(name);
    if (found == laws.written.end())
        return {};
    const Node& earlier = *found->second;
    std::vector<const Node*> values;
    for (const auto& binder : earlier[0].parts) {
        if (binder[0].form == Form::Type && (binder[0].text == "@Type" || binder[0].text == "@Family")) {
            if (uses(earlier[2], binder.text))
                return {};
        } else
            values.push_back(&binder);
    }
    if (values.size() != arguments.size())
        return {};
    auto result = earlier[2];
    std::vector<std::string> holes;
    for (const auto* value : values) {
        holes.push_back(value->text + "'" + std::to_string(++renamings));
        result = renamed(result, value->text, holes.back());
    }
    for (std::size_t i = 0; i < values.size(); ++i)
        result = unfolded(result, holes[i], arguments[i], renamings);
    return result;
}

// SCHEMA-092. The written form of what evidence establishes: a fact
// written or recorded so, at its terms, or an earlier Law at its arguments.
std::optional<Node> Body::spelled(const Sequent& frame, const std::string& evidence, const std::vector<Node>& terms) {
    const auto index = fact(frame, evidence);
    if (!index)
        return concluding(evidence, terms);
    const auto& premise = frame.premises.at(*index);
    const Node* proposition = premise.proposition;
    if (!proposition && premise.established && readable.contains(premise.established))
        proposition = readable.at(premise.established);
    if (!proposition)
        return {};
    auto result = *proposition;
    for (const auto& term : terms) {
        if (result.form != Form::Forall)
            return {};
        auto binders = result[0].parts;
        const auto variable = binders.front().text;
        binders.erase(binders.begin());
        auto rest = binders.empty() ? result[1] : rebuilt(result, {rebuilt(result[0], std::move(binders)), result[1]});
        result = unfolded(rest, variable, term, renamings);
    }
    return result;
}

// Whether a written term mentions a variable that the goal still quantifies.
bool Body::reaches(const Node& goal, const std::vector<Node>& terms) {
    for (const auto* inner = &goal; inner->form == Form::Forall; inner = &(*inner)[1])
        for (const auto& binder : (*inner)[0].parts)
            if (std::ranges::any_of(terms, [&](const Node& term) { return uses(term, binder.text); }))
                return true;
    return false;
}

N Body::lemma(std::size_t position) const {
    return N{"lemma", position, {N{"d" + laws.claims.at(position).identity}}};
}

std::size_t Body::proven(const Sequent& claim, const source::SourceRange& part) {
    const auto budget = laws.available;
    try {
        const auto position = laws.emit(law, claim, nullptr, false, part, obligations);
        if (!position)
            reject(law, "typed Law is not proven");
        return *position;
    } catch (const ProofFailure&) {
        // SCHEMA-097. The failed reading left no claim. The claim is refused
        // by the reason of that reading, and with what that reading spent,
        // unless a selection of its facts proves it.
        const auto spent = laws.available;
        laws.available = budget;
        if (const auto position = selected(claim, part))
            return *position;
        laws.available = spent;
        throw;
    }
}

// SCHEMA-070. The claim of a body is the declared sequent. A body of one
// closing statement is that statement's claim.
std::size_t Body::finish(const Sequent& declared, std::vector<N> steps, std::size_t last,
                         const source::SourceRange& range) {
    if (steps.empty()) {
        obligations.at(last).range = range;
        return last;
    }
    steps.push_back(lemma(last));
    return laws.conclude(law, declared, std::move(steps), range, obligations);
}

std::size_t Body::run(const Sequent& declared, Statements statements, const source::SourceRange& range) {
    return proceed(declared, declared, {}, statements, range);
}

std::size_t Body::proceed(const Sequent& declared, Sequent frame, std::vector<N> steps, Statements statements,
                          const source::SourceRange& range, Definitions names) {
    // A definition of this body is out of scope after it.
    struct Scope {
        std::vector<std::pair<std::string, Node>>& definitions;
        std::size_t mark;
        ~Scope() {
            definitions.erase(definitions.begin() + static_cast<std::ptrdiff_t>(mark), definitions.end());
        }
    } scope{definitions, definitions.size()};
    std::ranges::move(names, std::back_inserter(definitions));
    for (std::size_t at = 0; at < statements.size(); ++at) {
        const auto& statement = statements[at];
        location = statement.location;
        const source::SourceRange part{statement.location, statement.span};
        const bool last = at + 1 == statements.size();
        switch (statement.kind) {
            case Kind::Let: {
                const bool proved = statement.body_span.length != 0;
                std::optional<Node> annotation;
                if (statement.proposition.length != 0) {
                    annotation = parsed(statement.proposition);
                    if (reaches(*frame.goal, {*annotation}))
                        open(frame, steps);
                }
                if (annotation && type(frame, *annotation)) {
                    // SCHEMA-078. The annotation writes a type: the
                    // binding names a term, and no proof.
                    check(!proved, law,
                          "a body proves a proposition, and '" + statement.reference + "' is declared of a type");
                    const auto value = parsed(statement.value);
                    if (reaches(*frame.goal, {value}))
                        open(frame, steps);
                    fresh(frame, statement.reference);
                    define(frame, statement.reference, *annotation, value);
                    break;
                }
                open(frame, steps);
                fresh(frame, statement.reference);
                auto goal = frame;
                Premise bound{statement.reference};
                if (!annotation) {
                    // SCHEMA-077. No proposition is written: the binding
                    // states what its evidence establishes.
                    check(!proved, law,
                          "a binding proved by a body states the proposition it proves: write 'let " +
                              statement.reference + " : P = { ... }'");
                    check(!statement.evidence.empty(), law,
                          "the evidence of '" + statement.reference + "' is a fact in scope or an earlier Law");
                    established.push_back(
                        inferred(frame, statement.evidence, statement.evidence_scope, statement.arguments,
                                 "let " + statement.reference + " : P = " + statement.evidence + ";"));
                    goal.goal = nullptr;
                    goal.established = bound.established = &established.back();
                    bound.scope = frame.binders.size();
                    // SCHEMA-092. Only read where a statement takes it apart.
                    if (auto form = spelled(frame, statement.evidence, actuals(statement.arguments));
                        form && structural(*form))
                        readable.emplace(&established.back(), &keep(std::move(*form)));
                } else {
                    check(proved || !statement.evidence.empty(), law,
                          "the evidence of '" + statement.reference + "' is a fact in scope or an earlier Law");
                    goal.goal = bound.proposition = &keep(std::move(*annotation));
                }
                std::optional<std::size_t> position;
                if (proved)
                    position = run(goal, statement.body, part);
                else
                    position = close(goal, statement.evidence, statement.evidence_scope, actuals(statement.arguments),
                                     part, false);
                location = statement.location;
                if (!position)
                    reject(law, "the evidence of '" + statement.reference + "' states another proposition");
                steps.push_back(lemma(*position));
                frame.premises.push_back(std::move(bound));
                break;
            }
            case Kind::Assume: {
                open(frame, steps);
                fresh(frame, statement.reference);
                const auto& stated = keep(parsed(statement.proposition));
                const auto split = antecedent(*frame.goal);
                if (split && same(frame, stated, *split->first)) {
                    steps.push_back(N{"intro"});
                    frame.premises.push_back({statement.reference, split->first});
                    frame.goal = split->second;
                    break;
                }
                const auto premise = std::ranges::find_if(frame.premises, [&](const Premise& candidate) {
                    return candidate.name.empty() && candidate.proposition &&
                           same(frame, stated, *candidate.proposition);
                });
                // PROOF-010.
                check(premise != frame.premises.end(), law,
                      "assume names neither an unnamed premise nor the antecedent of the goal");
                premise->name = statement.reference;
                break;
            }
            case Kind::Exact:
            case Kind::Apply: {
                check(last, law, "a statement follows the one that closes the goal");
                // PROOF-016. An applied Law owes its premises here: they are
                // established from the facts in scope, or the proof is refused.
                // The goal is closed as written unless the evidence is
                // stated at a variable that the goal quantifies.
                const auto arguments = actuals(statement.arguments);
                const bool inside = reaches(*frame.goal, arguments);
                auto position = close(frame, statement.reference, statement.evidence_scope, arguments, part, inside);
                if (!position && inside) {
                    open(frame, steps);
                    position = close(frame, statement.reference, statement.evidence_scope, arguments, part, false);
                }
                if (!position)
                    reject(law, "the evidence states another proposition than the goal");
                return finish(declared, std::move(steps), *position, range);
            }
            case Kind::Reflexivity: {
                check(last, law, "a statement follows the one that closes the goal");
                open(frame, steps);
                const auto position = proven(frame, part);
                const auto& goal = laws.claims.at(position).statement.parts.at(2);
                check((goal.tag == "eq" || goal.tag == "heq") && goal.parts.at(0) == goal.parts.at(1), law,
                      "refl needs an equality whose sides are definitionally equal");
                return finish(declared, std::move(steps), position, range);
            }
            case Kind::Contradiction:
                check(last, law, "a statement follows the one that closes the goal");
                return contradiction(declared, frame, steps, statement, part, range);
            case Kind::Rewrite:
                return rewrite(declared, frame, steps, statement, statements.subspan(at + 1), part, range);
            case Kind::Cases:
                check(last, law, "a statement follows the one that closes the goal");
                return split(declared, frame, steps, statement, part, range);
            case Kind::Decompose:
                check(last, law, "a statement follows the one that closes the goal");
                return decompose(declared, frame, steps, statement, part, range);
            case Kind::Induction:
                check(last, law, "a statement follows the one that closes the goal");
                return induction(declared, frame, steps, statement, part, range);
            default:
                reject(law, "'" + frontend::describe(statement.kind) +
                                "' is not available in the proof of a mathematical Law");
        }
    }
    // SCHEMA-075. What a body leaves open goes to the automation, as the
    // whole statement of a Law without a body does. A failure is the body's,
    // not its last statement's: every statement before was accepted.
    location = range.begin;
    try {
        const auto position = proven(frame, range);
        return finish(declared, std::move(steps), position, range);
    } catch (const ProofFailure& failure) {
        if (statements.empty())
            throw;
        throw ProofFailure(std::string(failure.what()) + " for the goal that the body leaves open");
    }
}
} // namespace proof

artifact::SchemaNode stated_beside(const artifact::SchemaNode& facts, const std::vector<Premise>& premises,
                                   artifact::SchemaNode proposition) {
    proof::Restated{facts, premises}.apply(proposition);
    return proposition;
}

std::size_t TypedLaws::prove(const frontend::TokenStream& stream, const Node& law, const Sequent& sequent,
                             const std::vector<frontend::ProofStatement>& statements, source::SourceLocation& location,
                             const source::SourceRange& range, std::vector<obligations::Obligation>& obligations) {
    const auto declared = location;
    const auto position = proof::Body{*this, stream, law, location, obligations}.run(sequent, statements, range);
    location = declared;
    return position;
}

// SCHEMA-007, SCHEMA-090. A statement that needs the cases of a binder gets
// them whatever else it contains. The reader splits a binder of an
// enumeration or of `bool` itself, and a match on a binder of an inductive
// type is first read structurally so that it gets that split. Where that
// fails, the cases are proof arms, each closed by the automation under its
// case: one per constructor of an enumeration, and for a chain inductive
// type the arms of `induction v;`, whose successor arm need not use its
// hypothesis and whose facts are instantiated at the predecessor. Each
// further attempt is made only where the one before failed, and an attempt
// that fails leaves no claim behind. The scalar reading of such a match as
// an opaque value comes last.
std::size_t TypedLaws::automatic(const frontend::TokenStream& stream, const Node& law, const Sequent& sequent,
                                 source::SourceLocation& location, const source::SourceRange& range,
                                 std::vector<obligations::Obligation>& obligations) {
    const auto declared = location;
    const Attempt attempt{*this, obligations};
    const auto restore = [&] {
        location = declared;
        attempt.undo();
    };
    const auto direct = [&](bool scalar) {
        scalar_matches = scalar;
        opaque_matches = false;
        try {
            const auto position = emit(law, sequent, nullptr, false, range, obligations);
            scalar_matches = true;
            detail::check(position.has_value(), law, "typed Law is not proven");
            return *position;
        } catch (...) {
            scalar_matches = true;
            throw;
        }
    };
    std::exception_ptr failure;
    bool opaque = false;
    try {
        return direct(false);
    } catch (const ProofFailure&) {
        failure = std::current_exception();
        opaque = opaque_matches;
        restore();
    } catch (const Error&) {
        if (!opaque_matches)
            throw;
        opaque = true;
        restore();
    }
    for (std::size_t i = 0; i < sequent.parameters; ++i) {
        const auto& type = (*sequent.binders[i])[0];
        if (type.form != Form::Name || !inductives.contains(type.text))
            continue;
        // No keyword is written: Body::induction also takes an enumeration.
        frontend::ProofStatement statement;
        statement.kind = frontend::ProofStatementKind::Induction;
        statement.reference = sequent.binders[i]->text;
        statement.location = declared;
        try {
            return prove(stream, law, sequent, {statement}, location, range, obligations);
        } catch (const ProofFailure&) {
            restore();
        } catch (const Error&) {
            restore();
        }
    }
    // SCHEMA-095. Then the cases of a Boolean term that is no binder: the
    // statement generalized over the term gets the cases of a `bool` binder,
    // and the Law is its instance at the term.
    try {
        const auto position = proof::Body{*this, stream, law, location, obligations}.generalize(sequent, range, 1);
        location = declared;
        return position;
    } catch (const ProofFailure&) {
        restore();
    } catch (const Error&) {
        restore();
    }
    std::optional<std::size_t> spent;
    if (opaque) {
        try {
            return direct(true);
        } catch (const ProofFailure&) {
            failure = std::current_exception();
            spent = available;
            restore();
        }
    }
    // SCHEMA-097. Last, the claim over a selection of the facts. A Law that
    // this does not prove either is refused as before: by the failure of its
    // last reading, and with what that reading spent.
    const auto position = proof::Body{*this, stream, law, location, obligations}.selected(sequent, range);
    location = declared;
    if (position)
        return *position;
    if (spent)
        available = *spent;
    std::rethrow_exception(failure);
}
} // namespace cppl::driver::math

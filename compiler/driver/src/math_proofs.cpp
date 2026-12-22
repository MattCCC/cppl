// SPEC: SCHEMA-070 to SCHEMA-075, PROOF-006 to PROOF-015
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
#include "math_schema.hpp"
#include "math_typed.hpp"

#include <algorithm>
#include <cstddef>
#include <deque>
#include <map>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace cppl::driver::math {
namespace {
using N = artifact::SchemaNode;
using Kind = frontend::ProofStatementKind;
using detail::check;
using detail::reject;

Node rebuilt(const Node& n, std::vector<Node> parts) {
    Node out{n.form, n.text, n.line};
    for (auto& part : parts)
        out.add(std::move(part));
    return out;
}

// Every occurrence of a name bound inside a premise. A field label after a
// dictionary and the constructor of a match arm are not variables.
Node renamed(const Node& n, const std::string& from, const std::string& to) {
    std::vector<Node> parts;
    for (std::size_t i = 0; i < n.parts.size(); ++i)
        parts.push_back(n.form == Form::Member && i == 0 ? n.parts[i] : renamed(n.parts[i], from, to));
    auto out = rebuilt(n, std::move(parts));
    const bool variable =
        n.form == Form::Name || n.form == Form::Apply || n.form == Form::Member || n.form == Form::Binder;
    if (variable && n.text == from)
        out.text = to;
    return out;
}

bool mentions(const Node& n, const std::string& name) {
    return n.text == name || std::ranges::any_of(n.parts, [&](const Node& part) { return mentions(part, name); });
}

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
    for (std::size_t i = n.form == Form::Member ? 1 : 0; i < n.parts.size(); ++i)
        if (uses(n.parts[i], name))
            return true;
    return false;
}

// SCHEMA-074. Replace the leading binders of a fact by written terms. No
// binder inside a premise carries the name of a binder in scope, so no term
// is captured.
Node substituted(const Node& n, const std::map<std::string, Node>& values) {
    const auto found = values.find(n.text);
    if (n.form == Form::Name && found != values.end())
        return found->second;
    std::vector<Node> parts;
    for (std::size_t i = 0; i < n.parts.size(); ++i)
        parts.push_back(n.form == Form::Member && i == 0 ? n.parts[i] : substituted(n.parts[i], values));
    auto out = rebuilt(n, std::move(parts));
    if ((n.form == Form::Apply || n.form == Form::Member) && found != values.end()) {
        check(found->second.form == Form::Name, n, "a function or dictionary of a fact is instantiated by a name");
        out.text = found->second.text;
    }
    return out;
}

struct Body {
    TypedLaws& laws;
    const frontend::TokenStream& stream;
    const Node& law;
    source::SourceLocation& location;
    std::vector<obligations::Obligation>& obligations;
    // Propositions the body states. Claims only hold their typed form.
    std::deque<Node> written{};
    std::size_t renamings{};

    const Node& keep(Node n) {
        check(structural(n), n, "unsupported expression in the proof of a mathematical Law");
        written.push_back(std::move(n));
        return written.back();
    }

    // Identity of two propositions in the scope of a sequent, up to the names
    // of their bound variables.
    bool same(const Sequent& frame, const Node& a, const Node& b) {
        Encode encoder;
        EncodeHelpers helpers{laws};
        encoder.helpers = &helpers;
        encoder.structures = &laws.structures;
        N context{"context"}, given{"given"}, first;
        auto scoped = frame;
        scoped.goal = &a;
        encode_sequent(scoped, encoder, context, given, first);
        return first == encoder.expr(b);
    }

    void fresh(const Sequent& frame, const std::string& name) {
        const bool bound =
            name == law.text ||
            std::ranges::any_of(frame.binders, [&](const Node* binder) { return binder->text == name; }) ||
            std::ranges::any_of(frame.premises, [&](const Premise& premise) { return premise.name == name; });
        check(!name.empty() && !bound, law, "the name '" + name + "' is already bound in this proof");
    }

    // GRAMMAR.md 5.10. The leading quantifiers of the goal are introduced
    // before a statement that works on what they quantify.
    void open(Sequent& frame, std::vector<N>& steps) {
        while (frame.goal->form == Form::Forall) {
            for (const auto& binder : (*frame.goal)[0].parts) {
                fresh(frame, binder.text);
                for (auto& premise : frame.premises)
                    if (mentions(*premise.proposition, binder.text))
                        premise.proposition = &keep(renamed(*premise.proposition, binder.text,
                                                            binder.text + "'" + std::to_string(++renamings)));
                frame.binders.push_back(&binder);
                steps.push_back(N{"intro"});
            }
            frame.goal = &(*frame.goal)[1];
        }
    }

    // PROOF-008. The antecedent of the goal and what remains after it.
    std::optional<std::pair<const Node*, const Node*>> antecedent(const Node& goal) {
        if (goal.form == Form::Binary && (goal.text == "==>" || goal.text == "->"))
            return std::pair{&goal[0], &goal[1]};
        const bool negation = goal.form == Form::Unary && goal.text == "!";
        if (!negation && !(goal.form == Form::Binary && goal.text == "!="))
            return {};
        const auto& absurd = keep(Node{Form::Name, "false", goal.line});
        if (negation)
            return std::pair{&goal[0], &absurd};
        Node equation{Form::Binary, "==", goal.line};
        equation.add(goal[0]);
        equation.add(goal[1]);
        return std::pair{&keep(std::move(equation)), &absurd};
    }

    const Node& instance(const Node& fact, const std::vector<frontend::ProofArgument>& arguments) {
        check(fact.form == Form::Forall, law, "this fact is not universally quantified and takes no arguments");
        const auto& binders = fact[0].parts;
        check(arguments.size() <= binders.size(), law, "more arguments than this fact quantifies");
        std::map<std::string, Node> values;
        for (std::size_t i = 0; i < arguments.size(); ++i) {
            auto actual = parse_argument(stream.spelling(arguments[i].span));
            check(structural(actual), actual, "unsupported mathematical argument");
            values.emplace(binders[i].text, std::move(actual));
        }
        auto body = substituted(fact[1], values);
        if (arguments.size() == binders.size())
            return keep(std::move(body));
        Node rest{Form::List, fact[0].text, fact[0].line};
        for (std::size_t i = arguments.size(); i < binders.size(); ++i)
            rest.add(substituted(binders[i], values));
        Node quantified{Form::Forall, fact.text, fact.line};
        quantified.add(std::move(rest));
        quantified.add(std::move(body));
        return keep(std::move(quantified));
    }

    // PROOF-012, SCHEMA-073. Evidence is a fact in scope, at written terms, or
    // an earlier Law at written arguments. Nothing is returned when the
    // evidence states another proposition than the goal.
    std::optional<std::size_t> close(const Sequent& frame, const std::string& name,
                                     const std::vector<std::string>& scope,
                                     const std::vector<frontend::ProofArgument>& arguments,
                                     const source::SourceRange& range, bool attempt) {
        check(scope.empty(), law, "a qualified name is not evidence in the proof of a mathematical Law");
        const auto fact = std::ranges::find_if(frame.premises.rbegin(), frame.premises.rend(),
                                               [&](const Premise& premise) { return premise.name == name; });
        if (fact != frame.premises.rend()) {
            const auto* stated = arguments.empty() ? fact->proposition : &instance(*fact->proposition, arguments);
            // PROOF-016. A conclusion behind antecedents is used only where
            // the claim that follows establishes each of them.
            while (!same(frame, *stated, *frame.goal)) {
                const auto split = antecedent(*stated);
                if (!split)
                    return {};
                stated = split->second;
            }
            return laws.emit(stream, law, frame, nullptr, false, range, obligations);
        }
        check(laws.positions.contains(name), law,
              "incompatible parametric Law application: '" + name + "' is neither a fact in scope nor an earlier Law");
        const Application application{name, &arguments};
        return laws.emit(stream, law, frame, &application, attempt, range, obligations);
    }

    bool reaches(const Node& goal, const std::vector<frontend::ProofArgument>& arguments) const {
        std::vector<Node> actuals;
        for (const auto& argument : arguments)
            actuals.push_back(parse_argument(stream.spelling(argument.span)));
        for (const auto* inner = &goal; inner->form == Form::Forall; inner = &(*inner)[1])
            for (const auto& binder : (*inner)[0].parts)
                if (std::ranges::any_of(actuals, [&](const Node& actual) { return uses(actual, binder.text); }))
                    return true;
        return false;
    }

    N lemma(std::size_t position) const {
        return N{"lemma", position, {N{"d" + laws.claims.at(position).identity}}};
    }

    // SCHEMA-070. The claim of a body is the declared sequent. A body of one
    // closing statement is that statement's claim.
    std::size_t finish(const Sequent& declared, std::vector<N> steps, std::size_t last,
                       const source::SourceRange& range) {
        if (steps.empty()) {
            obligations.at(last).range = range;
            return last;
        }
        steps.push_back(lemma(last));
        return laws.conclude(law, declared, std::move(steps), range, obligations);
    }

    std::size_t run(const Sequent& declared, const std::vector<frontend::ProofStatement>& statements,
                    const source::SourceRange& range) {
        auto frame = declared;
        std::vector<N> steps;
        for (const auto& statement : statements) {
            location = statement.location;
            const source::SourceRange part{statement.location, statement.span};
            const bool last = &statement == &statements.back();
            switch (statement.kind) {
                case Kind::Let: {
                    open(frame, steps);
                    fresh(frame, statement.reference);
                    const auto& stated = keep(parse_argument(stream.spelling(statement.proposition)));
                    auto goal = frame;
                    goal.goal = &stated;
                    std::optional<std::size_t> position;
                    if (statement.evidence.empty())
                        position = run(goal, statement.body, part);
                    else
                        position =
                            close(goal, statement.evidence, statement.evidence_scope, statement.arguments, part, false);
                    location = statement.location;
                    check(position.has_value(), law,
                          "the evidence of '" + statement.reference + "' states another proposition");
                    steps.push_back(lemma(*position));
                    frame.premises.push_back({statement.reference, &stated});
                    break;
                }
                case Kind::Assume: {
                    open(frame, steps);
                    fresh(frame, statement.reference);
                    const auto& stated = keep(parse_argument(stream.spelling(statement.proposition)));
                    const auto split = antecedent(*frame.goal);
                    if (split && same(frame, stated, *split->first)) {
                        steps.push_back(N{"intro"});
                        frame.premises.push_back({statement.reference, split->first});
                        frame.goal = split->second;
                        break;
                    }
                    const auto premise = std::ranges::find_if(frame.premises, [&](const Premise& candidate) {
                        return candidate.name.empty() && same(frame, stated, *candidate.proposition);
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
                    const bool inside = reaches(*frame.goal, statement.arguments);
                    auto position =
                        close(frame, statement.reference, statement.evidence_scope, statement.arguments, part, inside);
                    if (!position && inside) {
                        open(frame, steps);
                        position = close(frame, statement.reference, statement.evidence_scope, statement.arguments,
                                         part, false);
                    }
                    check(position.has_value(), law, "the evidence states another proposition than the goal");
                    return finish(declared, std::move(steps), *position, range);
                }
                case Kind::Reflexivity: {
                    check(last, law, "a statement follows the one that closes the goal");
                    open(frame, steps);
                    const auto position = laws.emit(stream, law, frame, nullptr, false, part, obligations).value();
                    const auto& goal = laws.claims.at(position).statement.parts.at(2);
                    check((goal.tag == "eq" || goal.tag == "heq") && goal.parts.at(0) == goal.parts.at(1), law,
                          "refl needs an equality whose sides are definitionally equal");
                    return finish(declared, std::move(steps), position, range);
                }
                default:
                    reject(law, "'" + frontend::describe(statement.kind) +
                                    "' is not available in the proof of a mathematical Law");
            }
        }
        // SCHEMA-075. What a body leaves open goes to the automation, as the
        // whole statement of a Law without a body does.
        const auto position = laws.emit(stream, law, frame, nullptr, false, range, obligations).value();
        return finish(declared, std::move(steps), position, range);
    }
};
} // namespace

std::size_t TypedLaws::prove(const frontend::TokenStream& stream, const Node& law, const Sequent& sequent,
                             const std::vector<frontend::ProofStatement>& statements, source::SourceLocation& location,
                             const source::SourceRange& range, std::vector<obligations::Obligation>& obligations) {
    const auto declared = location;
    const auto position = Body{*this, stream, law, location, obligations}.run(sequent, statements, range);
    location = declared;
    return position;
}
} // namespace cppl::driver::math

// SPEC: SCHEMA-079 to SCHEMA-084, SCHEMA-095, PROOF-011, PROOF-016, CASE-004, CASE-006, CASE-013
// The statements of a mathematical Law body that close a goal through claims
// over the sequents they open: `contradiction`, `rewrite`, `cases` and
// `decompose`, and the cases of a Boolean term that a Law without a body
// gets. Each derives its effect from the reader's existing steps
// (introduction, lemma, assumption, instance) and from claims the kernel
// proves; none adds a rule, an assumption or a trusted step.
#include "cppl/artifact/evidence.hpp"
#include "cppl/automation/evidence.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/source/location.hpp"
#include "math_elaboration.hpp"
#include "math_proof_body.hpp"
#include "math_schema.hpp"
#include "math_typed.hpp"

#include <algorithm>
#include <cstddef>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace cppl::driver::math::proof {
namespace {
using detail::check;
using detail::reject;

bool alike(const Node& a, const Node& b) {
    return a.form == b.form && a.text == b.text && std::ranges::equal(a.parts, b.parts, alike);
}

bool binary(const Node& n, const char* operation) {
    return n.form == Form::Binary && n.text == operation;
}

void flatten(const Node& n, const char* operation, std::vector<const Node*>& out) {
    if (!binary(n, operation)) {
        out.push_back(&n);
        return;
    }
    flatten(n[0], operation, out);
    flatten(n[1], operation, out);
}

std::vector<Node> terms(const Node& subject) {
    return subject.form == Form::Apply ? subject[0].parts : std::vector<Node>{};
}

// SCHEMA-080. The goal with every occurrence of `from` replaced by the name
// `hole`. Under a binder of a variable that `from` uses there is none.
Node abstracted(const Node& n, const Node& from, const std::string& hole, std::size_t& count) {
    if (alike(n, from)) {
        ++count;
        Node name{Form::Name, hole, n.line};
        name.offset = n.offset;
        return name;
    }
    for (const auto& part : n.parts)
        if (part.form == Form::List && std::ranges::any_of(part.parts, [&](const Node& binder) {
                return binder.form == Form::Binder && uses(from, binder.text);
            }))
            return n;
    if (n.form == Form::Arm && n.parts.size() == 2 && uses(from, n[0].text))
        return n;
    std::vector<Node> parts;
    parts.reserve(n.parts.size());
    for (std::size_t i = 0; i < n.parts.size(); ++i)
        parts.push_back(i == label(n) ? n.parts[i] : abstracted(n.parts[i], from, hole, count));
    return rebuilt(n, std::move(parts));
}

bool equation(const Node& n) {
    return binary(n, "==");
}

bool disjunction(const Node& n) {
    return binary(n, "||");
}

bool product(const Node& n) {
    return binary(n, "&&") || n.form == Form::Exists;
}

// SCHEMA-082, SCHEMA-083. One case of a split: its label, the premise its
// arm receives, and for a constructor with a field the term the arm's
// binder names.
struct Alternative {
    std::string label;
    const Node* premise;
    std::optional<Node> field{};
};

// SCHEMA-095. How many distinct terms of a sequent are read for their type,
// and how many Boolean terms among them are tried.
constexpr std::size_t kExamined = 16;
constexpr std::size_t kSubjects = 4;

// SCHEMA-095. The terms of `n` that no binder of `n` encloses, innermost
// first: a call, a read, a member, a choice or a match. A name is a variable
// or a constant and is not listed: the reader splits a `bool` binder itself.
void enclosed(const Node& n, std::vector<const Node*>& out) {
    const bool branch = n.form == Form::Apply && n.text == "branch" && !n.parts.empty() && n[0].parts.size() == 4;
    const bool binds = branch || (n.form == Form::Arm && n.parts.size() == 2) ||
                       std::ranges::any_of(n.parts, [](const Node& part) {
                           return part.form == Form::List && std::ranges::any_of(part.parts, [](const Node& binder) {
                                      return binder.form == Form::Binder;
                                  });
                       });
    if (binds)
        return;
    for (std::size_t i = 0; i < n.parts.size(); ++i)
        if (i != label(n))
            enclosed(n.parts[i], out);
    if (n.form == Form::Apply || n.form == Form::Index || n.form == Form::Member || n.form == Form::Conditional ||
        n.form == Form::Match)
        out.push_back(&n);
}
} // namespace

Node joined(const char* operation, Node left, Node right) {
    Node out{Form::Binary, operation, left.line};
    out.add(std::move(left));
    out.add(std::move(right));
    return out;
}

Node bound(Form form, const char* word, Node binders, Node body) {
    Node out{form, word, body.line};
    out.add(std::move(binders));
    out.add(std::move(body));
    return out;
}

const Node& Body::implication(const Node& premise, const Node& conclusion) {
    return keep(joined("==>", premise, conclusion));
}

// SCHEMA-081. The proposition of the fact at `index` as written, at the
// written terms: each term takes the place of the fact's leading binder.
// Antecedents before the part the statement takes are owed (PROOF-016).
// With terms or antecedents, a claim establishes it where it is used.
const Node& Body::instance(Sequent& frame, std::vector<N>& steps, std::size_t index, const std::vector<Node>& terms,
                           bool (*wanted)(const Node&), const std::string& statement,
                           const source::SourceRange& range) {
    const auto name = frame.premises.at(index).name;
    const auto* proposition = frame.premises.at(index).proposition;
    // SCHEMA-092. A binding that inferred its proposition from a written
    // one has that proposition at its terms as its written form.
    if (const auto* inferred = frame.premises.at(index).established; !proposition && inferred != nullptr)
        if (const auto found = readable.find(inferred); found != readable.end())
            proposition = found->second;
    check(proposition != nullptr, law,
          "'" + statement + "' reads the proposition of '" + name + "' as written, and '" + name +
              "' states an inferred one: write it, as in 'let " + name + " : P = ...;'");
    auto result = *proposition;
    for (const auto& term : terms) {
        check(result.form == Form::Forall, law, "more arguments than '" + name + "' quantifies");
        auto binders = result[0].parts;
        const auto variable = binders.front().text;
        binders.erase(binders.begin());
        auto rest = binders.empty() ? result[1] : rebuilt(result, {rebuilt(result[0], std::move(binders)), result[1]});
        result = unfolded(rest, variable, term, renamings);
    }
    bool owed = false;
    while (!wanted(result) && binary(result, "==>")) {
        auto conclusion = result[1];
        result = std::move(conclusion);
        owed = true;
    }
    if (terms.empty() && !owed)
        return *proposition;
    auto goal = frame;
    goal.goal = &keep(std::move(result));
    const auto position = close(goal, name, {}, terms, range, false);
    if (!position)
        reject(law, "the evidence of '" + name + "' states another proposition");
    steps.push_back(lemma(*position));
    frame.premises.push_back({{}, goal.goal});
    return *goal.goal;
}

// SCHEMA-079. What the evidence establishes joins the premises, a claim
// proves falsity from them, and the goal, whatever it states, follows.
std::size_t Body::contradiction(const Sequent& declared, Sequent& frame, std::vector<N>& steps,
                                const frontend::ProofStatement& statement, const source::SourceRange& part,
                                const source::SourceRange& range) {
    const auto arguments = actuals(statement.arguments);
    if (reaches(*frame.goal, arguments))
        open(frame, steps);
    established.push_back(inferred(frame, statement.reference, statement.evidence_scope, statement.arguments,
                                   "let h : P = " + statement.reference + "; contradiction h;"));
    auto evidence = frame;
    evidence.goal = nullptr;
    evidence.established = &established.back();
    const auto position = close(evidence, statement.reference, statement.evidence_scope, arguments, part, false);
    if (!position)
        reject(law, "the evidence of 'contradiction' states another proposition");
    steps.push_back(lemma(*position));
    frame.premises.push_back({{}, nullptr, &established.back(), frame.binders.size()});
    auto absurd = frame;
    absurd.goal = &keep(Node{Form::Name, "false", law.line});
    steps.push_back(lemma(proven(absurd, part)));
    frame.premises.push_back({{}, absurd.goal});
    return finish(declared, std::move(steps), proven(frame, part), range);
}

// SCHEMA-080. The statements after `rewrite` prove the goal with the
// equation applied left to right; a claim carries that goal back.
std::size_t Body::rewrite(const Sequent& declared, Sequent& frame, std::vector<N>& steps,
                          const frontend::ProofStatement& statement, Statements rest, const source::SourceRange& part,
                          const source::SourceRange& range) {
    unqualified(statement.evidence_scope);
    const auto arguments = actuals(statement.arguments);
    if (reaches(*frame.goal, arguments))
        open(frame, steps);
    const auto index = fact(frame, statement.reference);
    const Node* concluded = nullptr;
    if (!index) {
        // SCHEMA-092. An earlier Law at its arguments: a claim of its
        // conclusion, as written, joins the facts.
        check(laws.positions.contains(statement.reference), law,
              "'rewrite' uses an equation in scope or an earlier Law, and '" + statement.reference + "' is neither");
        const auto conclusion = concluding(statement.reference, arguments);
        if (!conclusion)
            reject(law, "'rewrite " + statement.reference + "' reads the conclusion of '" + statement.reference +
                            "' at its arguments, and that reads a type parameter: bind the equation first, as in " +
                            "'let h : a == b = " + statement.reference + "(...);'");
        auto claim = frame;
        claim.goal = &keep(*conclusion);
        const auto position = close(claim, statement.reference, {}, arguments, part, false);
        if (!position)
            reject(law, "the evidence of '" + statement.reference + "' states another proposition");
        steps.push_back(lemma(*position));
        frame.premises.push_back({{}, claim.goal});
        concluded = claim.goal;
    }
    const auto& stated = index ? instance(frame, steps, *index, arguments, equation, "rewrite", part) : *concluded;
    check(equation(stated), law, "'rewrite " + statement.reference + "' needs an equation, and it states none");
    std::size_t count = 0;
    const auto hole = "'" + std::to_string(++renamings);
    const auto abstract = abstracted(*frame.goal, stated[0], hole, count);
    check(count != 0, law, "the left side of the equation '" + statement.reference + "' does not occur in the goal");
    auto rewritten = frame;
    rewritten.goal = &keep(unfolded(abstract, hole, stated[1], renamings));
    const auto continued = run(rewritten, rest, range);
    location = statement.location;
    steps.push_back(lemma(continued));
    frame.premises.push_back({{}, rewritten.goal});
    return finish(declared, std::move(steps), transport(frame, *rewritten.goal, *frame.goal, part), range);
}

// SCHEMA-080. A claim of `target` where `source` holds, the two differing
// by an equation in scope. Implications, conjunctions, disjunctions and
// universal quantifiers are taken apart first, so that each claim compares
// a proposition with its rewritten form where it holds, never under an
// antecedent.
std::size_t Body::transport(const Sequent& frame, const Node& source, const Node& target,
                            const source::SourceRange& range) {
    const auto proved = [&](const Sequent& at, const Node& goal) {
        auto claim = at;
        claim.goal = &goal;
        return proven(claim, range);
    };
    auto declared = frame;
    declared.goal = &target;
    auto inner = frame;
    std::vector<N> steps;
    const auto add = [&](std::size_t position, const Node& stated) {
        steps.push_back(lemma(position));
        inner.premises.push_back({{}, &stated});
    };
    const auto to = antecedent(target);
    const auto from = antecedent(source);
    const bool both = source.form == target.form && source.text == target.text;
    if (to && from) {
        steps.push_back(N{"intro"});
        inner.premises.push_back({{}, to->first});
        if (!alike(*to->first, *from->first))
            add(transport(inner, *to->first, *from->first, range), *from->first);
        add(proved(inner, *from->second), *from->second);
        if (!alike(*from->second, *to->second))
            add(transport(inner, *from->second, *to->second, range), *to->second);
    } else if (both && binary(target, "&&")) {
        for (std::size_t i = 0; i < 2; ++i)
            add(proved(inner, source[i]), source[i]);
        for (std::size_t i = 0; i < 2; ++i)
            if (!alike(source[i], target[i]))
                add(transport(inner, source[i], target[i], range), target[i]);
        add(proved(inner, target), target);
    } else if (both && binary(target, "||")) {
        for (std::size_t i = 0; i < 2; ++i) {
            auto arm = inner;
            arm.goal = &implication(source[i], target);
            auto opened = arm;
            opened.premises.push_back({{}, &source[i]});
            std::vector<N> cases{N{"intro"}};
            if (!alike(source[i], target[i])) {
                cases.push_back(lemma(transport(opened, source[i], target[i], range)));
                opened.premises.push_back({{}, &target[i]});
            }
            cases.push_back(lemma(proved(opened, target)));
            add(laws.conclude(law, arm, std::move(cases), range, obligations), *arm.goal);
        }
        add(proved(inner, target), target);
    } else if (both && target.form == Form::Forall && source[0].parts.size() == target[0].parts.size()) {
        // Both sides take the same fresh binders, so none is already in scope.
        auto opened = source[1];
        auto every = target;
        for (std::size_t i = 0; i < target[0].parts.size(); ++i) {
            const auto name = target[0][i].text + "'" + std::to_string(++renamings);
            opened = unfolded(opened, source[0][i].text, Node{Form::Name, name, source.line}, renamings);
            every = renamed(every, target[0][i].text, name);
        }
        declared.goal = &keep(std::move(every));
        for (const auto& binder : (*declared.goal)[0].parts)
            introduce(inner, binder, steps);
        const auto& instance = keep(std::move(opened));
        add(proved(inner, instance), instance);
        if (!alike(instance, (*declared.goal)[1]))
            add(transport(inner, instance, (*declared.goal)[1], range), (*declared.goal)[1]);
    } else
        return proved(frame, target);
    return laws.conclude(law, declared, std::move(steps), range, obligations);
}

// SCHEMA-082, SCHEMA-083. Each case is a claim that its premise gives the
// goal; a claim that the cases cover every value closes it.
std::size_t Body::split(const Sequent& declared, Sequent& frame, std::vector<N>& steps,
                        const frontend::ProofStatement& statement, const source::SourceRange& part,
                        const source::SourceRange& range) {
    open(frame, steps);
    const auto subject = parsed(statement.proposition);
    const auto index =
        subject.form == Form::Name || subject.form == Form::Apply ? fact(frame, subject.text) : std::nullopt;
    std::vector<Alternative> alternatives;
    // SCHEMA-083. The exhaustiveness claim of a truth value among the facts.
    std::optional<std::size_t> covering;
    if (index) {
        const auto& whole = instance(frame, steps, *index, terms(subject), disjunction, "cases", part);
        check(disjunction(whole), law,
              "'cases " + statement.reference + "' splits a disjunction, and '" + subject.text + "' states none");
        std::vector<const Node*> disjuncts;
        flatten(whole, "||", disjuncts);
        for (std::size_t i = 0; i < disjuncts.size(); ++i)
            alternatives.push_back({"alternative<" + std::to_string(i) + ">", disjuncts[i]});
    } else if (read(frame, {subject}).types.at(0).tag == "boolean") {
        // SCHEMA-083. A truth value is `true` or `false`.
        Node variable{Form::Name, "value'" + std::to_string(++renamings), subject.line};
        const Node truth{Form::Name, "true", subject.line};
        const Node falsity{Form::Name, "false", subject.line};
        Node binder{Form::Binder, variable.text, subject.line};
        binder.add(Node{Form::Name, "bool", subject.line});
        Node binders{Form::List, "", subject.line};
        binders.add(std::move(binder));
        auto covered = frame;
        covered.goal = &keep(bound(Form::Forall, "forall", std::move(binders),
                                   joined("||", joined("==", variable, truth), joined("==", variable, falsity))));
        steps.push_back(lemma(proven(covered, part)));
        covering = frame.premises.size();
        frame.premises.push_back({{}, covered.goal});
        alternatives.push_back({"true", &keep(joined("==", subject, truth))});
        alternatives.push_back({"false", &keep(joined("==", subject, falsity))});
    } else {
        const auto reading = read(frame, {subject});
        const auto& type = reading.types.at(0);
        const bool inductive = type.tag == "data" && !type.parts.empty() && type.parts[0].tag.starts_with("name_") &&
                               laws.inductives.contains(type.parts[0].tag.substr(5));
        check(inductive, law,
              "'cases' splits a disjunction in scope or a value of an inductive type, and '" + statement.reference +
                  "' is neither");
        const auto& declaration = *laws.inductives.at(type.parts[0].tag.substr(5)).second;
        // The value that constructor `k` builds from the field of `value`,
        // read by a match, which gives `value` itself in every other case.
        const auto built = [&](std::size_t k, const Node& value) {
            const auto& constructor = declaration[k];
            if (constructor.parts.empty())
                return Node{Form::Name, constructor.text, value.line};
            Node match{Form::Match, "match", value.line};
            match.add(value);
            for (const auto& other : declaration.parts) {
                Node arm{Form::Arm, other.text, value.line};
                if (!other.parts.empty()) {
                    Node field{Form::Name, "field'" + std::to_string(++renamings), value.line};
                    arm.add(field);
                    arm.add(other.text == constructor.text ? field : value);
                } else
                    arm.add(value);
                match.add(std::move(arm));
            }
            Node arguments{Form::List, "", value.line};
            arguments.add(std::move(match));
            Node result{Form::Apply, constructor.text, value.line};
            result.add(std::move(arguments));
            return result;
        };
        Node variable{Form::Name, "value'" + std::to_string(++renamings), subject.line};
        auto every = joined("==", variable, built(0, variable));
        for (std::size_t k = 1; k < declaration.parts.size(); ++k)
            every = joined("||", std::move(every), joined("==", variable, built(k, variable)));
        Node binder{Form::Binder, variable.text, subject.line};
        binder.add(Node{Form::Name, declaration.text, subject.line});
        Node binders{Form::List, "", subject.line};
        binders.add(std::move(binder));
        auto covered = frame;
        covered.goal = &keep(bound(Form::Forall, "forall", std::move(binders), std::move(every)));
        steps.push_back(lemma(proven(covered, part)));
        frame.premises.push_back({{}, covered.goal});
        for (std::size_t k = 0; k < declaration.parts.size(); ++k) {
            const auto value = built(k, subject);
            const auto field = value.form == Form::Apply ? std::optional{value[0][0]} : std::nullopt;
            alternatives.push_back(
                {declaration.text + "::" + declaration[k].text, &keep(joined("==", subject, value)), field});
        }
    }
    // CASE-004. Every case has exactly one arm or omission.
    std::vector<const frontend::ProofArm*> arms(alternatives.size());
    for (const auto& arm : statement.arms) {
        location = arm.location;
        const auto found = std::ranges::find(alternatives, arm.spelling, &Alternative::label);
        check(found != alternatives.end(), law,
              "'" + arm.spelling + "' is not a case of '" + statement.reference + "'");
        auto& slot = arms[static_cast<std::size_t>(found - alternatives.begin())];
        check(slot == nullptr, law, "the case '" + arm.spelling + "' is covered twice");
        slot = &arm;
    }
    location = statement.location;
    for (std::size_t k = 0; k < alternatives.size(); ++k)
        check(arms[k] != nullptr, law, "the case '" + alternatives[k].label + "' has neither an arm nor an omission");
    const auto& goal = *frame.goal;
    for (std::size_t k = 0; k < alternatives.size(); ++k) {
        const auto& arm = *arms[k];
        const auto& alternative = alternatives[k];
        location = arm.location;
        const std::size_t fields = alternative.field ? 1 : 0;
        check(arm.omitted || arm.binders.size() == fields, law,
              "the case '" + alternative.label + "' binds " + (fields ? "one name" : "no name"));
        auto claim = frame;
        claim.goal = &implication(*alternative.premise, goal);
        auto inner = frame;
        inner.premises.push_back({{}, alternative.premise});
        // CASE-006. The binder names the field of the case.
        Definitions names;
        for (const auto& name : arm.binders) {
            fresh(inner, name);
            if (alternative.field)
                names.emplace_back(name, *alternative.field);
        }
        const source::SourceRange within{arm.location, arm.span};
        steps.push_back(lemma(proceed(claim, inner, {N{"intro"}}, arm.statements, within, std::move(names))));
        frame.premises.push_back({{}, claim.goal});
    }
    location = statement.location;
    std::optional<std::size_t> last;
    try {
        last = proven(frame, part);
    } catch (const ProofFailure&) {
        if (!covering)
            throw;
        // SCHEMA-095. The automation reads the exhaustiveness claim only at
        // the terms it collects. For a truth value of any other form the
        // claim is stated at the term itself (SCHEMA-091), and the goal
        // follows from that disjunction and the arms.
        frame.premises[*covering].name = "cases'" + std::to_string(++renamings);
        (void)instance(frame, steps, *covering, {subject}, disjunction, "cases", part);
        last = proven(frame, part);
    }
    return finish(declared, std::move(steps), *last, range);
}

bool Body::truth_value(const Sequent& frame, const Node& term) {
    try {
        return read(frame, {term}).types.at(0).tag == "boolean";
    } catch (const Error&) {
        return false;
    }
}

// SCHEMA-095. The claim of `declared` by the cases of a Boolean term of it.
// The term is generalized to a fresh `bool` variable: the goal behind every
// written premise that mentions the term, the variable in place of the term
// throughout, is quantified over the variable and claimed on its own, where
// the reader splits the variable into its two values (SCHEMA-007). The goal
// is that claim at the term (SCHEMA-091), each antecedent given by the
// premise it was written from. Only claims are added, each checked as any
// other, and a term that leads to no proof leaves none behind.
std::size_t Body::generalize(const Sequent& declared, const source::SourceRange& range, std::size_t nested) {
    auto frame = declared;
    std::vector<N> opened;
    open(frame, opened);
    std::vector<const Node*> found;
    enclosed(*frame.goal, found);
    for (const auto& premise : frame.premises)
        if (premise.proposition != nullptr)
            enclosed(*premise.proposition, found);
    std::vector<Node> terms;
    for (const auto* term : found)
        if (terms.size() < kExamined && std::ranges::none_of(terms, [&](const Node& seen) { return alike(seen, *term); }))
            terms.push_back(*term);
    if (terms.empty())
        throw ProofFailure("typed Law is not proven");
    std::vector<bool> truth(terms.size());
    try {
        const auto reading = read(frame, terms);
        for (std::size_t i = 0; i < terms.size(); ++i)
            truth[i] = reading.types.at(i).tag == "boolean";
    } catch (const Error&) {
        // A term that does not read on its own leaves the others as they are.
        for (std::size_t i = 0; i < terms.size(); ++i)
            truth[i] = truth_value(frame, terms[i]);
    }
    const auto claimed = laws.claims.size();
    const auto owed = obligations.size();
    const auto budget = laws.available;
    const auto written_at = location;
    const auto restore = [&] {
        laws.claims.erase(laws.claims.begin() + static_cast<std::ptrdiff_t>(claimed), laws.claims.end());
        obligations.erase(obligations.begin() + static_cast<std::ptrdiff_t>(owed), obligations.end());
        laws.available = budget;
        location = written_at;
    };
    std::size_t tried = 0;
    for (std::size_t i = 0; i < terms.size() && tried < kSubjects; ++i) {
        if (!truth[i])
            continue;
        ++tried;
        const auto& subject = terms[i];
        try {
            const auto variable = "value'" + std::to_string(++renamings);
            std::size_t count = 0;
            auto body = abstracted(*frame.goal, subject, variable, count);
            for (auto premise = frame.premises.rbegin(); premise != frame.premises.rend(); ++premise) {
                if (premise->proposition == nullptr)
                    continue;
                std::size_t used = 0;
                auto stated = abstracted(*premise->proposition, subject, variable, used);
                if (used != 0)
                    body = joined("==>", std::move(stated), std::move(body));
            }
            Node binder{Form::Binder, variable, subject.line};
            binder.add(Node{Form::Name, "bool", subject.line});
            Node binders{Form::List, "", subject.line};
            binders.add(std::move(binder));
            Premise general{"cases'" + std::to_string(++renamings)};
            auto claim = frame;
            claim.goal = general.proposition =
                &keep(bound(Form::Forall, "forall", std::move(binders), std::move(body)));
            std::size_t position = 0;
            try {
                position = proven(claim, range);
            } catch (const ProofFailure&) {
                if (nested == 0)
                    throw;
                // The cases of the variable may need those of a further term.
                laws.available = budget;
                position = generalize(claim, range, nested - 1);
            }
            auto steps = opened;
            steps.push_back(lemma(position));
            auto inner = frame;
            const auto name = general.name;
            inner.premises.push_back(std::move(general));
            const auto last = close(inner, name, {}, {subject}, range, false);
            if (!last)
                throw ProofFailure("typed Law is not proven");
            // A claim that the scalar reading leaves to the kernel is proven
            // here: the cases stand only where every claim of them is proven.
            for (std::size_t at = owed; at < obligations.size(); ++at) {
                auto& pending = obligations[at];
                if (pending.evidence)
                    continue;
                auto proposed = automation::propose(kernel::Context{}, pending.goal);
                if (!proposed || !proposed->acceptance)
                    throw ProofFailure("typed Law is not proven");
                pending.evidence = std::move(proposed->proof);
            }
            return finish(declared, std::move(steps), *last, range);
        } catch (const ProofFailure&) {
            restore();
        } catch (const Error&) {
            restore();
        }
    }
    throw ProofFailure("typed Law is not proven");
}

// SCHEMA-084. The arm proves the goal from the parts of the fact, its
// variables bound and its conjuncts named; that claim and the fact close it.
std::size_t Body::decompose(const Sequent& declared, Sequent& frame, std::vector<N>& steps,
                            const frontend::ProofStatement& statement, const source::SourceRange& part,
                            const source::SourceRange& range) {
    open(frame, steps);
    const auto subject = parsed(statement.proposition);
    const auto index =
        subject.form == Form::Name || subject.form == Form::Apply ? fact(frame, subject.text) : std::nullopt;
    if (!index)
        reject(law, "'decompose' takes apart a fact in scope, and '" + statement.reference + "' is none");
    const auto& whole = instance(frame, steps, *index, terms(subject), product, "decompose", part);
    check(statement.arms.size() == 1 && statement.arms[0].spelling == "components", law,
          "'decompose' has one arm, 'components(names) => { ... }'");
    const auto& arm = statement.arms[0];
    location = arm.location;
    std::vector<const Node*> variables;
    const Node* body = &whole;
    for (; body->form == Form::Exists; body = &(*body)[1])
        for (const auto& binder : (*body)[0].parts)
            variables.push_back(&binder);
    std::vector<const Node*> parts;
    flatten(*body, "&&", parts);
    check(!variables.empty() || parts.size() > 1, law,
          "'decompose " + statement.reference + "' takes apart a conjunction or an existential, and it states neither");
    const auto count = variables.size() + parts.size();
    check(arm.binders.size() == count, law,
          "'components' names the " + std::to_string(count) + " parts of '" + statement.reference +
              "': its variables, then its conjuncts");
    // Each variable takes the name the arm gives it, through a fresh one.
    std::vector<std::string> passing;
    passing.reserve(variables.size());
    for (const auto* variable : variables)
        passing.push_back(variable->text + "'" + std::to_string(++renamings));
    const auto named = [&](Node n, std::size_t first) {
        for (std::size_t i = 0; i < first; ++i)
            n = unfolded(n, variables[i]->text, Node{Form::Name, passing[i], n.line}, renamings);
        for (std::size_t i = 0; i < first; ++i)
            n = unfolded(n, passing[i], Node{Form::Name, arm.binders[i], n.line}, renamings);
        return n;
    };
    auto chain = *frame.goal;
    for (std::size_t i = parts.size(); i-- > 0;)
        chain = joined("==>", named(*parts[i], variables.size()), std::move(chain));
    if (!variables.empty()) {
        Node binders{Form::List, "", whole.line};
        for (std::size_t i = 0; i < variables.size(); ++i) {
            Node binder{Form::Binder, arm.binders[i], whole.line};
            binder.add(named((*variables[i])[0], i));
            binders.add(std::move(binder));
        }
        chain = bound(Form::Forall, "forall", std::move(binders), std::move(chain));
    }
    auto claim = frame;
    claim.goal = &keep(std::move(chain));
    auto inner = frame;
    std::vector<N> opened;
    const Node* rest = claim.goal;
    if (!variables.empty()) {
        for (const auto& binder : (*rest)[0].parts)
            introduce(inner, binder, opened);
        rest = &(*rest)[1];
    }
    for (std::size_t i = variables.size(); i < count; ++i, rest = &(*rest)[1]) {
        fresh(inner, arm.binders[i]);
        opened.push_back(N{"intro"});
        inner.premises.push_back({arm.binders[i], &(*rest)[0]});
    }
    inner.goal = rest;
    const source::SourceRange within{arm.location, arm.span};
    steps.push_back(lemma(proceed(claim, inner, std::move(opened), arm.statements, within)));
    frame.premises.push_back({{}, claim.goal});
    location = statement.location;
    return finish(declared, std::move(steps), proven(frame, part), range);
}
} // namespace cppl::driver::math::proof

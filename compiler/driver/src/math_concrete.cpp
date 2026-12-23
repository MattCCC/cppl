// SPEC: SCHEMA-099, SCHEMA-034, SCHEMA-035
// The statement of a concrete mathematical Law (GRAMMAR.md 3.1,
// `concrete-law`) as a mathematical Law writes it. The proposition is the
// same; what SCHEMA-034 and SCHEMA-035 let a concrete Law leave implicit is
// written out under the signatures of SCHEMA-027 and SCHEMA-037. Nothing is
// claimed here: the statement read is proven as any other.
#include "math_elaboration.hpp"
#include "math_notation.hpp"
#include "math_proof_body.hpp"
#include "math_schema.hpp"

#include <algorithm>
#include <cstddef>
#include <map>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace cppl::driver::math {
namespace {
using detail::check;
using detail::reject;

Node placed(Node n, const Node& at) {
    n.line = at.line;
    n.offset = at.offset;
    return n;
}

// A scalar type as its keyword writes it.
Node scalar(const char* name, const Node& at) {
    const std::string text = name;
    return placed(Node{text.starts_with('@') ? Form::Type : Form::Name, text, at.line}, at);
}

Node call(const char* name, std::vector<Node> arguments, const Node& at) {
    Node result = placed(Node{Form::Apply, name, at.line}, at);
    result.add(proof::rebuilt(placed(Node{Form::List, "", at.line}, at), std::move(arguments)));
    return result;
}

Node binary(const char* operation, Node left, Node right, const Node& at) {
    std::vector<Node> operands{std::move(left), std::move(right)};
    return proof::rebuilt(placed(Node{Form::Binary, operation, at.line}, at), std::move(operands));
}

Node negation(Node operand, const Node& at) {
    std::vector<Node> operands{std::move(operand)};
    return proof::rebuilt(placed(Node{Form::Unary, "!", at.line}, at), std::move(operands));
}

bool arithmetic(const Node& n) {
    return n.form == Form::Binary &&
           (n.text == "+" || n.text == "-" || n.text == "*" || n.text == "/" || n.text == "%");
}

bool connective(const Node& n) {
    return n.form == Form::Binary && (n.text == "&&" || n.text == "||" || n.text == "==>" || n.text == "<==>");
}

// A logical expression, as opposed to a value whose type is `bool`.
bool logical(const Node& n) {
    switch (n.form) {
        case Form::Unary:
            return n.text == "!";
        case Form::Binary:
            return !arithmetic(n);
        case Form::Conditional:
            return logical(n[1]) || logical(n[2]);
        case Form::Forall:
        case Form::Exists:
            return true;
        case Form::Apply:
            return n.text == "contains";
        default:
            return false;
    }
}

// The carriers of `concrete-binder`: a scalar, or a collection of carriers.
bool carrier(const Node& type) {
    if (type.form == Form::Name)
        return type.text == "bool";
    if (type.form != Form::Type)
        return false;
    if (type.text == "@N" || type.text == "@Z")
        return true;
    return (type.text == "@Seq" || type.text == "@Set" || type.text == "@Map") &&
           std::ranges::all_of(type.parts, carrier);
}

// The notations of SCHEMA-076 as the calls they are.
Node plain(const Node& n) {
    std::vector<Node> parts;
    parts.reserve(n.parts.size());
    for (const auto& part : n.parts)
        parts.push_back(plain(part));
    auto result = proof::rebuilt(n, std::move(parts));
    return result.form == Form::Index || result.form == Form::Member ? collection_notation(result) : result;
}

void conjuncts(const Node& n, std::vector<const Node*>& found) {
    if (n.form == Form::Binary && n.text == "&&") {
        conjuncts(n[0], found);
        conjuncts(n[1], found);
    } else
        found.push_back(&n);
}

// `size(s) > i` is `i < size(s)`, as a mathematical Law reads it.
Node ordered(const Node& n) {
    return n.form == Form::Binary && n.text == ">" ? binary("<", n[1], n[0], n) : n;
}

struct Reading {
    struct Bound {
        std::string name;
        Node type;
    };
    std::map<std::string, Bound> scope;
    std::size_t hidden{};
    // SCHEMA-076. The conditions under which the part being read stands, and
    // the bounds of its reads that none of them states.
    std::vector<Node> conditions;
    std::vector<Node> owed;
    // The outermost choice between values around the part being read. A bound
    // that only its arm owes is none of the whole proposition, which is then a
    // choice between propositions: `divided` is the choice it is divided by.
    const Node* choice{};
    const Node* divided{};
    std::size_t divisions{};

    void assume(const Node& condition) {
        std::vector<const Node*> stated;
        conjuncts(condition, stated);
        for (const auto* part : stated)
            conditions.push_back(ordered(*part));
    }

    // What `read` reads matters only where `condition` holds.
    template <class Read> Node under(const Node& condition, const Read& read) {
        const auto outer = conditions.size();
        assume(condition);
        auto result = read();
        conditions.erase(conditions.begin() + static_cast<std::ptrdiff_t>(outer), conditions.end());
        return result;
    }

    // SCHEMA-033, SCHEMA-034. The concrete Law owes that a read is in bounds
    // under the conditions over it. A bound that is none of them, but follows
    // from them, is written out.
    void owe(Node bound) {
        const auto states = [&](const Node& known) {
            return proof::alike(known, bound);
        };
        if (std::ranges::any_of(conditions, states) || std::ranges::any_of(owed, states))
            return;
        if (!choice)
            owed.push_back(std::move(bound));
        else if (!divided)
            divided = choice;
    }

    // A binder that hides an outer one gets a name that no source writes,
    // since no two bindings in scope of a mathematical Law share a name
    // (SCHEMA-018).
    Node bind(const Node& binder) {
        const auto& type = binder[0];
        check(carrier(type), binder,
              "'" + binder.text + "' has the type '" + type.text + "', which is no mathematical domain");
        auto result = binder;
        if (scope.contains(binder.text))
            result.text += "'inner" + std::to_string(++hidden);
        scope.insert_or_assign(binder.text, Bound{result.text, type});
        return result;
    }

    // The type of a value where the expression shows it. A numeral has the
    // domain of the operand beside it, and none of its own.
    std::optional<Node> type_of(const Node& n) const {
        if (logical(n))
            return scalar("bool", n);
        if (n.form == Form::Name) {
            if (n.text == "true" || n.text == "false")
                return scalar("bool", n);
            const auto found = scope.find(n.text);
            return found == scope.end() ? std::nullopt : std::optional{found->second.type};
        }
        if (n.form == Form::Unary)
            return scalar("@Z", n);
        if (arithmetic(n))
            return common(n[0], n[1]);
        if (n.form == Form::Conditional)
            return common(n[1], n[2]);
        if (n.form != Form::Apply)
            return {};
        if (n.text == "@N" || n.text == "@Z")
            return scalar(n.text == "@N" ? "@N" : "@Z", n);
        if (n.text == "size")
            return scalar("@N", n);
        if (n.text == "at" && !n[0].parts.empty())
            if (const auto collection = type_of(n[0][0]); collection && !collection->parts.empty())
                return collection->parts.back();
        return {};
    }

    std::optional<Node> common(const Node& a, const Node& b) const {
        auto first = type_of(a);
        return first ? first : type_of(b);
    }

    // SCHEMA-035. An expression where a proposition stands: a truth value
    // asserts itself. The bounds that it owes where it stands join `owed`:
    // they are those of its leading part, as SCHEMA-033 orders the parts.
    Node proposition(const Node& n, bool concluded) {
        if (n.form == Form::Name && (n.text == "true" || n.text == "false"))
            return n;
        if (n.form == Form::Unary && n.text == "!")
            return negation(proposition(n[0], !concluded), n);
        if (connective(n)) {
            auto left = proposition(n[0], n.text == "==>" ? !concluded : concluded);
            auto right = n.text == "<==>"
                             ? proposition(n[1], concluded)
                             : under(n.text == "||" ? opposite(left) : left, [&] { return guarded(n[1], concluded); });
            return proof::rebuilt(n, {std::move(left), std::move(right)});
        }
        if (n.form == Form::Forall || n.form == Form::Exists) {
            const auto outer = scope;
            std::vector<Node> binders;
            for (const auto& binder : n[0].parts)
                binders.push_back(bind(binder));
            auto body = guarded(n[1], concluded);
            scope = outer;
            return proof::rebuilt(n, {proof::rebuilt(n[0], std::move(binders)), std::move(body)});
        }
        // A choice between propositions: each arm under its condition.
        if (n.form == Form::Conditional) {
            const auto condition = proposition(n[0], !concluded);
            const auto arm = [&](const Node& chosen, const Node& where) {
                auto then = under(where, [&] { return guarded(chosen, concluded); });
                return binary("==>", where, std::move(then), n);
            };
            auto yes = arm(n[1], condition);
            return binary("&&", std::move(yes), arm(n[2], negation(condition, n)), n);
        }
        const auto before = static_cast<std::ptrdiff_t>(owed.size());
        const auto* outer = std::exchange(divided, nullptr);
        auto result = atom(n, concluded);
        const auto* by = std::exchange(divided, outer);
        if (!by)
            return result;
        check(++divisions <= 64, n, "it chooses between too many reads that are in bounds in one arm only");
        owed.erase(owed.begin() + before, owed.end());
        auto cases = placed(Node{Form::Conditional, "", n.line}, n);
        cases.add((*by)[0]);
        cases.add(replaced(n, *by, (*by)[1]));
        cases.add(replaced(n, *by, (*by)[2]));
        return proposition(cases, concluded);
    }

    // A proposition under a condition or a binder of its own. A bound that it
    // owes there is an antecedent of it where it is `concluded`, and a
    // conjunct beside it where it is assumed.
    Node guarded(const Node& n, bool concluded) {
        auto outer = std::exchange(owed, {});
        const auto* around = std::exchange(choice, nullptr);
        const auto known = static_cast<std::ptrdiff_t>(conditions.size());
        conditions.insert(conditions.end(), outer.begin(), outer.end());
        auto result = proposition(n, concluded);
        conditions.erase(conditions.begin() + known, conditions.end());
        choice = around;
        for (; !owed.empty(); owed.pop_back())
            result = binary(concluded ? "==>" : "&&", std::move(owed.back()), std::move(result), n);
        owed = std::move(outer);
        return result;
    }

    // A proposition that a value of the atom around it decides.
    Node decided(const Node& n) {
        return choice ? guarded(n, true) : proposition(n, true);
    }

    static Node replaced(const Node& n, const Node& part, const Node& with) {
        if (&n == &part)
            return with;
        std::vector<Node> parts;
        parts.reserve(n.parts.size());
        for (const auto& child : n.parts)
            parts.push_back(replaced(child, part, with));
        return proof::rebuilt(n, std::move(parts));
    }

    // The condition of the other arm: `!P` for P, and P for `!P`.
    static Node opposite(const Node& condition) {
        return condition.form == Form::Unary && condition.text == "!" ? condition[0] : negation(condition, condition);
    }

    // A proposition that no connective and no quantifier forms.
    Node atom(const Node& n, bool concluded) {
        if (n.form == Form::Binary && !arithmetic(n))
            return comparison(n, concluded);
        const auto type = type_of(n);
        check(type && type->text == "bool", n, "a value stands where the Law needs a proposition");
        if (n.form == Form::Apply && n.text == "contains") {
            check(n[0].parts.size() == 2, n, "'contains' takes a collection and an element");
            return call("contains", {value(n[0][0], {}), value(n[0][1], collection(n[0][0]).parts.front())}, n);
        }
        return call("holds", {value(n, type)}, n);
    }

    // The type of the collection that a read or a membership observes.
    Node collection(const Node& n) const {
        auto type = type_of(n);
        if (!type || type->parts.empty())
            reject(n, "a read or a membership observes a collection");
        return std::move(*type);
    }

    // SCHEMA-035. An equality of truth values compares the decisions: beside a
    // literal it is the other side or its negation, and with a side written as
    // a logical expression the equivalence of the two. The order puts false
    // before true, as C++ does. A comparison of numerals alone is one of
    // integers.
    Node comparison(const Node& n, bool concluded) {
        const bool equality = n.text == "==" || n.text == "!=";
        const auto type = common(n[0], n[1]);
        const bool truth = type && type->text == "bool";
        if (equality && truth) {
            for (std::size_t side = 0; side < 2; ++side) {
                const auto& literal = n[side];
                if (literal.form != Form::Name || (literal.text != "true" && literal.text != "false"))
                    continue;
                if ((literal.text == "true") == (n.text == "=="))
                    return proposition(n[1 - side], concluded);
                return negation(proposition(n[1 - side], !concluded), n);
            }
            if (logical(n[0]) || logical(n[1])) {
                auto same = binary("<==>", proposition(n[0], concluded), proposition(n[1], concluded), n);
                return n.text == "==" ? same : negation(std::move(same), n);
            }
        }
        if (!equality && truth) {
            const bool swapped = n.text.starts_with('>');
            const auto& less = n[swapped ? 1 : 0];
            const auto& more = n[swapped ? 0 : 1];
            return proposition(n.text.ends_with('=') ? binary("==>", less, more, n)
                                                     : binary("&&", negation(less, n), more, n),
                               concluded);
        }
        const auto domain = type ? type : std::optional{scalar("@Z", n)};
        return proof::rebuilt(n, {value(n[0], domain), value(n[1], domain)});
    }

    // An expression where a value of `type` stands, as far as the type is known.
    Node value(const Node& n, const std::optional<Node>& type) {
        if (n.form == Form::Number) {
            if (!type || (type->text != "@N" && type->text != "@Z"))
                reject(n, "no operand beside the numeral '" + n.text + "' gives its domain");
            Node literal = scalar(type->text == "@N" ? "@N" : "@Z", n);
            literal.form = Form::Apply;
            literal.add(n);
            return literal;
        }
        if (logical(n))
            return call("decide", {decided(n)}, n);
        if (n.form == Form::Name) {
            const auto found = scope.find(n.text);
            if (found == scope.end()) {
                check(n.text == "true" || n.text == "false", n, "it names '" + n.text + "', which it does not bind");
                return n;
            }
            auto result = n;
            result.text = found->second.name;
            return result;
        }
        if (n.form == Form::Unary)
            return proof::rebuilt(n, {value(n[0], scalar("@Z", n))});
        if (n.form == Form::Conditional) {
            const auto own = common(n[1], n[2]);
            const auto& domain = own ? own : type;
            const auto condition = decided(n[0]);
            const auto* around = choice;
            choice = around ? around : &n;
            auto yes = under(condition, [&] { return value(n[1], domain); });
            auto no = under(opposite(condition), [&] { return value(n[2], domain); });
            choice = around;
            return proof::rebuilt(n, {condition, std::move(yes), std::move(no)});
        }
        if (arithmetic(n)) {
            const auto own = common(n[0], n[1]);
            const auto& domain = own ? own : type;
            if (!domain || (domain->text != "@N" && domain->text != "@Z"))
                reject(n, "no operand of '" + n.text + "' gives its domain");
            auto left = value(n[0], domain);
            auto right = value(n[1], domain);
            const bool natural = domain->text == "@N";
            if (n.text == "+" || n.text == "*" || (n.text == "-" && !natural))
                return proof::rebuilt(n, {std::move(left), std::move(right)});
            // SCHEMA-034, SCHEMA-037. The concrete Law owes that a partial
            // operation is defined; where it is, the total one has its value.
            const auto* operation = n.text == "-"   ? "natSub"
                                    : n.text == "/" ? (natural ? "natDiv" : "truncDiv")
                                                    : (natural ? "natMod" : "truncMod");
            return call(operation, {std::move(left), std::move(right)}, n);
        }
        check(n.form == Form::Apply, n, "it writes an expression that no mathematical Law states");
        if (n.text == "@N" || n.text == "@Z") {
            if (n[0].form == Form::Number)
                return n;
            const auto from = type_of(n[0]);
            return proof::rebuilt(n, {value(n[0], from ? from : scalar(n.text == "@N" ? "@N" : "@Z", n))});
        }
        if (n.text == "size" && n[0].parts.size() == 1)
            return call("size", {value(n[0][0], {})}, n);
        check(n.text == "at" && n[0].parts.size() == 2, n,
              "it calls '" + n.text + "', which no mathematical Law reads");
        const auto type_read = collection(n[0][0]);
        const bool map = type_read.text == "@Map";
        const auto from = value(n[0][0], {});
        const auto key = value(n[0][1], map ? type_read.parts.front() : scalar("@N", n));
        owe(map ? call("contains", {from, key}, n) : binary("<", key, call("size", {from}, n), n));
        return call("at", {from, key}, n);
    }
};
} // namespace

// SCHEMA-005, SCHEMA-034. The premises of the statement read. Each conjunct of
// an unnamed `expects` clause is one, and so is each bound that a premise or
// the conclusion owes as a whole: whoever applies the Law owes it as any other
// premise. They get names that no source writes, by which a read under one
// takes it as its witness (SCHEMA-076). Where the Law has a written proof, the
// clause stays as it stands, since the proof may name it (`assume`).
Node concrete_statement(const Node& law, bool written_proof) {
    Reading reading;
    std::vector<Node> binders;
    for (const auto& binder : law[0].parts)
        binders.push_back(reading.bind(binder));
    std::vector<Node> premises;
    const auto assume = [&](std::string name, Node statement) {
        reading.conditions.push_back(ordered(statement));
        if (name.empty())
            name = "premise " + std::to_string(premises.size() + 1);
        auto premise = placed(Node{Form::Binder, std::move(name), 0}, statement);
        premise.add(std::move(statement));
        premises.push_back(std::move(premise));
    };
    const auto read = [&](const Node& n, bool concluded) {
        auto statement = reading.proposition(n, concluded);
        for (auto& bound : std::exchange(reading.owed, {}))
            assume({}, std::move(bound));
        return statement;
    };
    for (const auto& clause : law[1].parts) {
        const auto written = plain(clause[0]);
        if (clause.text.empty() && written_proof) {
            auto statement = read(written, false);
            premises.push_back(proof::rebuilt(clause, {std::move(statement)}));
            continue;
        }
        std::vector<const Node*> stated{&written};
        if (clause.text.empty()) {
            stated.clear();
            conjuncts(written, stated);
        }
        for (const auto* part : stated) {
            auto statement = read(*part, false);
            assume(clause.text, std::move(statement));
        }
    }
    auto conclusion = read(plain(law[2]), true);
    return proof::rebuilt(law, {proof::rebuilt(law[0], std::move(binders)), proof::rebuilt(law[1], std::move(premises)),
                                std::move(conclusion)});
}
} // namespace cppl::driver::math

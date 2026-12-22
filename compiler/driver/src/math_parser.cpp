// SPEC: SCHEMA-001, SCHEMA-002, SCHEMA-008
#include "math_schema.hpp"

#include <algorithm>
#include <cstddef>
#include <initializer_list>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::driver::math {
bool keyword(std::string_view word) {
    return word == "law" || word == "as" || word == "expects" || word == "proves" || word == "bool" || word == "true" ||
           word == "false" || word == "lambda" || word == "family" || word == "forall" || word == "exists" ||
           word == "match";
}
namespace {
struct Token {
    std::string text;
    std::size_t line;
    std::size_t offset;
};
bool letter(char c) {
    return ('A' <= c && c <= 'Z') || ('a' <= c && c <= 'z');
}
bool digit(char c) {
    return c >= '0' && c <= '9';
}
std::vector<Token> lex(std::string_view input) {
    if (input.size() > 1048576)
        throw Error(1, "math unit exceeds 1 MiB");
    std::vector<Token> tokens;
    const auto length = input.size();
    std::size_t line = 1;
    while (!input.empty()) {
        const auto offset = length - input.size();
        const auto c = input.front();
        if (c == ' ' || c == '\n' || c == '\t' || c == '\r') {
            if (c == '\n')
                ++line;
            input.remove_prefix(1);
            continue;
        }
        if (input.starts_with("//")) {
            input.remove_prefix(input.substr(0, input.find('\n')).size());
            continue;
        }
        std::size_t len = 1;
        if (letter(c) || c == '@') {
            while (len < input.size() && (letter(input[len]) || digit(input[len]) || input[len] == '_'))
                ++len;
        } else if (digit(c)) {
            while (len < input.size() && digit(input[len]))
                ++len;
            if (len > 1 && c == '0')
                throw Error(line, "use decimal notation without leading zeros", offset);
        } else {
            if (std::string_view("(){}<>,:;.?!+=*-&|").find(c) == std::string_view::npos)
                throw Error(line, "invalid math token", offset);
            for (std::string_view symbol : {"<==>", "==>", "<->", "->", "=>", "<=", ">=", "==", "!=", "&&", "||"}) {
                if (input.starts_with(symbol)) {
                    len = symbol.size();
                    break;
                }
            }
        }
        if (len > 256 || tokens.size() >= 65536)
            throw Error(line, "math token limit", offset);
        tokens.push_back({std::string(input.substr(0, len)), line, offset});
        input.remove_prefix(len);
    }
    tokens.push_back({"", line, length});
    return tokens;
}
int priority(std::string_view op) {
    if (op == "<==>" || op == "<->")
        return 1;
    if (op == "==>" || op == "->")
        return 2;
    if (op == "||")
        return 3;
    if (op == "&&")
        return 4;
    if (op == "==" || op == "!=")
        return 5;
    if (op == "<" || op == ">" || op == "<=" || op == ">=")
        return 6;
    if (op == "+" || op == "-")
        return 7;
    if (op == "*")
        return 8;
    return -1;
}

class Parser {
    std::vector<Token> tokens_;
    std::size_t pos_{};
    std::size_t depth_{};
    struct Depth {
        Parser& parser;
        explicit Depth(Parser& p) : parser(p) {
            if (++parser.depth_ > 64)
                throw Error(parser.at().line, "math syntax nesting limit", parser.at().offset);
        }
        ~Depth() {
            --parser.depth_;
        }
    };
    const Token& at() const {
        return tokens_.at(pos_);
    }
    bool is(std::string_view word) const {
        return at().text == word;
    }
    bool accept(std::string_view word) {
        if (!is(word))
            return false;
        ++pos_;
        return true;
    }
    [[noreturn]] void error(const std::string& msg) const {
        throw Error(at().line, msg + " before '" + (at().text.empty() ? "end of file" : at().text) + "'", at().offset);
    }
    void need(const std::string& word) {
        if (!accept(word))
            error("expected '" + word + "'");
    }
    // A closing angle scanned with the `=` after it, as in `: @Fin<n>= i`,
    // is two tokens where a type ends (GRAMMAR.md 3.1, "Tokens and grouping").
    void close_angle() {
        if (is(">=")) {
            auto& token = tokens_.at(pos_);
            token.text = "=";
            ++token.offset;
            return;
        }
        need(">");
    }
    // A clause writing `==>` or `<==>` reads `->` as C++ member access, which
    // this fragment does not have; only a clause without them keeps the legacy
    // connectives (SPEC.md FORALL-003, GRAMMAR.md 29).
    void legacy_arrows(std::size_t first, std::size_t last) const {
        const auto begin = tokens_.begin() + static_cast<std::ptrdiff_t>(first);
        const auto end = tokens_.begin() + static_cast<std::ptrdiff_t>(last);
        const bool canonical =
            std::any_of(begin, end, [](const Token& t) { return t.text == "==>" || t.text == "<==>"; });
        const auto legacy = std::find_if(begin, end, [](const Token& t) { return t.text == "->" || t.text == "<->"; });
        if (canonical && legacy != end)
            throw Error(legacy->line,
                        "'" + legacy->text + "' in a clause that writes a canonical arrow; write '" +
                            (legacy->text == "->" ? "==>" : "<==>") + "' (SPEC.md FORALL-003)",
                        legacy->offset);
    }
    Token take() {
        if (at().text.empty())
            error("unexpected end");
        return tokens_[pos_++];
    }
    Node name() {
        if (at().text.empty() || !letter(at().text.front()))
            error("expected name");
        if (keyword(at().text))
            error("expected an identifier");
        auto token = take();
        return {Form::Name, token.text, token.line};
    }
    Node number() {
        if (at().text.empty() || !digit(at().text.front()))
            error("expected numeral");
        auto t = take();
        return {Form::Number, t.text, t.line};
    }
    Node type() {
        Depth limit(*this);
        if (is("bool"))
            return {Form::Name, "bool", take().line};
        if (!at().text.starts_with('@')) {
            auto id = name();
            if (is("(")) {
                id.form = Form::Apply;
                id.add(list(false));
                if (id[0].parts.empty())
                    error("missing family index");
            }
            return id;
        }
        auto t = take();
        Node ty{Form::Type, t.text, t.line};
        if (t.text == "@Type") {
            if (accept("<")) {
                ty.add(!at().text.empty() && digit(at().text.front()) ? number() : name());
                if (accept("+"))
                    ty.add(number());
                close_angle();
            }
        } else if (t.text == "@Fin") {
            need("<");
            ty.add(expression(7));
            close_angle();
        } else if (t.text == "@Pi" || t.text == "@Subtype" || t.text == "@Sigma" || (t.text == "@Family" && is("("))) {
            ty.add(list(true));
            need("{");
            ty.add(t.text == "@Subtype" ? expression() : type());
            need("}");
        } else if (t.text == "@Fn" || t.text == "@Seq" || t.text == "@Family" || t.text == "@Sized" ||
                   t.text == "@Set" || t.text == "@Map" || t.text == "@Instance") {
            need("<");
            if (t.text == "@Instance") {
                ty.add(name());
                need("<");
                do {
                    ty.add(expression(7));
                } while (accept(","));
            } else
                ty.add(type());
            if (t.text == "@Fn") {
                need(",");
                do {
                    ty.add(type());
                } while (accept(","));
            } else if (t.text == "@Map") {
                need(",");
                ty.add(type());
            } else if (t.text == "@Sized") {
                need(",");
                ty.add(expression(7));
            } else if (t.text == "@Instance")
                close_angle();
            close_angle();
        } else if (t.text != "@N" && t.text != "@Z" && t.text != "@Level" && t.text != "@Prop")
            throw Error(t.line, "unknown mathematical type " + t.text, t.offset);
        return ty;
    }
    Node binder() {
        auto ty = type();
        auto id = name();
        id.form = Form::Binder;
        id.add(std::move(ty));
        return id;
    }
    Node list(bool params) {
        Node args{Form::List, "", at().line};
        need("(");
        if (!is(")")) {
            do {
                args.add(params ? binder() : expression());
            } while (accept(","));
        }
        need(")");
        return args;
    }
    Node atom() {
        const auto t = at();
        if (accept("(")) {
            auto inner = expression();
            need(")");
            return inner;
        }
        if (accept("-") || accept("!")) {
            Node unary{Form::Unary, t.text, t.line};
            unary.add(expression(9));
            return unary;
        }
        if (accept("lambda") || accept("family") || accept("forall") || accept("exists")) {
            const auto form = t.text == "lambda"   ? Form::Lambda
                              : t.text == "family" ? Form::Family
                              : t.text == "forall" ? Form::Forall
                                                   : Form::Exists;
            Node node{form, t.text, t.line};
            node.add(list(true));
            need("{");
            node.add(form == Form::Family ? type() : expression());
            need("}");
            return node;
        }
        if (accept("match")) {
            Node node{Form::Match, t.text, t.line};
            need("(");
            node.add(expression());
            need(")");
            need("{");
            do {
                auto arm = name();
                arm.form = Form::Arm;
                if (accept("(")) {
                    arm.add(name());
                    need(")");
                }
                need("=>");
                arm.add(expression());
                node.add(std::move(arm));
            } while (accept(","));
            need("}");
            return node;
        }
        if (!t.text.empty() && digit(t.text.front()))
            return number();
        if (accept("true") || accept("false") || accept("bool"))
            return {Form::Name, t.text, t.line};
        Node root = t.text.starts_with('@') ? type() : name();
        if (root.form == Form::Type) {
            if ((t.text == "@N" || t.text == "@Z") && accept("(")) {
                root.form = Form::Apply;
                root.add(number());
                need(")");
            }
            return root;
        }
        if (accept(".")) {
            root.form = Form::Member;
            root.add(name());
            if (is("("))
                root.add(list(false));
        } else if (is("(")) {
            root.form = Form::Apply;
            root.add(list(false));
        }
        return root;
    }
    Node expression(int minimum = 0) {
        Depth limit(*this);
        auto left = atom();
        while (priority(at().text) >= minimum) {
            const auto op = take();
            // The legacy equivalence is the canonical one (GRAMMAR.md 3.1).
            Node result{Form::Binary, op.text == "<->" ? "<==>" : op.text, op.line};
            result.add(std::move(left));
            result.add(expression(priority(op.text) + (op.text == "==>" || op.text == "->" ? 0 : 1)));
            left = std::move(result);
        }
        if (minimum == 0 && accept("?")) {
            Node choice{Form::Conditional, "?", left.line};
            choice.add(std::move(left));
            choice.add(expression());
            need(":");
            choice.add(expression());
            return choice;
        }
        return left;
    }
    Node declaration() {
        const auto first = pos_;
        const auto t = take();
        auto result = name();
        if (t.text == "@inductive") {
            result.form = Form::Inductive;
            need("{");
            do {
                auto ctor = name();
                if (accept("(")) {
                    ctor.add(name());
                    need(")");
                }
                need(";");
                result.add(std::move(ctor));
            } while (!is("}"));
            need("}");
        } else if (t.text == "@structure") {
            result.form = Form::Structure;
            auto parameters = list(true);
            if (parameters.parts.empty())
                error("expected structure parameters");
            if (parameters.parts.size() == 1 && parameters[0][0].text == "@Type" && parameters[0][0].parts.empty())
                result.add({Form::Name, parameters[0].text, parameters[0].line});
            else
                result.add(std::move(parameters));
            need("{");
            do {
                result.add(binder());
                need(";");
            } while (!is("}"));
            need("}");
        } else if (t.text == "@def" || t.text == "@quotient" || t.text == "@lift") {
            result.form = t.text == "@def" ? Form::Definition : t.text == "@lift" ? Form::Lift : Form::Quotient;
            result.add(list(true));
            if (result.form != Form::Quotient) {
                need(":");
                result.add(type());
            }
            need("=");
            result.add(expression());
            need(";");
        } else if (t.text == "law") {
            result.form = Form::Schema;
            const auto parameters = pos_;
            result.add(list(true));
            legacy_arrows(parameters, pos_);
            const auto premises = pos_;
            Node conditions{Form::List, "", at().line};
            if (accept("expects")) {
                need("(");
                do {
                    Node proof{Form::Binder, "", at().line};
                    if (!at().text.empty() && tokens_[pos_ + 1].text == ":") {
                        proof.text = name().text;
                        need(":");
                    }
                    proof.add(expression());
                    conditions.add(std::move(proof));
                } while (accept(","));
                need(")");
            }
            legacy_arrows(premises, pos_);
            result.add(std::move(conditions));
            need("proves");
            need("(");
            const auto conclusion = pos_;
            result.add(expression());
            legacy_arrows(conclusion, pos_);
            need(")");
            need(";");
        } else if (t.text == "@instantiate") {
            result.form = Form::Instantiate;
            result.add(list(false));
            need("as");
            result.add(name());
            need(";");
        } else
            throw Error(t.line, "unknown mathematical declaration", t.offset);
        if (result.form != Form::Schema)
            legacy_arrows(first, pos_);
        return result;
    }

  public:
    explicit Parser(std::string_view input) : tokens_(lex(input)) {}
    Node argument() {
        auto term = expression();
        if (!is(""))
            error("trailing tokens in mathematical argument");
        legacy_arrows(0, pos_);
        return term;
    }
    Node unit() {
        Node unit{Form::List, "", 1};
        while (!is(""))
            unit.add(declaration());
        return unit;
    }
};
} // namespace
Node parse(std::string_view input) {
    return Parser(input).unit();
}
Node parse_argument(std::string_view input) {
    return Parser(input).argument();
}
} // namespace cppl::driver::math

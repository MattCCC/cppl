// SPEC: SCHEMA-002, SCHEMA-005, SCHEMA-008
// The parser of the mathematical fragment (GRAMMAR.md 3.1): postfix index and
// member notation, repeated `expects` clauses of a Law, and the source position
// of every node.
#include "../../compiler/driver/src/math_schema.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <string>
#include <string_view>

namespace {
namespace math = cppl::driver::math;
using math::Form;

struct Failure {
    std::string message;
    std::size_t offset = std::string_view::npos;
};

Failure argument_failure(std::string_view text) {
    try {
        (void)math::parse_argument(text);
    } catch (const math::Error& error) {
        return {error.what(), error.offset};
    }
    return {};
}

Failure unit_failure(std::string_view text) {
    try {
        (void)math::parse(text);
    } catch (const math::Error& error) {
        return {error.what(), error.offset};
    }
    return {};
}

// Structural identity: form, text and parts, ignoring source positions.
bool same(const math::Node& a, const math::Node& b) {
    if (a.form != b.form || a.text != b.text || a.parts.size() != b.parts.size())
        return false;
    for (std::size_t i = 0; i < a.parts.size(); ++i)
        if (!same(a[i], b[i]))
            return false;
    return true;
}

bool name(const math::Node& n, std::string_view text) {
    return n.form == Form::Name && n.text == text && n.parts.empty();
}

bool is(const math::Node& n, Form form, std::string_view text) {
    return n.form == form && n.text == text;
}
} // namespace

CPPL_TEST(math_index_notation_parses_receiver_then_indices) {
    const auto one = math::parse_argument("s[i]");
    CPPL_CHECK(one.form == Form::Index);
    CPPL_CHECK_EQ(one.parts.size(), std::size_t{2});
    CPPL_CHECK(name(one[0], "s"));
    CPPL_CHECK(name(one[1], "i"));

    // `m[i][j]` nests: the inner index is the receiver of the outer one.
    const auto nested = math::parse_argument("m[i][j + @N(1)]");
    CPPL_CHECK(nested.form == Form::Index);
    CPPL_CHECK_EQ(nested.parts.size(), std::size_t{2});
    CPPL_CHECK(nested[0].form == Form::Index);
    CPPL_CHECK(name(nested[0][0], "m"));
    CPPL_CHECK(name(nested[0][1], "i"));
    CPPL_CHECK(is(nested[1], Form::Binary, "+"));

    // `m[i, j]` is one index operation with two indices.
    const auto pair = math::parse_argument("m[i, j]");
    CPPL_CHECK(pair.form == Form::Index);
    CPPL_CHECK_EQ(pair.parts.size(), std::size_t{3});
    CPPL_CHECK(name(pair[0], "m"));
    CPPL_CHECK(name(pair[2], "j"));
    CPPL_CHECK(!same(pair, nested));

    // Postfix operators bind tighter than every prefix and binary operator.
    const auto sum = math::parse_argument("-s[i] + t[f(i)] * u[@N(0)]");
    CPPL_CHECK(is(sum, Form::Binary, "+"));
    CPPL_CHECK(is(sum[0], Form::Unary, "-"));
    CPPL_CHECK(is(sum[0][0], Form::Index, ""));
    CPPL_CHECK(is(sum[1], Form::Binary, "*"));
    CPPL_CHECK(is(sum[1][0], Form::Index, ""));
    CPPL_CHECK(is(sum[1][0][1], Form::Apply, "f"));
    CPPL_CHECK(is(sum[1][1], Form::Index, ""));
    CPPL_CHECK(is(sum[1][1][1], Form::Apply, "@N"));

    // An index is a full expression, a parenthesized receiver is a receiver.
    const auto full = math::parse_argument("(f(x))[p ? i : j]");
    CPPL_CHECK(full.form == Form::Index);
    CPPL_CHECK(is(full[0], Form::Apply, "f"));
    CPPL_CHECK(full[1].form == Form::Conditional);
}

CPPL_TEST(math_member_access_takes_any_postfix_receiver) {
    // A member of a name keeps the shape it always had.
    const auto field = math::parse_argument("x.f");
    CPPL_CHECK(is(field, Form::Member, "x"));
    CPPL_CHECK_EQ(field.parts.size(), std::size_t{1});
    CPPL_CHECK(name(field[0], "f"));
    const auto call = math::parse_argument("x.f(a, b)");
    CPPL_CHECK(is(call, Form::Member, "x"));
    CPPL_CHECK_EQ(call.parts.size(), std::size_t{2});
    CPPL_CHECK(call[1].form == Form::List);
    CPPL_CHECK_EQ(call[1].parts.size(), std::size_t{2});
    CPPL_CHECK(same(math::parse_argument("(x).size()"), math::parse_argument("x.size()")));

    // Any other receiver is the first part, then the member and its arguments.
    const auto result = math::parse_argument("f(x).field");
    CPPL_CHECK(is(result, Form::Member, ""));
    CPPL_CHECK_EQ(result.parts.size(), std::size_t{2});
    CPPL_CHECK(is(result[0], Form::Apply, "f"));
    CPPL_CHECK(name(result[1], "field"));

    const auto size = math::parse_argument("m[i].size()");
    CPPL_CHECK(is(size, Form::Member, ""));
    CPPL_CHECK_EQ(size.parts.size(), std::size_t{3});
    CPPL_CHECK(size[0].form == Form::Index);
    CPPL_CHECK(name(size[1], "size"));
    CPPL_CHECK(size[2].form == Form::List);
    CPPL_CHECK(size[2].parts.empty());

    const auto chain = math::parse_argument("x.f.g");
    CPPL_CHECK(is(chain, Form::Member, ""));
    CPPL_CHECK(is(chain[0], Form::Member, "x"));
    CPPL_CHECK(name(chain[0][0], "f"));
    CPPL_CHECK(name(chain[1], "g"));

    const auto indexed = math::parse_argument("x.f(a)[i]");
    CPPL_CHECK(indexed.form == Form::Index);
    CPPL_CHECK(is(indexed[0], Form::Member, "x"));
    CPPL_CHECK_EQ(indexed[0].parts.size(), std::size_t{2});

    const auto compared = math::parse_argument("s.size() == t.size() && s.contains(x)");
    CPPL_CHECK(is(compared, Form::Binary, "&&"));
    CPPL_CHECK(is(compared[0], Form::Binary, "=="));
    CPPL_CHECK(is(compared[0][0], Form::Member, "s"));
    CPPL_CHECK(is(compared[1], Form::Member, "s"));
}

CPPL_TEST(math_postfix_notation_refuses_malformed_forms) {
    const auto empty = argument_failure("s[]");
    CPPL_CHECK(empty.message.starts_with("expected an index before ']'"));
    CPPL_CHECK_EQ(empty.offset, std::size_t{2});
    CPPL_CHECK(argument_failure("s[i").message.starts_with("expected ']' before 'end of file'"));
    CPPL_CHECK(argument_failure("s[i,]").message.starts_with("expected name before ']'"));
    CPPL_CHECK(argument_failure("s[i)").message.starts_with("expected ']' before ')'"));
    CPPL_CHECK(argument_failure("x.").message.starts_with("expected name"));
    CPPL_CHECK(argument_failure("x.true").message.starts_with("expected an identifier before 'true'"));
    CPPL_CHECK_EQ(argument_failure("x.(f)").offset, std::size_t{2});
    // Literals, numerals, types and binders take no postfix operator.
    for (const std::string_view text :
         {"3[i]", "@N(1).f", "true[i]", "forall(@N x){x == x}[i]", "lambda(@N x){x}.f", "@Seq<@N>[i]"}) {
        const auto failure = argument_failure(text);
        CPPL_CHECK(!failure.message.empty());
        CPPL_CHECK(failure.offset != std::string_view::npos);
    }
    // Hostile depth stops at the nesting limit instead of exhausting the stack.
    std::string members = "x";
    std::string indices = "s";
    for (int i = 0; i < 200; ++i) {
        members += ".f";
        indices += "[i]";
    }
    CPPL_CHECK(argument_failure(members).message.starts_with("math syntax nesting limit"));
    CPPL_CHECK(argument_failure(indices).message.starts_with("math syntax nesting limit"));
    std::string inside = "i";
    for (int i = 0; i < 200; ++i) {
        inside.insert(0, "s[");
        inside += ']';
    }
    CPPL_CHECK(argument_failure(inside).message.starts_with("math syntax nesting limit"));
}

CPPL_TEST(math_law_expects_clauses_concatenate_in_order) {
    const auto split = math::parse("law two(@N x, @N y)\n"
                                   "    expects(a : x < y)\n"
                                   "    expects(b : y < @N(9), x < @N(9))\n"
                                   "    proves(x < @N(9));");
    const auto joined = math::parse("law two(@N x, @N y) expects(a : x < y, b : y < @N(9), x < @N(9)) "
                                    "proves(x < @N(9));");
    CPPL_CHECK(same(split, joined));
    const auto& premises = split[0][1];
    CPPL_CHECK(premises.form == Form::List);
    CPPL_CHECK_EQ(premises.parts.size(), std::size_t{3});
    CPPL_CHECK_EQ(premises[0].text, std::string("a"));
    CPPL_CHECK_EQ(premises[1].text, std::string("b"));
    CPPL_CHECK(premises[2].text.empty());
    CPPL_CHECK_EQ(premises[0].line, std::size_t{2});
    CPPL_CHECK_EQ(premises[1].line, std::size_t{3});

    // Three clauses, each with one premise, keep their order.
    const auto three = math::parse("law t(@N x) expects(x == x) expects(p : x < @N(1)) expects(x == @N(0)) "
                                   "proves(x == @N(0));");
    CPPL_CHECK_EQ(three[0][1].parts.size(), std::size_t{3});
    CPPL_CHECK(is(three[0][1][0][0], Form::Binary, "=="));
    CPPL_CHECK(is(three[0][1][1], Form::Binder, "p"));
    CPPL_CHECK(is(three[0][1][1][0], Form::Binary, "<"));
    CPPL_CHECK(is(three[0][1][2][0], Form::Binary, "=="));
    // No clause at all is still an empty premise list.
    CPPL_CHECK(math::parse("law n(@N x) proves(x == x);")[0][1].parts.empty());
}

CPPL_TEST(math_law_refuses_clauses_after_proves) {
    const std::string twice = "law l(@N x) proves(x == x) proves(x == x);";
    const auto second = unit_failure(twice);
    CPPL_CHECK(second.message.starts_with("a Law states one 'proves' clause before 'proves'"));
    CPPL_CHECK_EQ(second.offset, twice.rfind("proves"));
    const std::string late = "law l(@N x) expects(x == x) proves(x == x) expects(x == x);";
    const auto after = unit_failure(late);
    CPPL_CHECK(after.message.starts_with("an 'expects' clause of a Law precedes its 'proves' clause"));
    CPPL_CHECK_EQ(after.offset, late.rfind("expects"));
    CPPL_CHECK(unit_failure("law l(@N x) expects() proves(x == x);").message.starts_with("expected name before ')'"));
    CPPL_CHECK(unit_failure("law l(@N x) expects(x == x) expects proves(x == x);")
                   .message.starts_with("expected '(' before 'proves'"));
    CPPL_CHECK(unit_failure("law l(@N x) expects(x == x);").message.starts_with("expected 'proves' before ';'"));
}

CPPL_TEST(math_nodes_record_their_first_token) {
    const std::string text = "law at(@Seq<@N> s, @N i)\n"
                             "    expects(h : i < size(s))\n"
                             "    proves(s[i] + @N(1) > s[i].f);";
    const auto unit = math::parse(text);
    const auto& law = unit[0];
    CPPL_CHECK_EQ(law.offset, std::size_t{0});
    CPPL_CHECK_EQ(law[0].offset, text.find("(@Seq"));
    CPPL_CHECK_EQ(law[0][0].offset, text.find("@Seq"));
    CPPL_CHECK_EQ(law[0][0][0].offset, text.find("@Seq"));
    CPPL_CHECK_EQ(law[0][0][0][0].offset, text.find("@N>"));
    CPPL_CHECK_EQ(law[0][1].offset, text.find("@N i"));
    CPPL_CHECK_EQ(law[1].offset, text.find("expects"));
    CPPL_CHECK_EQ(law[1][0].offset, text.find("h :"));
    CPPL_CHECK_EQ(law[1][0][0].offset, text.find("i < size"));
    CPPL_CHECK_EQ(law[1][0][0].line, std::size_t{2});
    CPPL_CHECK_EQ(law[1][0][0][1].offset, text.find("size(s)"));
    const auto& conclusion = law[2];
    CPPL_CHECK(is(conclusion, Form::Binary, ">"));
    CPPL_CHECK_EQ(conclusion.offset, text.find("s[i] +"));
    CPPL_CHECK_EQ(conclusion.line, std::size_t{3});
    CPPL_CHECK_EQ(conclusion[0][0].offset, text.find("s[i] +"));
    CPPL_CHECK_EQ(conclusion[0][0][1].offset, text.find("i] +"));
    CPPL_CHECK_EQ(conclusion[0][1].offset, text.find("@N(1)"));
    CPPL_CHECK_EQ(conclusion[1].offset, text.find("s[i].f"));
    CPPL_CHECK_EQ(conclusion[1][1].offset, text.find("f);"));

    const std::string argument = "!(a ==> b) ? forall(@N x){x == x} : c";
    const auto choice = math::parse_argument(argument);
    CPPL_CHECK(choice.form == Form::Conditional);
    CPPL_CHECK_EQ(choice.offset, std::size_t{0});
    CPPL_CHECK_EQ(choice[0][0].offset, argument.find("a ==>"));
    CPPL_CHECK_EQ(choice[1].offset, argument.find("forall"));
    CPPL_CHECK_EQ(choice[1][0][0].offset, argument.find("@N x"));
    CPPL_CHECK_EQ(choice[2].offset, argument.find('c'));
}

// SPEC: SCHEMA-027
CPPL_TEST(math_conversions_take_any_expression) {
    // A numeral keeps its Number part.
    const auto literal = math::parse_argument("@Z(42)");
    CPPL_CHECK(is(literal, Form::Apply, "@Z"));
    CPPL_CHECK_EQ(literal.parts.size(), std::size_t{1});
    CPPL_CHECK(is(literal[0], Form::Number, "42"));
    CPPL_CHECK(literal[0].parts.empty());

    // Any other expression is the one part, unchanged.
    const auto value = math::parse_argument("@Z(n)");
    CPPL_CHECK(is(value, Form::Apply, "@Z"));
    CPPL_CHECK_EQ(value.parts.size(), std::size_t{1});
    CPPL_CHECK(name(value[0], "n"));
    const std::string text = "@N(x - @Z(1)) + @N(s[i] ? a : b)";
    const auto sum = math::parse_argument(text);
    CPPL_CHECK(is(sum, Form::Binary, "+"));
    CPPL_CHECK(is(sum[0], Form::Apply, "@N"));
    CPPL_CHECK(is(sum[0][0], Form::Binary, "-"));
    CPPL_CHECK(is(sum[0][0][1], Form::Apply, "@Z"));
    CPPL_CHECK(is(sum[0][0][1][0], Form::Number, "1"));
    CPPL_CHECK(is(sum[1], Form::Apply, "@N"));
    CPPL_CHECK(sum[1][0].form == Form::Conditional);
    CPPL_CHECK(sum[1][0][0].form == Form::Index);
    CPPL_CHECK_EQ(sum[1].offset, text.find("@N(s"));
    CPPL_CHECK_EQ(sum[1][0].offset, text.find("s[i]"));
    CPPL_CHECK(same(math::parse_argument("@Z((n))"), value));
    CPPL_CHECK(same(math::parse_argument("@Z(f(n).g)")[0], math::parse_argument("f(n).g")));

    // The conversion binds as an atom.
    const auto compared = math::parse_argument("@Z(n) == toInt(n)");
    CPPL_CHECK(is(compared, Form::Binary, "=="));
    CPPL_CHECK(is(compared[0], Form::Apply, "@Z"));
    CPPL_CHECK(is(compared[1], Form::Apply, "toInt"));

    const auto empty = argument_failure("@Z()");
    CPPL_CHECK(empty.message.starts_with("expected an expression before ')'"));
    CPPL_CHECK_EQ(empty.offset, std::size_t{3});
    CPPL_CHECK(argument_failure("@N(x, y)").message.starts_with("expected ')' before ','"));
    CPPL_CHECK(argument_failure("@N(x").message.starts_with("expected ')' before 'end of file'"));
    CPPL_CHECK(argument_failure("@Z(007)").message.starts_with("use decimal notation without leading zeros"));
    CPPL_CHECK(argument_failure("@Z(n)[i]").message.starts_with("trailing tokens"));
    CPPL_CHECK(argument_failure("@Z(n).f").message.starts_with("trailing tokens"));
    // Only `@N` and `@Z` convert; other types take no argument list.
    CPPL_CHECK(argument_failure("@Prop(x)").message.starts_with("trailing tokens"));
    CPPL_CHECK(!argument_failure("@Seq<@N>(x)").message.empty());
}

// SPEC: SCHEMA-002. Nested type arguments close at any depth, two adjacent `>`
// close two lists, and a closing `>` separates from a following `=`.
CPPL_TEST(math_types_close_nested_angles_at_any_depth) {
    const auto unit = math::parse("law deep(@Map<@Seq<@N>, @Set<@Fn<@Z, @N>>> m) proves(m == m);");
    CPPL_CHECK_EQ(unit.parts.size(), std::size_t{1});
    const auto& map = unit[0][0][0][0];
    CPPL_CHECK(is(map, Form::Type, "@Map"));
    CPPL_CHECK_EQ(map.parts.size(), std::size_t{2});
    CPPL_CHECK(is(map[0], Form::Type, "@Seq"));
    CPPL_CHECK(is(map[0][0], Form::Type, "@N"));
    CPPL_CHECK(is(map[1], Form::Type, "@Set"));
    CPPL_CHECK(is(map[1][0], Form::Type, "@Fn"));
    CPPL_CHECK_EQ(map[1][0].parts.size(), std::size_t{2});
    CPPL_CHECK(is(map[1][0][1], Form::Type, "@N"));

    for (const std::string_view text :
         {"@def same(@Seq<@Seq<@N>> s) : @Seq<@Seq<@N>>= s;", "@def same(@N n, @Fin<n> i) : @Fin<n>= i;",
          "@def same(@N n, @Fin<n + @N(1)> i) : @Fin<n + @N(1)> = i;"}) {
        const auto definition = math::parse(text);
        CPPL_CHECK(definition[0].form == Form::Definition);
        CPPL_CHECK(name(definition[0][2], text.contains("Seq") ? "s" : "i"));
    }
    // A top-level index stops before a relational operator.
    CPPL_CHECK(!unit_failure("@def bad(@N a, @N b, @Fin<a > b> i) : @N = a;").message.empty());

    // Only the listed at-words are types; an unknown one is refused at itself.
    for (const std::string_view type : {"@Q", "@R", "@Real", "@"}) {
        const std::string text = "law l(" + std::string(type) + " x) proves(x == x);";
        const auto failure = unit_failure(text);
        CPPL_CHECK(failure.message.starts_with("unknown mathematical type " + std::string(type)));
        CPPL_CHECK_EQ(failure.offset, text.find('@'));
    }
}

// SPEC: SCHEMA-027. Numerals are decimal without leading zeros and at most
// 256 digits; a sign is an operator, also inside a conversion.
CPPL_TEST(math_numerals_and_signs) {
    const auto negative = math::parse_argument("@Z(-3)");
    CPPL_CHECK(is(negative, Form::Apply, "@Z"));
    CPPL_CHECK(is(negative[0], Form::Unary, "-"));
    CPPL_CHECK(is(negative[0][0], Form::Number, "3"));
    const auto outside = math::parse_argument("-@Z(3)");
    CPPL_CHECK(is(outside, Form::Unary, "-"));
    CPPL_CHECK(is(outside[0], Form::Apply, "@Z"));
    CPPL_CHECK(is(math::parse_argument("@N(0)")[0], Form::Number, "0"));
    const std::string widest(256, '9');
    CPPL_CHECK(is(math::parse_argument("@N(" + widest + ")")[0], Form::Number, widest));
    const auto wide = argument_failure("@N(" + widest + "9)");
    CPPL_CHECK(wide.message.starts_with("math token limit"));
    CPPL_CHECK_EQ(wide.offset, std::size_t{3});
    const auto zeros = argument_failure("@N(00)");
    CPPL_CHECK(zeros.message.starts_with("use decimal notation without leading zeros"));
    CPPL_CHECK_EQ(zeros.offset, std::size_t{3});
    CPPL_CHECK(argument_failure("@N(0x1)").message.starts_with("expected ')' before 'x1'"));
    CPPL_CHECK(argument_failure("@N(1u)").message.starts_with("expected ')' before 'u'"));
    CPPL_CHECK(argument_failure("@N(1'0)").message.starts_with("invalid math token"));
}

// A two-argument call keeps one shape whatever its name: `pair(a, b)` is an
// Apply named `pair` with one List of two parts (RFC 0064 asks for exactly it).
CPPL_TEST(math_calls_keep_one_shape) {
    const auto pair = math::parse_argument("pair(a, f(b))");
    CPPL_CHECK(is(pair, Form::Apply, "pair"));
    CPPL_CHECK_EQ(pair.parts.size(), std::size_t{1});
    CPPL_CHECK(pair[0].form == Form::List);
    CPPL_CHECK_EQ(pair[0].parts.size(), std::size_t{2});
    CPPL_CHECK(name(pair[0][0], "a"));
    CPPL_CHECK(is(pair[0][1], Form::Apply, "f"));
    CPPL_CHECK(same(pair, math::parse_argument("pair((a), (f(b)))")));
}

// SPEC: FORALL-003
CPPL_TEST(math_connectives_bind_in_the_specified_order) {
    const auto order = math::parse_argument("a && b || c ==> d <==> e");
    CPPL_CHECK(is(order, Form::Binary, "<==>"));
    CPPL_CHECK(is(order[0], Form::Binary, "==>"));
    CPPL_CHECK(is(order[0][0], Form::Binary, "||"));
    CPPL_CHECK(is(order[0][0][0], Form::Binary, "&&"));
    CPPL_CHECK(name(order[1], "e"));
    const auto right = math::parse_argument("a ==> b ==> c");
    CPPL_CHECK(name(right[0], "a"));
    CPPL_CHECK(is(right[1], Form::Binary, "==>"));
    const auto tighter = math::parse_argument("a <==> b ==> c");
    CPPL_CHECK(is(tighter, Form::Binary, "<==>"));
    CPPL_CHECK(is(tighter[1], Form::Binary, "==>"));
    const auto looser = math::parse_argument("a ==> b <==> c");
    CPPL_CHECK(is(looser, Form::Binary, "<==>"));
    CPPL_CHECK(is(looser[0], Form::Binary, "==>"));
    const auto choice = math::parse_argument("p ==> q ? x : y");
    CPPL_CHECK(choice.form == Form::Conditional);
    CPPL_CHECK(is(choice[0], Form::Binary, "==>"));
    const auto relations = math::parse_argument("a < b ==> c > d");
    CPPL_CHECK(is(relations[0], Form::Binary, "<"));
    CPPL_CHECK(is(relations[1], Form::Binary, ">"));
    CPPL_CHECK(is(math::parse_argument("!a == b"), Form::Binary, "=="));
    CPPL_CHECK(is(math::parse_argument("(a <==> b) <==> c")[0], Form::Binary, "<==>"));
    CPPL_CHECK(is(math::parse_argument("a <==> (b <==> c)")[1], Form::Binary, "<==>"));
}

// SPEC: FORALL-003
CPPL_TEST(math_equivalence_chain_asks_for_parentheses) {
    for (const std::string_view text :
         {"a <==> b <==> c", "a <==> b ==> c <==> d", "forall(@N x){x == x <==> a <==> b}", "p ? a : b <==> c <==> d",
          "f(a <==> b <==> c, d)", "match(t){A => a <==> b <==> c}", "lambda(@N x){a <==> b <==> c}",
          "s[a <==> b <==> c]"}) {
        const auto failure = argument_failure(text);
        CPPL_CHECK(failure.message.starts_with("'<==>' does not associate: parenthesize one side of the chain"));
        CPPL_CHECK_EQ(failure.offset, text.rfind("<==>"));
    }
    const std::string law = "law l(@Prop a, @Prop b) expects(a <==> b <==> a) proves(a);";
    CPPL_CHECK_EQ(unit_failure(law).offset, law.rfind("<==>"));
}

// SPEC: SCHEMA-099
// A concrete Law (GRAMMAR.md 3.1, `concrete-law`) also divides, and `Eq<T>(a, b)`
// is its equality. A mathematical Law has neither.
CPPL_TEST(math_concrete_law_divides_and_writes_the_type_of_an_equality) {
    const std::string divided = "law l(@Z a, @Z b) expects (b != 0) proves (a - a / b * b == a % b);";
    const auto unit = math::parse_concrete(divided);
    CPPL_CHECK_EQ(unit.parts.size(), std::size_t{1});
    const auto& conclusion = unit[0][2];
    CPPL_CHECK(is(conclusion, Form::Binary, "=="));
    CPPL_CHECK(is(conclusion[1], Form::Binary, "%"));
    CPPL_CHECK(is(conclusion[0], Form::Binary, "-"));
    // `/` and `*` associate to the left at one priority.
    CPPL_CHECK(is(conclusion[0][1], Form::Binary, "*"));
    CPPL_CHECK(is(conclusion[0][1][0], Form::Binary, "/"));
    // SCHEMA-037. The refusal names the total operation to write instead.
    CPPL_CHECK_EQ(unit_failure(divided).message,
                  std::string("a mathematical Law divides with 'truncDiv' over @Z and 'natDiv' over @N, not with '/' "
                              "(SCHEMA-037)"));
    CPPL_CHECK_EQ(unit_failure(divided).offset, divided.find('/'));
    const std::string remainder = "law l(@N a, @N b) proves (a % b == a);";
    CPPL_CHECK(unit_failure(remainder).message.starts_with("a mathematical Law takes a remainder with 'truncMod'"));
    CPPL_CHECK_EQ(unit_failure(remainder).offset, remainder.find('%'));

    const std::string typed = "law l(@Seq<@Z> s, @Seq<@Z> t) proves (Eq<@Seq<@Z>>(s, t) ==> Eq<@N>(size(s), size(t)));";
    const auto equality = math::parse_concrete(typed);
    CPPL_CHECK(same(equality, math::parse("law l(@Seq<@Z> s, @Seq<@Z> t) proves (s == t ==> size(s) == size(t));")));
    CPPL_CHECK(!unit_failure(typed).message.empty());

    // A line comment stays one beside the operator, and `/*` stays no token.
    CPPL_CHECK(same(math::parse_concrete("law l(@Z a) proves (a == a); // a / b"),
                    math::parse("law l(@Z a) proves (a == a);")));
    std::size_t comment = 0;
    try {
        (void)math::parse_concrete("law l(@Z a) proves (a /* b */ == a);");
    } catch (const math::Error& error) {
        comment = error.offset;
    }
    CPPL_CHECK_EQ(comment, std::size_t{22});
    bool refused = false;
    try {
        (void)math::parse_concrete("law l(@Z a) proves (Eq<@Z>(a));");
    } catch (const math::Error& error) {
        refused = std::string_view(error.what()).starts_with("'Eq' compares two values");
    }
    CPPL_CHECK(refused);
}

// SPEC: FORALL-003
CPPL_TEST(math_fragment_has_no_other_spelling_of_the_connectives) {
    // `->` scans as `-` and `>`, so the `>` stands where an operand must start.
    for (const std::string_view text :
         {"a -> b", "a <-> b", "a->b", "a<->b", "(a ==> b) -> c", "a <==> b <-> c", "forall(@N x){x == x -> a}",
          "f(a -> b)", "s[a <-> b]", "p ? a -> b : c", "match(t){A => a -> b}", "!(a -> b)"}) {
        const auto failure = argument_failure(text);
        CPPL_CHECK(failure.message.starts_with("expected name before '>'"));
        CPPL_CHECK_EQ(failure.offset, text.find("->") + 1);
    }
    for (const std::string text :
         {"law l(@Prop a, @Prop b) expects(a) proves(a -> b);", "law l(@Prop a, @Prop b) expects(a -> b) proves(b);",
          "law l(@Prop a, @Prop b) expects(h : a <-> b, a) proves(b);",
          "@def d(@Prop a, @Prop b) : @Prop = a -> b;\nlaw l(@Prop a) proves(a ==> a);"}) {
        const auto failure = unit_failure(text);
        CPPL_CHECK(failure.message.starts_with("expected name before '>'"));
        CPPL_CHECK_EQ(failure.offset, text.find("->") + 1);
    }
    // The tokens `-` and `>` keep their own meanings beside the connectives.
    const auto minus = math::parse_argument("a - b > c ==> d");
    CPPL_CHECK(is(minus, Form::Binary, "==>"));
    CPPL_CHECK(is(minus[0], Form::Binary, ">"));
    CPPL_CHECK(is(minus[0][0], Form::Binary, "-"));
    const auto negated = math::parse_argument("a <==> -b > c");
    CPPL_CHECK(is(negated, Form::Binary, "<==>"));
    CPPL_CHECK(is(negated[1], Form::Binary, ">"));
    CPPL_CHECK(is(negated[1][0], Form::Unary, "-"));
}

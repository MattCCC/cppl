// SPEC: ARITH-019.
// Which second arguments of `__builtin_expect` the bridge reads a call for: an
// integer constant expression, asked of Clang where the text writes it, and no
// other. The expectations a program can give are `e2e_builtin_expect` and
// `negative_builtin_expect`; these are what only the bridge sees, a text with
// macros, a text that reads its own lines, an answer that says nothing of the
// question, language extensions, and a call too large to follow.
#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/testing/test.hpp"

#include <algorithm>
#include <cstddef>
#include <iterator>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

namespace {

using cppl::clangbridge::Call;
using cppl::clangbridge::Diagnostic;
using cppl::clangbridge::Expr;
using cppl::clangbridge::Function;
using cppl::clangbridge::ParseRequest;
using cppl::clangbridge::Severity;
using cppl::clangbridge::TranslationUnit;
using cppl::clangbridge::Unsupported;

// A request that verifies `f`, which `content` defines, and `g`, where it
// defines that too.
ParseRequest request_for(std::string content) {
    ParseRequest request;
    request.path = "expectations.cpp";
    request.arguments = {"-x", "c++", "-std=c++20", "-nostdinc++", "--target=x86_64-unknown-linux-gnu"};
    request.content = std::move(content);
    for (const std::string_view marker : {"f(long x", "g(long x"}) {
        const std::size_t at = request.content->find(marker);
        if (at != std::string::npos) {
            request.selection.offsets.push_back(at);
            request.selection.verified_offsets.push_back(at);
        }
    }
    return request;
}

std::string expecting(std::string_view expectation) {
    return "long f(long x) { return __builtin_expect(x, " + std::string(expectation) + "); }\n";
}

// Why the body of `f`, or the last argument of the call it returns, states no
// value, and nothing where it states one.
std::string refusal(const TranslationUnit& unit) {
    const auto function = std::ranges::find(unit.functions, "f", &Function::name);
    const std::optional<Expr> returned = function != unit.functions.end() ? function->returned_value : std::nullopt;
    if (!returned.has_value()) {
        return "no value was read";
    }
    const Expr* value = &*returned;
    if (const auto* call = std::get_if<Call>(&value->node); call != nullptr && !call->arguments.empty()) {
        value = &call->arguments.back();
    }
    const auto* unsupported = std::get_if<Unsupported>(&value->node);
    return unsupported != nullptr ? unsupported->reason : std::string();
}

std::vector<Diagnostic> errors_of(const TranslationUnit& unit) {
    std::vector<Diagnostic> errors;
    std::ranges::copy_if(unit.diagnostics, std::back_inserter(errors),
                         [](const Diagnostic& diagnostic) { return diagnostic.severity == Severity::Error; });
    return errors;
}

// Whether the body of `f` is read as a value and the unit is not refused.
bool admitted(const std::string& content) {
    const auto parsed = cppl::clangbridge::parse(request_for(content));
    return parsed.has_value() && !parsed->has_errors && refusal(*parsed).empty();
}

bool names_the_rule(const std::string& reason) {
    return reason.contains("the second argument of '__builtin_expect'") && reason.contains("ARITH-019");
}

} // namespace

// SPEC: ARITH-019
CPPL_TEST(a_constant_is_an_expectation_and_what_only_folds_is_none) {
    CPPL_CHECK(admitted(expecting("1")));
    CPPL_CHECK(admitted(expecting("(true)")));
    CPPL_CHECK(admitted(expecting("2 - 1")));
    CPPL_CHECK(admitted("constexpr int next(int y) { return y + 1; }\n" + expecting("next(0)")));
    CPPL_CHECK(!admitted(expecting("2147483647 + 1")));
    CPPL_CHECK(!admitted(expecting("x")));
}

// SPEC: ARITH-019. Each expectation is asked about by itself: the refusal
// stands at the one that is no constant, and the unit has no other.
CPPL_TEST(the_refusal_stands_at_the_expectation_it_is_about) {
    const auto parsed = cppl::clangbridge::parse(
        request_for(expecting("2 - 1") + "long g(long x) { return __builtin_expect(x, 1 << 40); }\n"));
    CPPL_CHECK(parsed.has_value());
    CPPL_CHECK(parsed->has_errors);
    const std::vector<Diagnostic> errors = errors_of(*parsed);
    CPPL_CHECK_EQ(errors.size(), std::size_t{1});
    CPPL_CHECK(names_the_rule(errors.front().message));
    CPPL_CHECK_EQ(errors.front().location.line, 2U);
    CPPL_CHECK_EQ(errors.front().location.column, 45U);
}

// SPEC: ARITH-019. The driver hands on preprocessed text, which has no macro.
// In a text that has some, an expectation between its comma and its parenthesis
// is asked about with what the macros in it stand for. One that a macro begins
// or whose call a macro closes is not: what stands in the text there is another
// expression, here `3` for a hint that overflows and `2147483647 + 1 * 0` for
// `2147483647 + 1`.
CPPL_TEST(an_expectation_a_macro_begins_or_closes_is_not_asked_about) {
    CPPL_CHECK(admitted("#define ONE 1\n" + expecting("2 - ONE")));
    CPPL_CHECK(!admitted("#define ONE 1\n" + expecting("2147483647 + ONE")));
    const std::vector<std::string> contents{
        "#define TWO 2\n" + expecting("TWO - 1"),
        "#define EXPECT(e, c) __builtin_expect(e, c)\nlong f(long x) { return EXPECT(x, 2 - 1); }\n",
        "#define EXPECT(e) __builtin_expect(e, 2147483647 + 1)\nlong g(long x, long y) { return x + y; }\n"
        "long f(long x) { return g(0, EXPECT(3)); }\n",
        "#define E * 0\n#define END )\n#define EN E\nlong f(long x) { return __builtin_expect(x, 2147483647 + 1 END; "
        "}\n"};
    for (const std::string& content : contents) {
        const auto parsed = cppl::clangbridge::parse(request_for(content));
        CPPL_CHECK(parsed.has_value());
        CPPL_CHECK(names_the_rule(refusal(*parsed)));
    }
}

// SPEC: ARITH-019. A program can read the line and the column of its own text,
// so the question must not move the text after it: where `kHere` had another
// value there than in the program, the hint that overflows would be a constant.
CPPL_TEST(the_question_leaves_every_line_and_column_as_it_was) {
    const std::string first = "long g(long x) { return __builtin_expect(x, 2 - 1); } constexpr int kHere = ";
    const std::string column = std::to_string(first.size() + 1);
    CPPL_CHECK(!admitted(first + "__builtin_COLUMN();\n" + expecting("2147483647 + (kHere == " + column + ")")));
    CPPL_CHECK(admitted(first + "__builtin_COLUMN();\n" + expecting("2147483647 + (kHere != " + column + ")")));
    const std::string split = "long g(long x) { return __builtin_expect(x, 2\n\n - 1); }\nconstexpr int kHere = ";
    CPPL_CHECK(!admitted(split + "__builtin_LINE();\n" + expecting("2147483647 + (kHere == 4)")));
    CPPL_CHECK(admitted(split + "__builtin_LINE();\n" + expecting("2147483647 + (kHere != 4)")));
}

// SPEC: ARITH-019. Clang's error may stand outside every question, here because
// it stops at a limit of errors. It then says nothing of any, and no expectation
// is taken for a constant.
CPPL_TEST(an_error_outside_every_question_answers_none) {
    ParseRequest request =
        request_for(expecting("2147483647 + 1") + "long g(long x) { return __builtin_expect(x, 1 << 40); }\n");
    request.arguments.emplace_back("-ferror-limit=1");
    const auto parsed = cppl::clangbridge::parse(request);
    CPPL_CHECK(parsed.has_value());
    const std::vector<Diagnostic> errors = errors_of(*parsed);
    CPPL_CHECK_EQ(errors.size(), std::size_t{2});
    CPPL_CHECK(names_the_rule(errors.back().message));
}

// SPEC: ARITH-019. A property of a class is read by a call of a function the
// expression does not show.
CPPL_TEST(a_property_is_no_member_that_is_read) {
    const std::string value = "\nconstexpr Asked kAsked{};\n" + expecting("kAsked.value");
    CPPL_CHECK(admitted("struct Asked { int value; };" + value));
    ParseRequest request = request_for(
        "struct Asked {\n    constexpr int at() const { return __builtin_is_constant_evaluated() ? 1 : 2147483647; }\n"
        "    __declspec(property(get = at)) int value;\n};" +
        value);
    request.arguments.emplace_back("-fdeclspec");
    const auto parsed = cppl::clangbridge::parse(request);
    CPPL_CHECK(parsed.has_value());
    CPPL_CHECK(names_the_rule(refusal(*parsed)));
}

// SPEC: ARITH-019. A comparison of complex numbers, or of vectors, gives
// integers and computes in floating point.
CPPL_TEST(a_complex_number_and_a_vector_are_computed_with_in_floating_point) {
    const std::vector<std::string> contents{
        "constexpr _Complex double kOne = 1.0;\n" + expecting("kOne == kOne"),
        "typedef float Four __attribute__((vector_size(16)));\nconstexpr Four kOnes{1, 1, 1, 1};\n" +
            expecting("(kOnes == kOnes)[0]")};
    for (const std::string& content : contents) {
        const auto parsed = cppl::clangbridge::parse(request_for(content));
        CPPL_CHECK(parsed.has_value());
        CPPL_CHECK(refusal(*parsed).contains("it computes in floating point"));
    }
}

// SPEC: ARITH-019. What an expectation calls is followed to a bound.
CPPL_TEST(an_expectation_too_large_to_follow_is_refused) {
    std::string sum = "1";
    for (int term = 0; term < 40; ++term) {
        sum += " + 1";
    }
    CPPL_CHECK(admitted(expecting(sum)));
    for (int term = 0; term < 2100; ++term) {
        sum += " + 1";
    }
    const auto parsed = cppl::clangbridge::parse(request_for(expecting(sum)));
    CPPL_CHECK(parsed.has_value());
    CPPL_CHECK(names_the_rule(refusal(*parsed)));
}

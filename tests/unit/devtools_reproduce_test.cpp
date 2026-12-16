// The line reducer, over predicates that stand in for the compiler.

#include "cppl/devtools/reproduce.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <string>

using namespace cppl::devtools;

namespace {

std::string numbered(std::size_t lines) {
    std::string text;
    for (std::size_t line = 0; line < lines; ++line) {
        text += "line " + std::to_string(line) + ";\n";
    }
    return text;
}

} // namespace

CPPL_TEST(only_the_lines_that_matter_are_left) {
    const Reduction reduction = reduce_lines(
        numbered(40), [](const std::string& text) { return text.contains("line 3;") && text.contains("line 31;"); },
        500);
    CPPL_CHECK_EQ(reduction.text, "line 3;\nline 31;\n");
    CPPL_CHECK_EQ(reduction.lines_before, 40u);
    CPPL_CHECK_EQ(reduction.lines_after, 2u);
}

CPPL_TEST(the_attempts_are_never_exceeded_and_the_result_still_holds) {
    for (const std::size_t limit : {0u, 1u, 5u, 32u}) {
        std::size_t asked = 0;
        const auto keeps = [&](const std::string& text) {
            ++asked;
            return text.contains("line 17;");
        };
        const Reduction reduction = reduce_lines(numbered(64), keeps, limit);
        CPPL_CHECK(asked <= limit);
        CPPL_CHECK_EQ(reduction.attempts, asked);
        CPPL_CHECK(reduction.text.contains("line 17;"));
    }
}

CPPL_TEST(a_source_that_needs_every_line_is_left_as_it_is) {
    const std::string source = numbered(7) + "no newline at the end";
    const Reduction reduction = reduce_lines(source, [](const std::string&) { return false; }, 500);
    CPPL_CHECK_EQ(reduction.text, source);
    CPPL_CHECK_EQ(reduction.lines_after, 8u);
}

CPPL_TEST(nothing_but_blank_lines_is_never_tried) {
    const Reduction reduction = reduce_lines("\n\nx\n\n", [](const std::string&) { return true; }, 500);
    CPPL_CHECK_EQ(reduction.text, "x\n");
    CPPL_CHECK(reduce_lines("", [](const std::string&) { return true; }, 500).text.empty());
}

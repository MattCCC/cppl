// The words the specification gives a C++L meaning, as the frontend lists them
// (compiler/frontend/include/cppl/frontend/words.hpp), checked against the
// lists SPEC.md itself writes, so the two cannot drift apart.

#include "cppl/frontend/words.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <fstream>
#include <ios>
#include <set>
#include <sstream>
#include <string>
#include <string_view>

namespace {

std::string spec() {
    std::ifstream stream(CPPL_TEST_SPEC, std::ios::binary);
    if (!stream) {
        ::cppl::testing::fail(__FILE__, __LINE__, "could not read SPEC.md");
    }
    std::ostringstream buffer;
    buffer << stream.rdbuf();
    return buffer.str();
}

// The words of the first ```text block after `heading`, one per line.
std::set<std::string> listed_after(const std::string& text, const std::string& heading) {
    std::set<std::string> words;
    const std::size_t at = text.find(heading);
    if (at == std::string::npos) {
        ::cppl::testing::fail(__FILE__, __LINE__, "no '" + heading + "' in SPEC.md");
        return words;
    }
    const std::string open = "```text\n";
    const std::size_t begin = text.find(open, at);
    const std::size_t end = text.find("```", begin + open.size());
    std::istringstream block(text.substr(begin + open.size(), end - begin - open.size()));
    for (std::string line; std::getline(block, line);) {
        if (!line.empty()) {
            words.insert(line);
        }
    }
    return words;
}

} // namespace

CPPL_TEST(every_word_the_specification_lists_is_a_cppl_word) {
    const std::string text = spec();
    std::set<std::string> expected;
    for (const char* heading : {"# 3. Contextual C++L words", "[WORD-001]", "[WORD-002]"}) {
        const std::set<std::string> words = listed_after(text, heading);
        CPPL_CHECK(!words.empty());
        expected.insert(words.begin(), words.end());
    }
    // WORD-010 names both uses of by and the case-omission spelling.
    CPPL_CHECK(text.find("[WORD-010] `by` also separates a memory request from its evidence (TRUSTED-010).\n"
                         "Otherwise `omit` and `by` have special meaning only in a case omission") !=
               std::string::npos);
    expected.insert({"omit", "by"});

    std::set<std::string> listed;
    for (const std::string_view word : cppl::frontend::cppl_words()) {
        CPPL_CHECK(listed.insert(std::string(word)).second);
    }
    CPPL_CHECK(listed == expected);
}

// SPEC: CXX-002, WORD-006. These names disappear before ordinary C++ parsing.
CPPL_TEST(formal_identifiers_follow_the_selected_cpp_standard) {
    using cppl::frontend::is_cpp_keyword;
    for (const auto* name : {"alignas", "alignof", "char16_t", "char32_t", "constexpr", "decltype", "noexcept",
                             "nullptr", "static_assert", "thread_local"}) {
        CPPL_CHECK(!is_cpp_keyword(name, 199711));
        CPPL_CHECK(is_cpp_keyword(name, 201103));
        CPPL_CHECK(is_cpp_keyword(name, 202400));
    }
    for (const auto* name : {"concept", "requires", "consteval", "char8_t", "co_await"}) {
        CPPL_CHECK(!is_cpp_keyword(name, 201703));
        CPPL_CHECK(is_cpp_keyword(name, 202002));
        CPPL_CHECK(is_cpp_keyword(name, 202400));
    }
    CPPL_CHECK(is_cpp_keyword("class", 199711));
    CPPL_CHECK(is_cpp_keyword("and", 199711));
    CPPL_CHECK(!is_cpp_keyword("verified", 202400));
}

CPPL_TEST(a_word_is_a_cppl_word_only_as_spelled) {
    CPPL_CHECK(cppl::frontend::is_cppl_word("law"));
    CPPL_CHECK(cppl::frontend::is_cppl_word("contradiction"));
    CPPL_CHECK(cppl::frontend::is_cppl_word("result"));
    CPPL_CHECK(!cppl::frontend::is_cppl_word("Law"));
    CPPL_CHECK(!cppl::frontend::is_cppl_word("laws"));
    // An arm label is a C++L word only in an arm (WORD-005).
    CPPL_CHECK(!cppl::frontend::is_cppl_word("none"));
    CPPL_CHECK(!cppl::frontend::is_cppl_word(""));
}

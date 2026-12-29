// The frontend reads preprocessed text, so positions come from line markers and
// literals must never be mistaken for code.

#include "cppl/frontend/token.hpp"
#include "cppl/source/line_directive.hpp"
#include "cppl/source/location.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace {

using cppl::frontend::Token;
using cppl::frontend::TokenKind;
using cppl::frontend::TokenStream;

const Token* find(const TokenStream& stream, std::string_view text) {
    for (const Token& token : stream.tokens()) {
        if (token.text == text) {
            return &token;
        }
    }
    return nullptr;
}

} // namespace

// SPEC: CXXTYPE-008, WORD-009
CPPL_TEST(domain_tokens_in_code_and_replacement_lists) {
    const std::string text = "#define TYPE(N) @N\n"
                             "#include <@Z>\n"
                             "// @Seq\n"
                             "R\"abc(@Set)abc\" \"@Map\" /* @Z */ @ Z @Not @MapType\n"
                             "@Z a; @Se\\\nq<int> b;";
    const std::vector<std::size_t> offsets{text.find("@N"), text.find("@Z a"), text.find("@Se\\")};
    CPPL_CHECK(cppl::frontend::domain_offsets(text) == offsets);
}

// SPEC: SCHEMA-001, CXXTYPE-008
CPPL_TEST(mathematical_markers_are_whole_preprocessing_words) {
    const std::string text = "@def id(@Type T,T x):T=x; @inductive C { A; } @structure S(@Type T) { @Fn<T,T> f; } "
                             "@quotient Q @lift f @Instance @defn @ type @ Type /* @Type */ \"@Fn\"";
    const std::vector<std::size_t> offsets{text.find("@def"),
                                           text.find("@Type"),
                                           text.find("@inductive"),
                                           text.find("@structure"),
                                           text.find("@Type", text.find("@structure")),
                                           text.find("@Fn"),
                                           text.find("@quotient"),
                                           text.find("@lift"),
                                           text.find("@Instance")};
    CPPL_CHECK(cppl::frontend::domain_offsets(text) == offsets);
}

// SPEC: CXXTYPE-008
CPPL_TEST(domain_offsets_preserve_physical_positions_across_splices) {
    const std::string text = "// @N\r@\\  \t\r\nZ a;\r@Ma\\ \np<K,V> b;\n"
                             "// a continued comment \\ \n@Set\n@Seq<X> c;";
    const std::vector<std::size_t> offsets{text.find("@\\"), text.find("@Ma"), text.find("@Seq")};
    CPPL_CHECK(cppl::frontend::domain_offsets(text) == offsets);
}

// SPEC: CXXTYPE-008
CPPL_TEST(trigraphs_precede_line_splices_only_when_enabled) {
    const std::string text = "?"
                             "?=define TYPE @?"
                             "?/\r\nZ\n"
                             "// continued ?"
                             "?/\n@Set\n@Ma?"
                             "?/ \np<int,int> x;\n@Seq<int> y;";
    const std::vector<std::size_t> enabled{text.find("@?"), text.find("@Ma"), text.find("@Seq")};
    const std::vector<std::size_t> disabled{text.find("@Set"), text.find("@Seq")};
    CPPL_CHECK(cppl::frontend::domain_offsets(text, true) == enabled);
    CPPL_CHECK(cppl::frontend::domain_offsets(text) == disabled);
}

// SPEC: CXXTYPE-008. A text is passed over unread only where no `@` of it may
// begin a domain. The one domain of each of these texts is found, whole or
// spliced, beside each `@` of ordinary C++.
CPPL_TEST(the_only_domain_of_a_text_is_found) {
    const std::string plain = "// @param x @\n[[deprecated(\"a@b\")]] int f(); @interface\n/* @\\param @Zed */\n";
    CPPL_CHECK(cppl::frontend::domain_offsets(plain).empty());
    CPPL_CHECK(cppl::frontend::domain_offsets(plain, true).empty());

    const std::vector<std::string> domains = {"@Z", "@\\\nZ", "@Ma\\ \np", "@def", "@Ty\\\r\npe"};
    for (const std::string& domain : domains) {
        const std::vector<std::size_t> first{0};
        CPPL_CHECK(cppl::frontend::domain_offsets(domain) == first);
        CPPL_CHECK(cppl::frontend::domain_offsets(std::string(domain).append(" a;\n").append(plain), true) == first);
    }
    const std::string trigraph = "@Se?"
                                 "?/\nq<int> a;";
    CPPL_CHECK(cppl::frontend::domain_offsets(trigraph, true) == std::vector<std::size_t>{0});
    CPPL_CHECK(cppl::frontend::domain_offsets(trigraph).empty());
}

// SPEC: CXXTYPE-008
CPPL_TEST(domain_tokens_in_directive_arguments) {
    const std::string text = "#if SELECT(@Z)\n#elif SELECT(@Map)\n#endif\n"
                             "#include HEADER(@Seq)\n#include <@N>\n#include \"@Set\"\n";
    const std::vector<std::size_t> offsets{text.find("@Z"), text.find("@Map"), text.find("@Seq")};
    CPPL_CHECK(cppl::frontend::domain_offsets(text) == offsets);
}

// SPEC: CXXTYPE-008, WORD-009
CPPL_TEST(header_names_are_not_domain_tokens_but_directive_arguments_are) {
    const std::string text = "%:include <dir/@Z>\n"
                             "%:if __has_include ( <@N> ) && SELECT(@Map)\n"
                             "#elif __has_include_next(<@Seq>) || __has_include(HEADER(@Set))\n"
                             "#if __has_embed(<@Z> limit(PICK(@N)))\n"
                             "#embed <path/@Set> prefix(@Seq)\n"
                             "%:define ARG @Z\n#pragma message(PRINT(@Map))\n";
    const std::vector<std::size_t> offsets{text.find("@Map"),  text.find("@Set"), text.find("@N)"),
                                           text.find("@Seq)"), text.find("@Z\n"), text.rfind("@Map")};
    CPPL_CHECK(cppl::frontend::domain_offsets(text) == offsets);
}

// SPEC: ERASE-017, ERASE-018. The preprocessor's spelling and
// the restored directive agree on every byte in a filename.
CPPL_TEST(marker_paths_round_trip_through_one_directive) {
    for (unsigned byte = 1; byte <= 255; ++byte) {
        const auto path = std::string("part/") + static_cast<char>(byte) + "77.cpp";
        const auto marker = cppl::source::line_directive(81, path);
        CPPL_CHECK_EQ(marker.find_first_of("\r\n"), marker.size() - 1);
        CPPL_CHECK_EQ(marker.back(), '\n');
        const auto text = marker + "int name;\n";
        const auto stream = cppl::frontend::lex(text, "unit.cpp");
        CPPL_CHECK_EQ(stream.directives().size(), std::size_t{1});
        const auto* name = find(stream, "name");
        CPPL_CHECK(name != nullptr);
        CPPL_CHECK_EQ(stream.location_of(*name).line, 81u);
        CPPL_CHECK_EQ(stream.location_of(*name).file, path);
    }
    CPPL_CHECK(cppl::source::line_directive(1, {}).empty());
    CPPL_CHECK(cppl::source::line_directive(0, "test.cpp").empty());
    CPPL_CHECK_EQ(cppl::source::line_directive(2, "?\t?"), std::string("#line 2 \"\\077\\011\\077\"\n"));
}

// SPEC: ERASE-017, ERASE-018. Distinct filenames can look alike
// when escapes are stripped or interpreted more than once.
CPPL_TEST(marker_paths_are_decoded_exactly_once) {
    const std::string text = R"cpp(# 1 "main.cpp"
# 18 "\305\274\t\n\\301\".hpp" 1 3
int first;
# 20 "305274tn\\301\".hpp" 2
int second;
# 21 "raw\400\unknown.hpp"
int third;
)cpp";
    const auto stream = cppl::frontend::lex(text, "main.cpp");
    const auto* first = find(stream, "first");
    const auto* second = find(stream, "second");
    const auto* third = find(stream, "third");
    CPPL_CHECK(first && second && third);
    CPPL_CHECK_EQ(stream.location_of(*first).file, std::string("\305\274\t\n\\301\".hpp"));
    CPPL_CHECK_EQ(stream.location_of(*second).file, std::string("305274tn\\301\".hpp"));
    CPPL_CHECK_EQ(stream.location_of(*third).file, std::string("raw\\400\\unknown.hpp"));
    CPPL_CHECK(stream.is_system(first->file));
    CPPL_CHECK(!stream.is_system(second->file));
}

CPPL_TEST(line_markers_give_tokens_their_user_visible_position) {
    const std::string text = "# 1 \"main.cpp\"\n"
                             "int first;\n"
                             "# 10 \"payment.hpp\"\n"
                             "int second;\n";

    const TokenStream stream = cppl::frontend::lex(text, "main.cpp");

    const Token* first = find(stream, "first");
    const Token* second = find(stream, "second");
    CPPL_CHECK(first != nullptr);
    CPPL_CHECK(second != nullptr);

    CPPL_CHECK_EQ(stream.location_of(*first).file, std::string("main.cpp"));
    CPPL_CHECK_EQ(stream.location_of(*first).line, 1u);
    CPPL_CHECK_EQ(stream.location_of(*second).file, std::string("payment.hpp"));
    CPPL_CHECK_EQ(stream.location_of(*second).line, 10u);
}

// SPEC: TU-006, WORD-009
CPPL_TEST(a_logical_directive_keeps_the_physical_source_positions) {
    const std::string text = "%:def\\ \t\r\nine NAME en\\\nsures\nint after;\n";
    const auto stream = cppl::frontend::lex(text, "lines.h");
    CPPL_CHECK_EQ(stream.directives().size(), std::size_t{1});
    const auto spelling = stream.spelling(stream.directives().at(0).span);
    CPPL_CHECK_EQ(cppl::frontend::directive_body(spelling), std::string("define NAME ensures"));
    const auto* after = find(stream, "after");
    CPPL_CHECK(after != nullptr);
    CPPL_CHECK_EQ(stream.location_of(*after).line, 4u);
}

// Source an editor holds is not yet preprocessed: a `#define` continued by a
// backslash is one directive over all its lines, as translation phase 2 splices
// them, and what follows it is code on the line it is written at.
CPPL_TEST(a_directive_runs_on_over_the_lines_a_backslash_continues_it_to) {
    const std::string text = "#define CASES(count) \\\n"
                             "    ((count) == 0 ==> spliced) && \\\r\n"
                             "    ((count) == 1 ==> spliced)\n"
                             "int after;\n";

    const TokenStream stream = cppl::frontend::lex(text, "main.cpp");

    CPPL_CHECK_EQ(stream.directives().size(), std::size_t{1});
    CPPL_CHECK_EQ(stream.directives().front().span.offset, std::size_t{0});
    CPPL_CHECK_EQ(stream.directives().front().span.length, text.find("\nint after"));
    CPPL_CHECK(find(stream, "spliced") == nullptr);
    const Token* after = find(stream, "after");
    CPPL_CHECK(after != nullptr);
    CPPL_CHECK_EQ(stream.location_of(*after).line, 4u);
}

// C++ [lex.pptoken]: the longest sequence of characters that makes a token is
// read, also where nothing stands between it and the next.
CPPL_TEST(the_longest_punctuator_is_read) {
    const std::vector<std::string> longer = {"<<=", ">>=", "->*", "...", "<=>", "::", "->", "++", "--",
                                             "<<",  ">>",  ".*",  "<=",  ">=",  "==", "!=", "&&", "||",
                                             "+=",  "-=",  "*=",  "/=",  "%=",  "^=", "&=", "|=", "##"};
    std::string text;
    std::vector<std::string> written;
    for (const std::string& punctuator : longer) {
        text += "a" + punctuator;
        written.insert(written.end(), {"a", punctuator});
    }
    for (const char character : std::string("{}[]();:?.+-*/%^&|~!=,@$`\\><")) {
        text += "a";
        text += character;
        written.insert(written.end(), {"a", std::string(1, character)});
    }

    const TokenStream stream = cppl::frontend::lex(text, "main.cpp");

    std::vector<std::string> read;
    for (const Token& token : stream.tokens()) {
        if (token.kind != TokenKind::EndOfFile) {
            read.emplace_back(token.text);
        }
    }
    CPPL_CHECK_EQ(read, written);
}

// C++ [lex.digraph], [lex.pptoken]
// SPEC: SRCCOMPAT-001
CPPL_TEST(a_digraph_is_read_as_the_bracket_it_stands_for) {
    const std::string text = "a <% b<:i:> %> c<::d <:::e:> f<::>";

    const TokenStream stream = cppl::frontend::lex(text, "main.cpp");

    std::vector<std::string> read;
    std::vector<std::string> written;
    for (const Token& token : stream.tokens()) {
        if (token.kind == TokenKind::Punctuator) {
            read.emplace_back(token.text);
            written.emplace_back(stream.spelling(token.span));
        }
    }
    CPPL_CHECK_EQ(read, (std::vector<std::string>{"{", "[", "]", "}", "<", "::", "[", "::", "]", "[", "]"}));
    CPPL_CHECK_EQ(written, (std::vector<std::string>{"<%", "<:", ":>", "%>", "<", "::", "<:", "::", ":>", "<:", ":>"}));
}

// C++ [lex.string], [lex.ccon]
CPPL_TEST(a_literal_is_one_token_with_its_encoding_prefix) {
    const std::vector<std::string> prefixes = {"", "u8", "u", "U", "L"};
    const std::vector<std::string> bodies = {"\"a\"", "R\"(b \" c)\"", "'d'"};
    for (const std::string& prefix : prefixes) {
        for (const std::string& body : bodies) {
            const std::string text = std::string("x ").append(prefix).append(body).append(" y");
            const TokenStream stream = cppl::frontend::lex(text, "main.cpp");
            CPPL_CHECK_EQ(stream.tokens().size(), std::size_t{4});
            const Token& literal = stream.tokens().at(1);
            CPPL_CHECK_EQ(std::string(literal.text), prefix + body);
            CPPL_CHECK(literal.kind == (body == "'d'" ? TokenKind::CharLiteral : TokenKind::StringLiteral));
        }
    }
}

CPPL_TEST(text_inside_literals_is_not_code) {
    const std::string text = "const char* message = \"law f(int x) proves (y);\";\n";

    const TokenStream stream = cppl::frontend::lex(text, "main.cpp");

    CPPL_CHECK(find(stream, "ensures") == nullptr);
    CPPL_CHECK(find(stream, "law") == nullptr);

    bool saw_string = false;
    for (const Token& token : stream.tokens()) {
        saw_string = saw_string || token.kind == TokenKind::StringLiteral;
    }
    CPPL_CHECK(saw_string);
}

CPPL_TEST(raw_strings_are_consumed_whole) {
    const std::string text = "auto raw = R\"sql(law x() proves (1);)sql\";\nint after;\n";

    const TokenStream stream = cppl::frontend::lex(text, "main.cpp");

    CPPL_CHECK(find(stream, "ensures") == nullptr);
    CPPL_CHECK(find(stream, "after") != nullptr);
}

CPPL_TEST(comments_are_skipped) {
    const std::string text = "// law commented(int x) proves (x == x);\n"
                             "/* law blocked(int x) proves (x == x); */\n"
                             "int value;\n";

    const TokenStream stream = cppl::frontend::lex(text, "main.cpp");

    CPPL_CHECK(find(stream, "commented") == nullptr);
    CPPL_CHECK(find(stream, "blocked") == nullptr);
    CPPL_CHECK(find(stream, "value") != nullptr);
}

CPPL_TEST(each_comment_passed_over_is_recorded_where_it_is_written) {
    const std::string text = "int a; // after code\n"
                             "const char* s = \"// not a comment\";\n"
                             "/* over\n   two lines */\n"
                             "/* never closed";

    const TokenStream stream = cppl::frontend::lex(text, "main.cpp");

    std::vector<std::string> spelled;
    for (const cppl::source::ByteSpan& comment : stream.comments()) {
        spelled.push_back(text.substr(comment.offset, comment.length));
    }
    CPPL_CHECK_EQ(spelled, (std::vector<std::string>{"// after code", "/* over\n   two lines */", "/* never closed"}));
}

CPPL_TEST(token_spans_address_the_scanned_buffer) {
    const std::string text = "int value = 1;\n";

    const TokenStream stream = cppl::frontend::lex(text, "main.cpp");

    const Token* value = find(stream, "value");
    CPPL_CHECK(value != nullptr);
    CPPL_CHECK_EQ(text.substr(value->span.offset, value->span.length), std::string("value"));
    CPPL_CHECK_EQ(value->column, 5u);
}

CPPL_TEST(a_marker_flagged_three_enters_a_system_header) {
    const std::string text = "# 1 \"main.cpp\"\n"
                             "int mine;\n"
                             "# 1 \"/usr/include/stdio.h\" 1 3 4\n"
                             "int theirs;\n"
                             "# 2 \"main.cpp\" 2\n"
                             "int again;\n";

    const TokenStream stream = cppl::frontend::lex(text, "main.cpp");

    CPPL_CHECK(!stream.is_system(find(stream, "mine")->file));
    CPPL_CHECK(stream.is_system(find(stream, "theirs")->file));
    CPPL_CHECK(!stream.is_system(find(stream, "again")->file));
}

CPPL_TEST(a_file_entered_by_a_marker_knows_the_include_that_entered_it) {
    // What `clang -E` writes for a buffer named by `#line` that includes a
    // header, which includes another.
    const std::string text = "# 1 \"/scratch/copy.cpp\"\n"
                             "# 1 \"<built-in>\" 1\n"
                             "# 1 \"<built-in>\" 3\n"
                             "# 554 \"<built-in>\" 3\n"
                             "# 1 \"<command line>\" 1\n"
                             "# 1 \"<built-in>\" 2\n"
                             "# 1 \"/scratch/copy.cpp\" 2\n"
                             "# 1 \"/work/doc.cpp\"\n"
                             "int before;\n"
                             "\n"
                             "# 1 \"/work/inner.hpp\" 1\n"
                             "\n"
                             "int inner_value;\n"
                             "# 1 \"/work/deep.hpp\" 1\n"
                             "\n"
                             "int deep_value = ;\n"
                             "# 4 \"/work/inner.hpp\" 2\n"
                             "# 4 \"/work/doc.cpp\" 2\n"
                             "int after;\n";

    const TokenStream stream = cppl::frontend::lex(text, "/work/doc.cpp");

    const std::optional<cppl::source::SourceLocation> inner = stream.included_at("/work/inner.hpp");
    CPPL_CHECK(inner.has_value());
    CPPL_CHECK_EQ(inner->file, std::string("/work/doc.cpp"));
    CPPL_CHECK_EQ(inner->line, 3u);

    const std::optional<cppl::source::SourceLocation> deep = stream.included_at("/work/deep.hpp");
    CPPL_CHECK(deep.has_value());
    CPPL_CHECK_EQ(deep->file, std::string("/work/inner.hpp"));
    CPPL_CHECK_EQ(deep->line, 3u);

    // The document itself was entered by no include, and a returning marker
    // records nothing.
    CPPL_CHECK(!stream.included_at("/work/doc.cpp").has_value());
    CPPL_CHECK_EQ(stream.location_of(*find(stream, "after")).line, 4u);
}

CPPL_TEST(tokens_take_the_columns_they_were_written_at) {
    // The preprocessor keeps a line's first column and writes every later run
    // of whitespace, and a comment, as one space.
    const std::string preprocessed = "# 1 \"main.cpp\"\n"
                                     "    refl; frobnicate a;\n"
                                     "int b ;\n";
    TokenStream stream = cppl::frontend::lex(preprocessed, "main.cpp");
    CPPL_CHECK_EQ(find(stream, "frobnicate")->column, 11u);

    stream.use_written_columns([](const std::string& file) -> std::optional<std::string> {
        CPPL_CHECK_EQ(file, std::string("main.cpp"));
        return std::string("    refl;      frobnicate a;\n"
                           "int /* the */ b\t;\n");
    });
    CPPL_CHECK_EQ(find(stream, "refl")->column, 5u);
    CPPL_CHECK_EQ(find(stream, "frobnicate")->column, 16u);
    CPPL_CHECK_EQ(find(stream, "a")->column, 27u);
    CPPL_CHECK_EQ(find(stream, "b")->column, 15u);
}

CPPL_TEST(a_macro_expansion_keeps_its_columns_and_the_line_around_it_is_written) {
    // Matched from the start up to the macro, and from the end back to it.
    const std::string preprocessed = "# 1 \"main.cpp\"\n"
                                     "int x = ((q) * 2) + y;\n";
    TokenStream stream = cppl::frontend::lex(preprocessed, "main.cpp");
    const std::uint32_t expanded = find(stream, "q")->column;

    stream.use_written_columns(
        [](const std::string&) -> std::optional<std::string> { return std::string("int   x = TWICE(q)   +   y;\n"); });
    CPPL_CHECK_EQ(find(stream, "x")->column, 7u);
    CPPL_CHECK_EQ(find(stream, "q")->column, expanded);
    CPPL_CHECK_EQ(find(stream, "+")->column, 22u);
    CPPL_CHECK_EQ(find(stream, "y")->column, 26u);
}

CPPL_TEST(system_headers_and_unreadable_files_keep_their_columns) {
    const std::string preprocessed = "# 1 \"main.cpp\"\n"
                                     "int a; int b;\n"
                                     "# 1 \"/usr/include/stdio.h\" 1 3 4\n"
                                     "int c; int d;\n"
                                     "# 2 \"main.cpp\" 2\n";
    TokenStream stream = cppl::frontend::lex(preprocessed, "main.cpp");

    std::vector<std::string> asked;
    stream.use_written_columns([&asked](const std::string& file) -> std::optional<std::string> {
        asked.push_back(file);
        return std::nullopt;
    });
    // A system header is never read, and a file that cannot be read changes nothing.
    CPPL_CHECK(asked == std::vector<std::string>{"main.cpp"});
    CPPL_CHECK_EQ(find(stream, "b")->column, 12u);
    CPPL_CHECK_EQ(find(stream, "d")->column, 12u);
}

CPPL_TEST(a_line_the_written_file_does_not_spell_keeps_its_columns) {
    // A file changed on disk after preprocessing is not trusted for columns.
    const std::string preprocessed = "# 1 \"main.cpp\"\n"
                                     "int first; int second;\n";
    TokenStream stream = cppl::frontend::lex(preprocessed, "main.cpp");

    stream.use_written_columns([](const std::string&) -> std::optional<std::string> {
        return std::string("long   other;   long   names;\n");
    });
    CPPL_CHECK_EQ(find(stream, "first")->column, 5u);
    CPPL_CHECK_EQ(find(stream, "second")->column, 16u);
}

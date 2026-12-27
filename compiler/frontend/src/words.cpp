#include "cppl/frontend/words.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <span>
#include <string_view>

namespace cppl::frontend {

namespace {

// [lex.key] and the alternative tokens of [lex.digraph] in all supported modes.
constexpr auto kKeywords = std::to_array<std::string_view>({
    "asm",          "auto",      "bool",
    "break",        "case",      "catch",
    "char",         "class",     "const",
    "const_cast",   "continue",  "default",
    "delete",       "do",        "double",
    "dynamic_cast", "else",      "enum",
    "explicit",     "export",    "extern",
    "false",        "float",     "for",
    "friend",       "goto",      "if",
    "inline",       "int",       "long",
    "mutable",      "namespace", "new",
    "operator",     "private",   "protected",
    "public",       "register",  "reinterpret_cast",
    "return",       "short",     "signed",
    "sizeof",       "static",    "static_cast",
    "struct",       "switch",    "template",
    "this",         "throw",     "true",
    "try",          "typedef",   "typeid",
    "typename",     "union",     "unsigned",
    "using",        "virtual",   "void",
    "volatile",     "wchar_t",   "while",
    "and",          "and_eq",    "bitand",
    "bitor",        "compl",     "not",
    "not_eq",       "or",        "or_eq",
    "xor",          "xor_eq",
});

constexpr auto kSince11 = std::to_array<std::string_view>({
    "alignas",
    "alignof",
    "char16_t",
    "char32_t",
    "constexpr",
    "decltype",
    "noexcept",
    "nullptr",
    "static_assert",
    "thread_local",
});

constexpr auto kSince20 = std::to_array<std::string_view>(
    {"char8_t", "concept", "consteval", "constinit", "co_await", "co_return", "co_yield", "requires"});

constexpr auto kWords = std::to_array<std::string_view>(
    {// SPEC.md 3
     "law", "proof", "proves", "pure", "verified", "ghost", "unsafe", "trusted", "type", "where", "expects", "ensures",
     "decreases", "invariant", "forall", "exists",
     // WORD-001
     "result", "old", "self", "readable", "writable", "valid_range", "size", "at", "contains",
     // WORD-002
     "refl", "exact", "apply", "assume", "rewrite", "contradiction", "cases", "decompose", "induction", "let",
     // WORD-010
     "omit", "by"});

} // namespace

std::span<const std::string_view> cppl_words() noexcept {
    return kWords;
}

bool is_cpp_keyword(std::string_view word, std::uint32_t cplusplus) noexcept {
    // WORD-006. Clang reports 199711L for both C++98 and C++03.
    // Keep the existing conservative baseline for an unknown mode.
    return std::ranges::find(kKeywords, word) != kKeywords.end() ||
           (cplusplus != 199711 && std::ranges::contains(kSince11, word)) ||
           (cplusplus >= 202002 && std::ranges::find(kSince20, word) != kSince20.end());
}

bool is_cppl_word(std::string_view word) noexcept {
    return std::ranges::find(kWords, word) != kWords.end();
}

} // namespace cppl::frontend

#pragma once

// What the files of `cppl-dev lint` share (AGENTS.md 36): reading the fields of
// a compiler document as untrusted input, and the findings before levels and
// suppressions are applied.

#include "cppl/devtools/lint.hpp"
#include "cppl/json/json.hpp"

#include <cstdint>
#include <filesystem>
#include <span>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::devtools::lint::detail {

// The member `key` of `object`, of the type asked for; Failure otherwise.
[[nodiscard]] const json::Value& member(const json::Value& object, std::string_view key);
[[nodiscard]] const std::string& text(const json::Value& object, std::string_view key);
// A string member that may be null: empty when it is.
[[nodiscard]] std::string optional_text(const json::Value& object, std::string_view key);
[[nodiscard]] const json::Array& list(const json::Value& object, std::string_view key);
[[nodiscard]] bool flag(const json::Value& object, std::string_view key);
// A whole number in [0, 2^32): Failure for any other number.
[[nodiscard]] std::uint32_t count(const json::Value& number);

// `{"file", "line", "column"}` as the compiler writes a location, its file
// name decoded.
[[nodiscard]] Location location(const json::Value& object);

// The findings the documents record, at each rule's default level, in no
// particular order, and the totals of claims by status. Throws Failure for a
// document that lacks a field it reads.
[[nodiscard]] std::vector<Finding> extract(std::span<const Unit> units, Outcome& outcome);

// A `//` comment of a source as the compiler reads it: never text inside a
// string, character or raw string literal, nor inside a `/* */` comment.
// `text` is what follows the `//`, with any line it continues onto by a
// backslash at the end of a line joined to it, and `line` is the line the
// `//` is on, counted from 1.
struct LineComment {
    std::uint32_t line = 0;
    std::string text;
};
[[nodiscard]] std::vector<LineComment> line_comments(std::string_view source);

// A path made absolute and lexically normal, so one file has one key.
[[nodiscard]] std::string file_key(const std::string& file);

// A file relative to the project root when it is inside it, absolute when not.
struct Placed {
    bool inside = false;
    std::string path;
};
[[nodiscard]] Placed place(const std::string& file, const std::filesystem::path& root);

} // namespace cppl::devtools::lint::detail

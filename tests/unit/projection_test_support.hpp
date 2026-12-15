#pragma once

// The unit text, fixtures and mapping checks the projection tests
// (unit_projection_test) are written with.

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/frontend/projection.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"

#include <cstddef>
#include <filesystem>
#include <fstream>
#include <ios>
#include <sstream>
#include <string>
#include <string_view>

namespace projection_test_detail {

inline const std::string kUnit = "# 1 \"main.cpp\"\n"
                                 "pure int identity(int x) {\n"
                                 "    return x;\n"
                                 "}\n"
                                 "law identity_returns_input(int x)\n"
                                 "    proves (identity(x) == x);\n"
                                 "proof identity_returns_input_holds(int x)\n"
                                 "    proves (identity_returns_input(x))\n"
                                 "{\n"
                                 "    refl;\n"
                                 "}\n"
                                 "law identity_of_zero()\n"
                                 "    proves (identity(0) == 0);\n"
                                 "proof identity_of_zero_holds()\n"
                                 "    proves (identity_of_zero())\n"
                                 "{\n"
                                 "    exact identity_returns_input_holds(0);\n"
                                 "}\n"
                                 "law identity_under_a_premise(int x)\n"
                                 "    expects (identity(x) == 0)\n"
                                 "    proves (identity(x) == x);\n"
                                 "proof identity_under_a_premise_holds(int x)\n"
                                 "    proves (identity_under_a_premise(x))\n"
                                 "{\n"
                                 "    assume h : identity(x) == 0;\n"
                                 "    refl;\n"
                                 "}\n"
                                 "int main() { return identity(0); }\n";

// Whether a run of the analysis text spells what was written, where it was
// written: byte for byte, except that a mathematical domain such as `@Z` is
// spelled `$Z` there, and a postcondition's `old` is spelled `$ol`,
// which Clang reads as the declarations the projector gives them (SPEC.md
// 19.1, 11.4). Each keeps its length, so no offset moves.
inline bool spells_as_written(const std::string& analysis, std::size_t at, const std::string& text, std::size_t from,
                              std::size_t length) {
    if (at + length > analysis.size() || from + length > text.size()) {
        return false;
    }
    for (std::size_t index = 0; index < length; ++index) {
        const char kept = analysis[at + index];
        const char written = text[from + index];
        if (kept == written) {
            continue;
        }
        if (index + 3 <= length && analysis.compare(at + index, 3, "$ol") == 0 &&
            text.compare(from + index, 3, "old") == 0) {
            index += 2;
            continue;
        }
        const std::string_view after = std::string_view(text).substr(from + index + 1);
        const bool domain = after.starts_with("Z") || after.starts_with("N") || after.starts_with("Seq") ||
                            after.starts_with("Set") || after.starts_with("Map");
        if (kept != '$' || written != '@' || !domain) {
            return false;
        }
    }
    return true;
}

// The source map editors read the analysis text through: every run it says was
// kept or copied spells, where it says it now is, what was written, and what was
// kept is in order and never overlaps what was generated.
inline bool maps_exactly(const std::string& text, const std::string& name) {
    cppl::diagnostics::Engine engine;
    const auto stream = cppl::frontend::lex(text, name);
    const auto syntax = cppl::frontend::recognize(stream, engine);
    const auto projection = cppl::frontend::project(stream, syntax, {});
    std::size_t kept_to = 0;
    std::size_t written_to = 0;
    for (const auto& segment : projection.segments) {
        if (segment.analysis < kept_to || segment.original < written_to || segment.length == 0 ||
            !spells_as_written(projection.analysis, segment.analysis, text, segment.original, segment.length)) {
            return false;
        }
        kept_to = segment.analysis + segment.length;
        written_to = segment.original + segment.length;
    }
    for (const auto& copy : projection.copies) {
        if (copy.original.length == 0 ||
            !spells_as_written(projection.analysis, copy.analysis, text, copy.original.offset, copy.original.length)) {
            return false;
        }
        for (const auto& segment : projection.segments) {
            if (copy.analysis < segment.analysis + segment.length &&
                segment.analysis < copy.analysis + copy.original.length) {
                return false;
            }
        }
    }
    return true;
}

inline std::string read_fixture(const std::filesystem::path& path) {
    std::ifstream stream(path, std::ios::binary);
    std::ostringstream buffer;
    buffer << stream.rdbuf();
    return buffer.str();
}

} // namespace projection_test_detail

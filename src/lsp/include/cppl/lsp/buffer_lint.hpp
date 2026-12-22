#pragma once

// `cppl-dev lint`'s findings for a document an editor holds, from the compile
// the server runs for it anyway (tools/cppl-lsp/README.md, "Lint findings").
// The rules are the shared library's (cppl/devtools/lint.hpp), the ones
// `cppl-dev lint` and `cppl-mcp` run. This hands them the compile as the
// document `cppl check --cppl-json` writes (driver::check_json), and the text
// the editor holds, whose suppression comments count before it is saved.

#include "cppl/devtools/lint.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/driver/buffer_compile.hpp"
#include "cppl/lsp/linter.hpp"
#include "cppl/lsp/position.hpp"
#include "cppl/lsp/protocol.hpp"

#include <filesystem>
#include <functional>
#include <map>
#include <string>
#include <vector>

namespace cppl::lsp {

// The project a document is linted in: the deepest workspace root that holds
// it, or its own directory when none does. Its `cppl-lint.json`, if it has
// one, configures the run, and a configured suppression's path is taken
// relative to it, as `cppl-dev lint` run there takes them.
[[nodiscard]] std::filesystem::path lint_root(const std::string& path, const std::vector<std::filesystem::path>& roots);

struct BufferLint {
    // Whether the document was linted: one with no C++L is not.
    bool ran = false;
    // Why it could not be, such as a configuration that cannot be read.
    std::string failure;
    devtools::lint::Outcome outcome;
    // The levels the configuration sets, which say whether a compiler
    // diagnostic with no finding was turned off.
    std::map<std::string, devtools::lint::Level, std::less<>> levels;
};

// Lints the compile of the document at `path`, whose text is `text`, as the
// one source of a run. What only the whole project shows, and what only a
// trust report shows, which an editor's compile does not build, is not judged,
// and a note on the document's first line names those rules
// (`cppl.lint.not-checked`).
[[nodiscard]] BufferLint lint_buffer(const std::string& path, const std::string& text,
                                     const std::filesystem::path& root, const driver::BufferCompileOutcome& outcome,
                                     const diagnostics::Engine& engine);

// Gives the compile's own diagnostics the levels and suppressions the run gave
// their findings, as `cppl-dev lint` reports the same compile: one suppressed,
// or whose rule is turned off, is dropped, and the rest take their finding's
// level. One the run has no finding for is kept as it is, as are all of them
// when the document was not linted.
void configure_diagnostics(const BufferLint& lint, std::vector<diagnostics::Diagnostic>& diagnostics);

// The findings to show beside the compile's own diagnostics: those the linter
// reports itself. A compiler diagnostic's finding is the diagnostic, already
// shown, and a suppressed finding is not shown.
void add_lint_diagnostics(const BufferLint& lint, const Linter& linter, const PositionMapper& mapper,
                          const PublishedDocument& document, std::vector<Diagnostic>& out);

} // namespace cppl::lsp

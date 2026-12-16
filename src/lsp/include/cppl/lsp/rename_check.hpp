#pragma once

#include "cppl/lsp/editor_view.hpp"
#include "cppl/lsp/protocol.hpp"

#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::lsp {

// Whether a rename keeps every name meaning what it meant
// (tools/cppl-lsp/README.md, "Rename"). Clang answers for C++, by reading each
// file as it would be rewritten; the recognizer says which names one proof
// writes. Neither looks for a collision by rules of the server's own.

// A file a rename rewrites.
struct RewrittenFile {
    std::string uri;
    std::string path;
    std::string text; // before
    std::vector<TextEdit> edits;
    // The flags its build gives it.
    std::vector<std::string> arguments;
};

// Why rewriting `files` to write `name` would change what some name in them
// means, or nothing when every name still names what it did. Clang parses each
// file before and after, with every other rewritten file, and every open buffer
// in `open`, as it would be too, and:
//
// - it must report no error it did not report before, so that a declaration
//   that would be repeated refuses the rename;
// - every place it finds a name written, the same name must be written after,
//   and two places must name one thing after exactly when they did before, so
//   that neither the new name nor one already there captures the other.
//
// A file Clang cannot parse as rewritten refuses the rename, since nothing is
// then known of it.
[[nodiscard]] std::optional<std::string> changes_names(const std::vector<RewrittenFile>& files,
                                                       const std::vector<OpenBuffer>& open, const std::string& driver,
                                                       std::string_view name);

// Why rewriting the names proof statements use and bind, at the places `edits`
// rewrite in `text`, would mix `name` with one already there, or nothing when
// it would not. A proof that already writes `name` as evidence or binds it, and
// a file that already declares it as a Law or a proof, refuse the rename of
// such a name: which of two a statement then uses is the compiler's to resolve
// and not what the author wrote.
[[nodiscard]] std::optional<std::string> mixes_proof_names(const std::string& path, const std::string& text,
                                                           const std::vector<TextEdit>& edits, std::string_view name);

} // namespace cppl::lsp

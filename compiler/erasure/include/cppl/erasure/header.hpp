#pragma once

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/frontend/token.hpp"

#include <optional>
#include <span>
#include <string>
#include <string_view>

namespace cppl::erasure {

// A shared header as Clang reads it in one language mode: the mode, as a
// diagnostic names it ("C", "Objective-C", "C++", "Objective-C++"), the
// header preprocessed in it, and the dialect CPPL reads it in: Objective-C++
// for Objective-C and Objective-C++, where `@` before an Objective-C keyword
// is Objective-C's own and `@end` ends a container (RFC 0032 CLI-007).
struct HeaderReading {
    std::string_view mode;
    std::string_view preprocessed;
    frontend::Dialect dialect = frontend::Dialect::Cpp;
};

// The erased form of a shared header (SPEC.md TU-005 to TU-010).
//
// It is the header as written, with every byte of each C++L construct the
// header writes replaced by a space, and every other byte kept: each directive
// line, so every macro, include and conditional, each newline, so every line
// keeps its number, and every native declaration and attribute. No byte is
// added, and none of a native declaration is altered.
//
// What is C++L is decided where Clang decides what the header means: in each
// reading, the constructs CPPL recognizes in the preprocessed header are traced
// back, token by token, to the bytes the header writes them in. Refused, with a
// diagnostic and no text, is a header that:
//
//   - a reading cannot recognize without an error;
//   - writes a construct whose erasure is a lowering to C++, not a deletion:
//     a refinement type, a validation or a case split;
//   - writes contract clauses on a function that is not verified;
//   - defines a verified function with a loop that is not shown to end, which
//     the compilers of its native consumers take to end;
//   - spells a construct through a macro's expansion or across another file;
//   - writes a construct around text a reading does not read;
//   - writes a word that begins a C++L construct on a line no reading reads,
//     or in a macro's replacement list, where nothing tells whether it is the
//     ordinary identifier it may also be;
//   - writes a line directive, which moves the lines its readings name.
[[nodiscard]] std::optional<std::string> erase_header(std::string_view written, std::string_view path,
                                                      std::span<const HeaderReading> readings,
                                                      diagnostics::Engine& engine);

// Whether `erased` is `written` with nothing changed but bytes replaced by
// spaces: of the same length, with every newline and every byte of every
// directive line, continuation lines included, where it was. `erase_header`
// checks its result so before returning it; a header that fails is an internal
// error, reported against the first byte that differs (SPEC.md TU-006).
[[nodiscard]] bool erased_by_deletion(std::string_view written, std::string_view erased, std::string_view path,
                                      diagnostics::Engine& engine);

// Whether `erased`, the erased header preprocessed in `original`'s mode with
// the same configuration, is what `original` reads with its C++L erased and
// nothing else: the same tokens and directives, in the same order, from the
// same files and on the same lines, and no C++L construct of the header's own
// left. Reports why not otherwise (SPEC.md TU-007, TU-008).
[[nodiscard]] bool check_erased_reading(std::string_view path, const HeaderReading& original, std::string_view erased,
                                        diagnostics::Engine& engine);

} // namespace cppl::erasure

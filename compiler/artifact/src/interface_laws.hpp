#pragma once

// The laws of a verification interface (since format version 4, SPEC.md TU-004,
// LAW-007): for each law its unit proved outright, the identity of what it
// states and the evidence the unit's kernel accepted. interface.cpp writes and
// reads the rest of the format and calls these where the laws stand, after the
// last entry and before the checksum. A unit that records no law writes no line
// of it, so its interface is the text it would be without laws.
//
// The evidence is carried, not read: it is untrusted text here, and only the
// kernel of a unit stating the same law decides whether it proves it
// (portable.hpp). It spans several lines, and a line is bounded, so it is split
// into pieces of one fixed size, the last one shorter, which keeps one spelling
// for one text.
//
// `law <statement> <name>` opens a record, and a line `also <name>` follows for
// each further law that it is the claim of (SCHEMA-100). After all of them
// `omits <name>` names each law of which the interface has no room for every
// claim, and then `own <name>` each law, recorded or left out, that stands in a
// source file and not in a header.
//
// This header is a private implementation detail of cppl_artifact.

#include "cppl/artifact/interface.hpp"
#include "interface_text.hpp"

#include <expected>
#include <string>

namespace cppl::artifact::detail {

// The laws' lines, each ending in a newline, in the order of their statements,
// and the names of those left out and of those of a source file, each once and
// in theirs, or why they could not be read back as written: a law with no name
// or no evidence, or with its own name a second time, two laws of one
// statement, or more than a reader accepts.
[[nodiscard]] std::expected<std::string, std::string> laws_text(const Interface& recorded);

// Reads every law that follows, and every name after them, into `recorded`.
[[nodiscard]] std::expected<void, ParseError> parse_laws(Parser& parser, Interface& recorded);

} // namespace cppl::artifact::detail

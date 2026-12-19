#pragma once

// The binding section of a verification interface (since format version 4, SPEC.md
// BIND-001 to BIND-004): the library an interface describes, the objects it is
// bound to and the records of other interfaces what it describes rests on.
// interface.cpp writes and reads the rest of the format and calls these where
// the section stands, after `unit` and before the first `source`.
//
// This header is a private implementation detail of cppl_artifact.

#include "cppl/artifact/interface.hpp"
#include "interface_text.hpp"

#include <expected>
#include <optional>
#include <string>

namespace cppl::artifact::detail {

// The section's lines, each ending in a newline, with repeated items in
// canonical order and exact duplicates dropped; or why it could not be read
// back as written: a unit's interface naming other than exactly one object, a
// library's naming none, an empty name, or more items than a reader accepts.
[[nodiscard]] std::expected<std::string, std::string> binding_text(const Interface& recorded);

// Reads the section into `recorded`: an optional `library`, then one `object`
// line or more, then the `relies` lines, each kind in canonical order.
[[nodiscard]] std::expected<void, ParseError> parse_binding(Parser& parser, Interface& recorded);

// Why the entries of an interface are not bound as the section says, if they
// are not: an entry whose object the interface does not name. Checked once
// every entry is read, or before any is written.
[[nodiscard]] std::optional<std::string> unbound_entry(const Interface& recorded);

} // namespace cppl::artifact::detail

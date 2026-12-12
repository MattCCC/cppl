#pragma once

// Contract evidence bound to the implementation it describes (SPEC.md BIND-001
// to BIND-008, RFC 0032 CLI-030). A unit's interface binds each record to the
// object its compile wrote, by digest, and to the symbol defining the
// function there; a link that cppl drives relies on a record only once it has
// checked that the object or library it links is the one the record names,
// that it defines the record's symbol, and that no other input of the link
// defines it too.
//
// This header is a private implementation detail of cppl_driver.

#include "cppl/artifact/interface.hpp"
#include "cppl/driver/options.hpp"
#include "cppl/obligations/trust.hpp"
#include "cppl/source/digest.hpp"
#include "native_files.hpp"

#include <cstddef>
#include <expected>
#include <filesystem>
#include <ostream>
#include <string>
#include <vector>

namespace cppl::driver::detail {

// The object a compile writes, when it writes one this implementation can
// bind: a compile with `-c` naming its object as `-o <file>`, or as Clang
// names it after the input when no `-o` does. Refused, with the reason, for a
// command that writes no object (`-S`, `-fsyntax-only`), links what it
// compiles, or names its output in another spelling (SPEC.md BIND-001).
[[nodiscard]] std::expected<std::filesystem::path, std::string> object_written(const Options& options);

// Every record of another interface the proven claims of a unit rest on: each
// imported contract a claim was proven through and every record that one was
// itself proven through, so a link of the unit can check that each is bound to
// what it links (SPEC.md BIND-004). An imported contract no claim rests on is
// not among them.
[[nodiscard]] std::vector<artifact::Dependency> relied_records(const obligations::TrustClosure& closure);

// Binds a unit's records to the object its compile wrote: the interface names
// the object by its digest, and every entry its symbol, which the object
// defines once, as code. A record of a function the object does not so define
// (inline, a template instantiation, weak or indirect) is not written; an
// entry Clang gives no symbol is refused, and with it the interface (SPEC.md
// BIND-001).
[[nodiscard]] std::expected<void, std::string> bind_to_object(artifact::Interface& recorded,
                                                              const std::filesystem::path& object,
                                                              SymbolReader& symbols);

// A record a link checked, and what it is bound to there.
struct BoundRecord {
    std::string name;        // the function, for the report
    std::string symbol;      // its USR
    std::string linkage;     // the native symbol it is bound to
    source::Digest identity; // the record's verification-result identity
    std::string input;       // the input of the link that defines it, as the command names it
    source::Digest digest;   // that input's digest
    bool shared = false;     // whether the input is a shared library, loaded at run time
};

// What a link established about the records the units it links rest on.
struct LinkBinding {
    std::size_t interfaces = 0;       // the imported interfaces, each bound to an input
    std::vector<BoundRecord> records; // every record they hold, each checked
    std::size_t relied = 0;           // the records their units' claims rest on, each among those
};

// Checks, before a link cppl drives runs, every interface it imports and every
// record those rest on (SPEC.md BIND-004 to BIND-006): each interface binds an
// input of the link by digest; each record relied on is recorded by one of
// them; and each record they hold is defined, by its symbol, by the input it is
// bound to and by no other input of the link. Every failure is returned, each
// as a message; nothing is linked when there is one.
[[nodiscard]] std::expected<LinkBinding, std::vector<std::string>> validate_link(const Options& options,
                                                                                 SymbolReader& symbols);

// The text report of what a link established and what it assumes.
void print_link_binding(const LinkBinding& binding, std::ostream& out);

} // namespace cppl::driver::detail

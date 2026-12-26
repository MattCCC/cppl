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
#include <optional>
#include <ostream>
#include <string>
#include <vector>

namespace cppl::driver::detail {

// Why the file a command writes is not named as one `-o <file>` names it, so
// that the file bound would be the file written: `-o` joined to its value, or
// `--output` in any spelling. Nothing when it is so named, or not named.
[[nodiscard]] std::optional<std::string> output_spelling_problem(const Options& options);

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
    bool exported = true;    // whether the input exports the symbol; else only its own code calls it
};

// An input of a link that the same command compiled (one_step_link.hpp): the
// object at `argument`, its place in Options::arguments, the source it was
// compiled from, and every record of another unit the claims of its unit rest
// on, which no interface states.
struct CompiledInput {
    std::size_t argument = 0;
    std::string source;
    std::vector<artifact::Dependency> relies;
    artifact::Definitions definitions;
};

// An input a link names as a file, as validation read it.
struct LinkedInput {
    std::string argument; // as the command names it: the source of an object it compiled itself
    source::Digest digest;
    NativeKind kind = NativeKind::Object;
};

// An imported interface, and the input of the link it is bound to.
struct BoundInterface {
    std::string origin; // the path it was read from
    artifact::Interface recorded;
    std::size_t input = 0; // into LinkBinding::inputs
};

// What a link established about the records the units it links rest on.
struct LinkBinding {
    std::vector<LinkedInput> inputs;        // every input named as a file, in order
    std::vector<BoundInterface> interfaces; // the imported interfaces, each bound to an input
    std::vector<BoundRecord> records;       // every record they hold, each checked
    std::size_t relied = 0;                 // the records their units' claims rest on, each among those
    std::size_t compiled = 0;               // the inputs the same command compiled, whose claims are among those
};

// Checks, before a link cppl drives runs, every interface it imports and every
// record those rest on (SPEC.md BIND-002, BIND-004 to BIND-006): each interface
// binds an input of the link by digest, a unit's interface the object its unit
// compiled to and a library's the library; each member of an archive so bound
// is one of the objects its interface names; each record relied on is recorded
// by one of them; and each record they hold is defined, by its symbol, by the
// input it is bound to, in an archive by the member it is bound to, and by no
// other input or member of the link. The inputs in `compiled` are objects the same
// command compiled: each is checked as any input is, the records its unit's
// claims rest on as those an interface names are, and each is named by its
// source. Every failure is returned, each as a message; nothing is linked when
// there is one.
[[nodiscard]] std::expected<LinkBinding, std::vector<std::string>> validate_link(
    const Options& options, SymbolReader& symbols, const std::vector<CompiledInput>& compiled = {});

// As `validate_link`, with every failure printed as an error; nothing is
// returned when there is one.
[[nodiscard]] std::optional<LinkBinding> validate_or_report(const Options& options, SymbolReader& symbols,
                                                            const std::vector<CompiledInput>& compiled = {});

// The text report of what a link established and what it assumes.
void print_link_binding(const LinkBinding& binding, std::ostream& out);

} // namespace cppl::driver::detail

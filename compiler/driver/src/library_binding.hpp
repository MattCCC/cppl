#pragma once

// A library's verification interface (SPEC.md BIND-002, RFC 0032 CLI-030).
// When a link cppl drives builds a static or a shared library and is asked for
// an interface, it validates its inputs as any link it drives (BIND-004 to
// BIND-006), lets the native toolchain build the library, and then binds the
// records of the units it was built from to it: the interface names the
// library by digest and every object it was built from, and each record keeps
// the object that defines it. An archive is checked member by member; a
// shared library's record of a function it does not export as code is marked
// so, and no unit outside the library calls that function.
//
// This header is a private implementation detail of cppl_driver.

#include "cppl/artifact/interface.hpp"
#include "cppl/driver/options.hpp"
#include "cppl/obligations/law_exchange.hpp"
#include "link_binding.hpp"
#include "native_files.hpp"

#include <cstddef>
#include <expected>
#include <filesystem>
#include <optional>
#include <ostream>
#include <string>
#include <vector>

namespace cppl::driver::detail {

// The library a link command builds.
struct LibraryOutput {
    std::filesystem::path path;            // absolute, as `-o` names it
    NativeKind kind = NativeKind::Archive; // Archive or SharedLibrary
};

// The library this command builds, when it builds one this implementation can
// bind: `--emit-static-lib` a static library, `-shared` or `-dynamiclib` a
// shared one, named as `-o <file>`. Refused, with the reason, otherwise.
[[nodiscard]] std::expected<LibraryOutput, std::string> library_written(const Options& options);

// A library's interface, and what binding it left out.
struct LibraryInterface {
    artifact::Interface recorded;
    std::size_t units = 0;      // the imported unit interfaces whose objects the library was built from
    std::size_t unexported = 0; // records of functions a shared library does not export as code, marked so
    // The laws it has no room for (SPEC.md SCHEMA-100).
    std::vector<obligations::LeftOutLaw> omitted;
};

// Binds the records of the units a library was built from to the library the
// link wrote (SPEC.md BIND-002): `binding` is what validation established of
// the link's inputs before it ran. Refused, with the reason, when the file
// written is not the library asked for, an archive holds a member that is none
// of the objects it was built from or more than one member defines a record's
// symbol, the units were verified under different configurations or from
// different content of one source, or no unit's interface is among the inputs.
[[nodiscard]] std::expected<LibraryInterface, std::string> bind_library(const LibraryOutput& output,
                                                                        const LinkBinding& binding,
                                                                        SymbolReader& symbols);

// The text report of a library's binding.
void print_library_binding(const LibraryInterface& bound, std::ostream& out);

// Runs a link cppl drives that imports interfaces (SPEC.md BIND-004 to
// BIND-008): validates it, and links nothing when validation fails; then lets
// the native toolchain link, and, when the link builds `library`, writes its
// interface and warns where that has no room for a law of a source file of its
// units (SCHEMA-100). Returns the command's exit status.
[[nodiscard]] int run_bound_link(const Options& options, const std::optional<LibraryOutput>& library);

} // namespace cppl::driver::detail

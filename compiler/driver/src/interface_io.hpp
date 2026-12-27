#pragma once

// Reading and writing verification interfaces (SPEC.md TUBOUND-002 to TUBOUND-009,
// RFC 0017): the files, the configuration they are bound to, and the checks
// every imported one passes before any of its entries is offered to the
// obligation layer.
//
// This header is a private implementation detail of cppl_driver.

#include "cppl/artifact/interface.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/driver/options.hpp"
#include "cppl/obligations/interface.hpp"
#include "cppl/source/digest.hpp"

#include <cstdint>
#include <expected>
#include <filesystem>
#include <optional>
#include <string>
#include <vector>

namespace cppl::driver::detail {

// TUBOUND-005. The effective ABI is the first semantic flag, ahead of
// the original driver arguments. A record without it cannot establish one.
[[nodiscard]] bool same_target_abi(const artifact::Configuration& first, const artifact::Configuration& second);

// What an imported interface must have been produced under (SPEC.md
// TUBOUND-005): this compiler's version and verification semantics, the kernel
// and formal-core versions, the Clang that resolves C++ semantics, and the
// language mode and target triple the given Clang selects for `arguments`. A
// mode that cannot be established fails, as the compile under it does. The
// mode is that of a unit of `language`, an Objective-C++ unit's Objective-C
// semantics included (RFC 0032 CLI-020).
// The digest of this compiler's own build is left unset: an interface records
// it, and no reader compares it.
[[nodiscard]] std::expected<artifact::Configuration, std::string> compared_configuration(
    const std::string& clang, const std::vector<std::string>& arguments, Language language = Language::Cpp);

// What this compile would record as its configuration: the compared
// configuration and the digest of this compiler's own executable.
[[nodiscard]] std::expected<artifact::Configuration, std::string> current_configuration(
    const std::string& clang, const std::vector<std::string>& arguments, Language language = Language::Cpp);

// One interface file read strictly as an interface of this format version,
// or why it cannot be: unreadable, larger than an interface may be, or
// malformed (SPEC.md TUBOUND-005). Nothing about its configuration or its
// sources is checked.
[[nodiscard]] std::expected<artifact::Interface, std::string> read_interface_file(const std::string& path);

// Reads each interface, refusing any that is malformed, of another format
// version, produced under another configuration, or stale because a file it
// was produced from has changed since, and then every entry another interface
// contradicts or whose dependencies are not recorded as they were proven. Each
// refusal is reported; what survives is what a unit may consult.
[[nodiscard]] obligations::Imports read_imports(const std::vector<std::string>& paths,
                                                const artifact::Configuration& configuration,
                                                diagnostics::Engine& engine);

// The functions of other units whose contracts `imports` offers, each with the
// first unsafe block its contract rests on, as the analysis of a unit asks for
// them (TRUST.md TCB-UNSAFE-004).
[[nodiscard]] std::vector<clangbridge::Selection::RecordedFunction> recorded_functions(
    const obligations::Imports& imports);

// Every file Clang's preprocessor reads to preprocess `input` under
// `arguments`, as Clang itself lists them in a dependency rule: the input, each
// header, a file forced in with `-include` or `-imacros`, the header a
// precompiled header was built from, and each resource `#embed` pulls in,
// which no line marker names (SPEC.md TUBOUND-005, TRUST.md TCB-XTU-008). The
// arguments' own dependency options are left out, so no dependency file the
// build asked for is written by this. `header` reads the input as a header.
[[nodiscard]] std::expected<std::vector<std::string>, std::string> files_read(const std::string& clang,
                                                                              const std::vector<std::string>& arguments,
                                                                              const std::string& input, bool header,
                                                                              const std::filesystem::path& scratch);

// The files a unit was preprocessed from, each with its content now, for the
// interface to bind to (SPEC.md TUBOUND-005). `files` are the names the
// preprocessor's line markers gave and those `files_read` gave; a line-marker
// name that is not a file, such as `<built-in>`, is not one of them.
[[nodiscard]] std::expected<std::vector<artifact::SourceFile>, std::string> source_files(
    const std::vector<std::string>& files);

// The SHA-256 of a regular file's content, read in bounded pieces and never
// past the size it had when it was examined, so a file that changes while it
// is read is not read without end; nothing for a file that is not regular, is
// larger than `limit`, or cannot be read whole.
[[nodiscard]] std::optional<source::Digest> digest_of_regular_file(const std::filesystem::path& path,
                                                                   std::uintmax_t limit);

// Writes an interface so that no reader can observe a partial one: to a file
// beside the destination, renamed over it once complete.
[[nodiscard]] std::expected<void, std::string> write_interface(const std::string& path,
                                                               const artifact::Interface& recorded);

// Removes an interface left at `path` by an earlier compile, so a unit that no
// longer verifies does not leave one claiming that it does. A file at `path`
// that is not an interface is left alone.
void withdraw_interface(const std::string& path);

} // namespace cppl::driver::detail

#pragma once

// The native files contract evidence is bound to (SPEC.md BIND-001 to BIND-006,
// RFC 0032 CLI-030): what kind of file one is, and which symbols it defines
// as a link sees them. Symbols are read by the llvm-nm of the LLVM
// installation this compiler was built with, never by a tool found on the
// path, and its output is read strictly: a line it cannot read refuses the
// file rather than being skipped (TRUST.md TCB-BIND-002).
//
// This header is a private implementation detail of cppl_driver.

#include "cppl/driver/archive.hpp"

#include <cstddef>
#include <cstdint>
#include <expected>
#include <filesystem>
#include <functional>
#include <map>
#include <string>
#include <utility>

namespace cppl::driver::detail {

enum class NativeKind : std::uint8_t {
    // A relocatable object: ELF, Mach-O or COFF, or an LLVM bitcode object.
    Object,
    // A static library: an `!<arch>` archive of members.
    Archive,
    // An ELF shared object or a Mach-O dynamic library.
    SharedLibrary,
};

// The largest native file a binding reads.
inline constexpr std::uintmax_t kMaxNativeBytes = std::uintmax_t{1} << 36U;

// What a native file is, from its first bytes, or why it is none this
// implementation binds: a file that cannot be read, a thin archive, whose
// members are other files, a universal binary, an executable or anything
// unrecognized.
[[nodiscard]] std::expected<NativeKind, std::string> native_kind(const std::filesystem::path& file);

// How a file defines a symbol. A function's code is bound to only where it is
// defined once, in a text section: a weak definition may be replaced by any
// other, an indirect one is chosen by a resolver when the program is loaded,
// and an inline function or a template instantiation has vague linkage, so
// every unit that uses it may define a copy and the link keeps any one
// (SPEC.md BIND-001). An ELF or Mach-O file defines such a copy weakly; a
// COFF object puts it in a COMDAT section, which a listing does not tell from
// any other code, so the producing compile also leaves out every function
// Clang gives vague linkage.
enum class Definition : std::uint8_t {
    Strong,      // llvm-nm's `T`, of a symbol it does not read as weak: code defined here once
    Replaceable, // any other definition: weak, indirect, unique, or not code
};

// Every symbol a file defines with external linkage, and how. A symbol two
// members of an archive define is strong if either defines it so.
using SymbolTable = std::map<std::string, Definition, std::less<>>;

// Reads what native files define, each file once.
class SymbolReader {
  public:
    // `scratch` is a directory the reader may write its listings to.
    explicit SymbolReader(std::filesystem::path scratch) : scratch_(std::move(scratch)) {}

    // Every symbol `file` defines with external linkage, as a link sees it:
    // an object's, every member's of an archive, and a shared library's
    // dynamic symbols, which are all another module can bind to.
    [[nodiscard]] std::expected<SymbolTable, std::string> defined(const std::filesystem::path& file, NativeKind kind);

    // The members of a static library in the System V, GNU, BSD or COFF
    // archive format, each copied out to a directory of its own in the
    // scratch directory; refused, with the reason, when the file is not one
    // such archive read whole (read_archive).
    [[nodiscard]] std::expected<ArchiveContent, std::string> members(const std::filesystem::path& archive);

  private:
    enum class Listing : std::uint8_t { Definitions, NonWeak, Imports };
    // Imports are checked for callbacks and never entered as definitions.
    [[nodiscard]] std::expected<SymbolTable, std::string> listing(const std::filesystem::path& file, NativeKind kind,
                                                                  Listing selection);

    std::filesystem::path scratch_;
    std::size_t listings_ = 0;
    std::size_t archives_ = 0;
};

} // namespace cppl::driver::detail

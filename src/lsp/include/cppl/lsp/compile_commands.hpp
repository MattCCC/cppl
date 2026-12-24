#pragma once

#include <filesystem>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::lsp {

// The flags a build compiles each file with, as its build tool recorded them
// in a `compile_commands.json` (Clang's JSON compilation database), so the
// editor reads a document as its build does (tools/cppl-lsp/README.md,
// "Compile flags").
class CompileCommands {
  public:
    // The flags `path` is read with, as arguments Clang takes beside an input:
    // its own entry's, in the nearest database in its directory, a `build`
    // directory beside it, or a directory above; or, for a header or a file
    // the build does not compile, the entry for the file most like it -- the
    // same name with another extension, else the nearest in the tree. Empty
    // when no database is found.
    //
    // Only what changes how the text reads is kept: include and framework
    // paths (made absolute against the entry's directory), macros, forced
    // includes, the language standard and library, the target, architecture
    // and system root, every machine option (`-m...`), and the `-f` switches
    // that define macros, change the language or change the data model or ABI
    // a type has, and the Objective-C ones that change how its Objective-C
    // reads. Output, dependency and warning flags, and the input, are dropped.
    // The options selecting the language its entry's own file is compiled in
    // (`language_selection`) come last. A database edited since it was read is
    // read again.
    [[nodiscard]] std::vector<std::string> flags_for(const std::string& path);

    // The verification interfaces the build imports into `path`'s unit, from
    // the same entry as its flags, each made absolute against the entry's
    // directory. Empty when no database is found.
    [[nodiscard]] std::vector<std::string> interfaces_for(const std::string& path);

    // Why `path` must not be verified in the editor, from the same entry as its
    // flags (`unpassed_option`), or nothing.
    [[nodiscard]] std::optional<std::string> unpassed_option_for(const std::string& path, const std::string& driver);

    // Every file the build compiles, as the database at the root of a
    // workspace lists it: `root/compile_commands.json` or
    // `root/build/compile_commands.json`.
    [[nodiscard]] std::vector<std::filesystem::path> listed_under(const std::filesystem::path& root);

  private:
    struct Entry {
        std::filesystem::path file;
        std::filesystem::path directory;
        std::vector<std::string> arguments;
    };
    struct Database {
        std::filesystem::file_time_type written;
        std::vector<Entry> entries;
    };

    [[nodiscard]] const Database* database_at(const std::filesystem::path& file);
    [[nodiscard]] const Entry* entry_for(const std::string& path);

    std::map<std::filesystem::path, Database> databases_;
};

// A `command` string split into arguments as a POSIX shell splits it: on
// unquoted space, with single and double quotes grouping and a backslash
// escaping the character after it outside single quotes.
[[nodiscard]] std::vector<std::string> split_command(std::string_view command);

// The flags of `arguments` -- a compile command, compiler first -- that change
// how the text reads, with each path made absolute against `directory`.
[[nodiscard]] std::vector<std::string> reading_flags(const std::vector<std::string>& arguments,
                                                     const std::filesystem::path& directory);

// The options of `arguments` -- a compile command, compiler first -- that
// select the language `file` is compiled in, as `cppl` reads them (RFC 0032
// CLI-001, CLI-024): `-x` and its value, when one is in force where `file`
// stands, else `-ObjC` or `-ObjC++`, given anywhere; or none, when its name
// selects its language. `reading_flags` leaves them out, since a `-x` selects
// the language only of the inputs after it, wherever it stands.
[[nodiscard]] std::vector<std::string> language_selection(const std::vector<std::string>& arguments,
                                                          const std::filesystem::path& directory,
                                                          const std::filesystem::path& file);

// The first option of `arguments` -- a compile command, compiler first -- that
// can change which target the build compiles for, or the data model or ABI it
// compiles with, and that the editor does not pass on to its own compile,
// described; or nothing. `reading_flags` drops each such option because it can
// load code into Clang or names files the project chose: `-Xclang`, an option
// for one architecture, one that `-Wp,` or `-Xpreprocessor` hands to the
// compiler and that is not a macro, a forced include or a header directory, a
// response file, a configuration file, and a Clang driver (`--cppl-clang=`)
// other than `driver`, the editor's own, which may select another target by its
// name alone. A document so compiled is not verified in the editor, since what
// it would verify is not what the build does (SPEC.md ARITH-014).
[[nodiscard]] std::optional<std::string> unpassed_option(const std::vector<std::string>& arguments,
                                                         const std::filesystem::path& directory,
                                                         const std::string& driver);

// The verification interfaces `arguments` -- a compile command, compiler first
// -- imports with `--cppl-import-interface=`, in order, each made absolute
// against `directory`.
[[nodiscard]] std::vector<std::string> imported_interfaces(const std::vector<std::string>& arguments,
                                                           const std::filesystem::path& directory);

} // namespace cppl::lsp

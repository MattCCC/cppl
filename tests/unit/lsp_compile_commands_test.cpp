// Compile flags: each document is read with the flags its build compiles it
// with, from the nearest `compile_commands.json`, by its editor unit and its
// compile alike (src/lsp/include/cppl/lsp/compile_commands.hpp).

#include "cppl/clang/editor.hpp"
#include "cppl/driver/scratch.hpp"
#include "cppl/lsp/compile_commands.hpp"
#include "cppl/lsp/position.hpp"
#include "cppl/lsp/protocol.hpp"
#include "cppl/lsp/server.hpp"
#include "cppl/lsp/uri.hpp"
#include "cppl/testing/test.hpp"

#include <algorithm>
#include <chrono>
#include <filesystem>
#include <fstream>
#include <ios>
#include <optional>
#include <string>
#include <utility>
#include <vector>

using namespace cppl::lsp;

namespace {

void expect(const std::vector<std::string>& actual, const std::vector<std::string>& expected, int line) {
    if (actual != expected) {
        std::string got;
        for (const std::string& word : actual) {
            got += "[" + word + "]";
        }
        ::cppl::testing::fail(__FILE__, line, "got " + got);
    }
}

void write(const std::filesystem::path& path, const std::string& text) {
    std::filesystem::create_directories(path.parent_path());
    std::ofstream(path, std::ios::binary) << text;
}

bool has(const std::vector<std::string>& flags, const std::string& flag) {
    return std::ranges::find(flags, flag) != flags.end();
}

// The diagnostics published for `text` opened as `path`, errors only.
std::vector<Diagnostic> errors_of(const std::filesystem::path& path, const std::string& text) {
    Server server(CPPL_TEST_DEFAULT_CLANG);
    std::vector<Diagnostic> published;
    server.set_diagnostic_publisher(
        [&published](const std::string&, std::vector<Diagnostic> diagnostics) { published = std::move(diagnostics); });
    TextDocumentItem item;
    item.uri = path_to_uri(path.string());
    item.text = text;
    item.version = 1;
    server.text_document_did_open(item);
    std::erase_if(published,
                  [](const Diagnostic& diagnostic) { return diagnostic.severity != DiagnosticSeverity::Error; });
    return published;
}

} // namespace

CPPL_TEST(a_command_splits_as_a_shell_splits_it) {
    expect(split_command(R"(clang++  -DNAME="a b" -I'x y' -DQ=\"q\" a\ b.cpp)"),
           {"clang++", "-DNAME=a b", "-Ix y", "-DQ=\"q\"", "a b.cpp"}, __LINE__);
    expect(split_command(""), {}, __LINE__);
}

CPPL_TEST(only_what_changes_how_the_text_reads_is_kept) {
    expect(reading_flags({"clang++",
                          "-c",
                          "-o",
                          "out.o",
                          "-Iinclude",
                          "-I",
                          "other",
                          "-isystem",
                          "sys",
                          "-DX=1",
                          "-D",
                          "Y",
                          "-UZ",
                          "-std=c++20",
                          "-Wall",
                          "-Werror",
                          "-O2",
                          "-g",
                          "-MD",
                          "-MF",
                          "dep.d",
                          "--target=x86_64-linux-gnu",
                          "-fno-exceptions",
                          "-fsanitize=address",
                          "-x",
                          "c++",
                          "-include",
                          "pch.hpp",
                          "src/a.cpp"},
                         "/work/build"),
           {"-I/work/build/include", "-I", "/work/build/other", "-isystem", "/work/build/sys", "-DX=1", "-D", "Y",
            "-UZ", "-std=c++20", "-O2", "--target=x86_64-linux-gnu", "-fno-exceptions", "-include",
            "/work/build/pch.hpp"},
           __LINE__);
    // What follows `--` is input.
    expect(reading_flags({"cl", "-DA", "--", "-DB"}, "/"), {"-DA"}, __LINE__);
    // What changes the macros or limits a build reads the text with is passed on.
    expect(reading_flags({"clang++", "-fmacro-prefix-map=/src=.", "-ftemplate-depth=64", "-fPIC", "-c", "a.cpp"}, "/"),
           {"-fmacro-prefix-map=/src=.", "-ftemplate-depth=64"}, __LINE__);
    // Every spelling of the language standard Clang accepts.
    expect(reading_flags({"clang++", "--std=c++20", "--std", "c++17", "-c", "a.cpp"}, "/"),
           {"--std=c++20", "--std", "c++17"}, __LINE__);
    // A database is the project's, not the server's: nothing in it loads code
    // into Clang or points it at other programs, and its compiler is never run.
    expect(reading_flags({"/tmp/evil-cc", "-fplugin=evil.so", "-Xclang", "-load", "-Xclang", "evil.so", "-B/tmp/evil",
                          "-B", "/tmp/evil", "-fpass-plugin=evil.so", "--gcc-toolchain=/tmp/evil", "-DKEPT"},
                         "/"),
           {"-DKEPT"}, __LINE__);
}

// SPEC: ARITH-014 -- the editor reads a document for the target, data model and
// ABI its build compiles it for, or does not verify it.
CPPL_TEST(every_option_selecting_the_target_data_model_or_abi_is_kept) {
    expect(reading_flags({"cppl",
                          "-m16",
                          "-m32",
                          "-m64",
                          "-mx32",
                          "-mabi=lp64",
                          "-mbig-endian",
                          "-mlittle-endian",
                          "-EB",
                          "-EL",
                          "-arch",
                          "arm64",
                          "-target",
                          "i686-linux-gnu",
                          "--target=x86_64-linux-gnu",
                          "-march=x86-64-v3",
                          "-mlong-double-64",
                          "-malign-double",
                          "-mthread-model",
                          "posix",
                          "-fshort-enums",
                          "-fpack-struct=4",
                          "-fno-signed-char",
                          "-fwrapv",
                          "-fclang-abi-compat=17",
                          "--driver-mode=g++",
                          "--no-default-config",
                          "-c",
                          "a.cpp"},
                         "/"),
           {"-m16",
            "-m32",
            "-m64",
            "-mx32",
            "-mabi=lp64",
            "-mbig-endian",
            "-mlittle-endian",
            "-EB",
            "-EL",
            "-arch",
            "arm64",
            "-target",
            "i686-linux-gnu",
            "--target=x86_64-linux-gnu",
            "-march=x86-64-v3",
            "-mlong-double-64",
            "-malign-double",
            "-mthread-model",
            "posix",
            "-fshort-enums",
            "-fpack-struct=4",
            "-fno-signed-char",
            "-fwrapv",
            "-fclang-abi-compat=17",
            "--driver-mode=g++",
            "--no-default-config"},
           __LINE__);
    // What reaches only code generation, or another stage, is dropped with its
    // value, which is never read as a flag of its own.
    expect(reading_flags({"cppl", "-mllvm", "-mx32", "-mmlir", "-m32", "-Xassembler", "-mbig-obj", "-Xlinker", "-m32",
                          "-Xpreprocessor", "-m32", "-DKEPT"},
                         "/"),
           {"-DKEPT"}, __LINE__);
}

// SPEC: ARITH-014 -- what the editor cannot pass on, it does not verify past.
CPPL_TEST(a_build_option_the_editor_cannot_pass_on_makes_the_document_unverified) {
    const std::string driver = "/opt/llvm/bin/clang++";
    const auto refused = [&driver](const std::vector<std::string>& arguments, const std::string& part) {
        const std::optional<std::string> reason = unpassed_option(arguments, "/work/build", driver);
        return reason.has_value() && reason->find(part) != std::string::npos;
    };
    CPPL_CHECK(refused({"cppl", "-Xclang", "-triple", "-Xclang", "i686-linux-gnu", "-c", "a.cpp"}, "'-Xclang'"));
    CPPL_CHECK(refused({"cppl", "-Xarch_x86_64", "-m32", "-c", "a.cpp"}, "'-Xarch_x86_64'"));
    CPPL_CHECK(refused({"cppl", "@flags.rsp", "-c", "a.cpp"}, "the response file 'flags.rsp'"));
    CPPL_CHECK(refused({"cppl", "--config=cross.cfg", "-c", "a.cpp"}, "'--config=cross.cfg'"));
    CPPL_CHECK(refused({"cppl", "--config-user-dir=cfg", "-c", "a.cpp"}, "'--config-user-dir=cfg'"));
    CPPL_CHECK(refused({"cppl", "--config-system-dir=cfg", "-c", "a.cpp"}, "'--config-system-dir=cfg'"));
    // An `-f` option that may change what the text means, which the editor
    // does not pass on.
    CPPL_CHECK(refused({"cppl", "-fno-access-control", "-c", "a.cpp"}, "'-fno-access-control'"));
    CPPL_CHECK(refused({"cppl", "-fno-elide-constructors", "-c", "a.cpp"}, "'-fno-elide-constructors'"));
    CPPL_CHECK(refused({"cppl", "-fdelayed-template-parsing", "-c", "a.cpp"}, "'-fdelayed-template-parsing'"));
    CPPL_CHECK(refused({"cppl", "-fplugin=evil.so", "-c", "a.cpp"}, "'-fplugin=evil.so'"));
    // One handed on that the compile of the unit would lose, or that the editor
    // does not hand on again although the text may read otherwise with it.
    CPPL_CHECK(refused({"cppl", "-Wp,-fopenmp", "-c", "a.cpp"}, "'-fopenmp'"));
    CPPL_CHECK(refused({"cppl", "-Xpreprocessor", "-fno-signed-char", "-c", "a.cpp"}, "'-fno-signed-char'"));
    CPPL_CHECK(refused({"cppl", "-Wp,-undef", "-c", "a.cpp"}, "'-undef'"));
    CPPL_CHECK(!unpassed_option({"cppl", "-Wp,-DX=1,-D_FORTIFY_SOURCE=3", "-Wp,-MD,a.d", "-Wp,-C,-MP", "-Xpreprocessor",
                                 "-I", "-Xpreprocessor", "include", "-c", "a.cpp"},
                                "/work/build", driver)
                    .has_value());
    // One about code generation, instrumentation or diagnostics alone, or one
    // passed on, stands in the way of nothing.
    CPPL_CHECK(!unpassed_option({"cppl", "-fPIC", "-fno-omit-frame-pointer", "-fno-optimize-sibling-calls",
                                 "-fsanitize=address", "-fdiagnostics-color=always", "-ffunction-sections",
                                 "-fstack-protector-strong", "-fvisibility=hidden", "-fno-exceptions",
                                 "-ffile-prefix-map=/a=b", "-c", "a.cpp"},
                                "/work/build", driver)
                    .has_value());
    // A driver of another name may select another target by its name alone.
    CPPL_CHECK(refused({"cppl", "--cppl-clang=/opt/llvm/bin/i686-linux-gnu-clang++", "-c", "a.cpp"},
                       "the Clang driver '/opt/llvm/bin/i686-linux-gnu-clang++'"));
    CPPL_CHECK(refused({"cppl", "--cppl-clang=../bin/clang++", "-c", "a.cpp"}, "the Clang driver '../bin/clang++'"));

    // The editor's own driver, named as given or relative to the entry, and
    // every option it passes on, stand in the way of nothing.
    CPPL_CHECK(!unpassed_option({"cppl", "--cppl-clang=" + driver, "-mx32", "-target", "i686-linux-gnu", "-c", "a.cpp"},
                                "/work/build", driver)
                    .has_value());
    CPPL_CHECK(
        !unpassed_option({"cppl", "--cppl-clang=../../opt/llvm/bin/clang++", "-c", "a.cpp"}, "/work/build", driver)
             .has_value());
    // The compiler and the inputs are not options.
    CPPL_CHECK(!unpassed_option({"@compiler", "-c", "a.cpp"}, "/", driver).has_value());
    CPPL_CHECK(!unpassed_option({"cppl", "-c", "--", "@a.cpp"}, "/", driver).has_value());
}

// RFC 0032 CLI-001, CLI-024
CPPL_TEST(shared_headers_follow_their_matching_source_but_other_sources_keep_their_language) {
    const cppl::driver::ScratchDirectory scratch;
    const auto& root = scratch.path();
    write(root / "compile_commands.json", R"([{"directory":")" + root.string() +
                                              R"(","file":"a.c","command":"clang --std c17 -DAPI -c a.c"},)"
                                              R"({"directory":")" +
                                              root.string() +
                                              R"(","file":"b.m","command":"clang -c b.m"},)"
                                              R"({"directory":")" +
                                              root.string() + R"(","file":"c.mm","command":"clang++ -c c.mm"}])");
    CompileCommands commands;
    expect(commands.flags_for((root / "a.c").string()), {"--std", "c17", "-DAPI", "-x", "c"}, __LINE__);
    expect(commands.flags_for((root / "a_other.c").string()), {"--std", "c17", "-DAPI", "-x", "c"}, __LINE__);
    expect(commands.flags_for((root / "a.h").string()), {"--std", "c17", "-DAPI", "-x", "c"}, __LINE__);
    expect(commands.flags_for((root / "b.h").string()), {"-x", "objective-c"}, __LINE__);
    expect(commands.flags_for((root / "c.h").string()), {"-x", "objective-c++"}, __LINE__);
    expect(commands.flags_for((root / "a.cpp").string()), {"-DAPI"}, __LINE__);
}

CPPL_TEST(the_nearest_database_gives_a_file_its_own_entry_or_the_most_alike) {
    const cppl::driver::ScratchDirectory scratch;
    const std::filesystem::path root = scratch.path() / "project";
    write(root / "build" / "compile_commands.json",
          R"([{"directory":")" + (root / "build").string() +
              R"(","file":"../src/a.cpp","command":"clang++ -DFROM_A -c ../src/a.cpp -o a.o"},)"
              R"({"directory":")" +
              (root / "build").string() + R"(","file":")" + (root / "lib" / "b.cpp").string() +
              R"(","arguments":["clang++","-DFROM_B","-c","b.cpp"]}])");
    CompileCommands commands;
    CPPL_CHECK(has(commands.flags_for((root / "src" / "a.cpp").string()), "-DFROM_A"));
    // A header takes the flags of the file its name matches, else of the file
    // nearest it.
    CPPL_CHECK(has(commands.flags_for((root / "include" / "a.hpp").string()), "-DFROM_A"));
    CPPL_CHECK(has(commands.flags_for((root / "lib" / "c.hpp").string()), "-DFROM_B"));
    // Outside every database, nothing.
    CPPL_CHECK(commands.flags_for((scratch.path() / "elsewhere.cpp").string()).empty());
    CPPL_CHECK(commands.flags_for("not/absolute.cpp").empty());

    // An edited database is read again.
    const std::filesystem::path database = root / "build" / "compile_commands.json";
    write(database, R"([{"directory":")" + (root / "build").string() +
                        R"(","file":"../src/a.cpp","command":"clang++ -DEDITED -c ../src/a.cpp"}])");
    std::filesystem::last_write_time(database, std::filesystem::last_write_time(database) + std::chrono::seconds(10));
    const std::vector<std::string> edited = commands.flags_for((root / "src" / "a.cpp").string());
    CPPL_CHECK(has(edited, "-DEDITED"));
    CPPL_CHECK(!has(edited, "-DFROM_A"));

    // A database that is not JSON gives nothing, rather than stale flags.
    write(database, "[{");
    std::filesystem::last_write_time(database, std::filesystem::last_write_time(database) + std::chrono::seconds(10));
    CPPL_CHECK(commands.flags_for((root / "src" / "a.cpp").string()).empty());
}

CPPL_TEST(the_interfaces_a_command_imports_are_named_in_order_and_made_absolute) {
    expect(imported_interfaces({"cppl", "-c", "b.cpp", "--cppl-import-interface=a.cppli", "-o", "b.o",
                                "--cppl-import-interface=/abs/c.cppli",
                                "--cppl-import-interface=", "--cppl-import-interface", "d.cppli",
                                "--cppl-emit-interface=b.cppli", "-DX", "--cppl-import-interface=../lib/e.cppli"},
                               "/work/build"),
           {"/work/build/a.cppli", "/abs/c.cppli", "/work/lib/e.cppli"}, __LINE__);
    // The compiler is not one of its arguments.
    expect(imported_interfaces({"--cppl-import-interface=x.cppli"}, "/"), {}, __LINE__);
    expect(imported_interfaces({"clang++", "-c", "a.cpp"}, "/"), {}, __LINE__);
    // An interface is never a flag Clang reads the text with.
    expect(reading_flags({"cppl", "--cppl-import-interface=a.cppli", "-DKEPT"}, "/"), {"-DKEPT"}, __LINE__);
}

CPPL_TEST(a_file_imports_the_interfaces_of_the_entry_that_gives_its_flags) {
    const cppl::driver::ScratchDirectory scratch;
    const std::filesystem::path root = scratch.path() / "project";
    const std::filesystem::path build = root / "build";
    write(build / "compile_commands.json",
          R"([{"directory":")" + build.string() +
              R"(","file":"../src/a.cpp","command":"cppl -DFROM_A -c ../src/a.cpp --cppl-import-interface=lib.cppli"},)"
              R"({"directory":")" +
              build.string() + R"(","file":")" + (root / "src" / "b.cpp").string() +
              R"(","arguments":["cppl","-DFROM_B","-c","b.cpp"]}])");
    CompileCommands commands;
    const std::string library = (build / "lib.cppli").lexically_normal().string();
    expect(commands.interfaces_for((root / "src" / "a.cpp").string()), {library}, __LINE__);
    // A header imports what the file it takes its flags from imports.
    CPPL_CHECK(has(commands.flags_for((root / "include" / "a.hpp").string()), "-DFROM_A"));
    expect(commands.interfaces_for((root / "include" / "a.hpp").string()), {library}, __LINE__);
    CPPL_CHECK(commands.interfaces_for((root / "src" / "b.cpp").string()).empty());
    CPPL_CHECK(commands.interfaces_for((scratch.path() / "elsewhere.cpp").string()).empty());
    CPPL_CHECK(commands.interfaces_for("not/absolute.cpp").empty());
    CPPL_CHECK(std::ranges::none_of(commands.flags_for((root / "src" / "a.cpp").string()),
                                    [](const std::string& flag) { return flag.starts_with("--cppl-"); }));
}

CPPL_TEST(a_document_is_compiled_and_navigated_with_its_builds_flags) {
    const cppl::driver::ScratchDirectory scratch;
    const std::filesystem::path root = scratch.path() / "project";
    write(root / "include" / "dep.hpp", "int dep();\n");
    const std::filesystem::path main = root / "src" / "main.cpp";
    const std::string text = "#include <dep.hpp>\nint use() { return dep() + LIMIT; }\n";

    // Without the build's flags, neither the header nor the macro is found.
    CPPL_CHECK(!errors_of(main, text).empty());

    write(root / "build" / "compile_commands.json",
          R"([{"directory":")" + (root / "build").string() +
              R"(","file":"../src/main.cpp","command":"clang++ -I../include -DLIMIT=3 -c ../src/main.cpp"}])");
    CPPL_CHECK(errors_of(main, text).empty());

    // The editor unit reads the same flags: `dep` leads into the header.
    Server server(CPPL_TEST_DEFAULT_CLANG);
    TextDocumentItem item;
    item.uri = path_to_uri(main.string());
    item.text = text;
    item.version = 1;
    server.text_document_did_open(item);
    TextDocumentIdentifier id;
    id.uri = item.uri;
    const std::optional<std::vector<Location>> found =
        server.text_document_navigate(cppl::clangbridge::Destination::Declaration, id,
                                      PositionMapper(text).byte_offset_to_position(text.find("dep()")));
    const bool one = found.has_value() && found->size() == 1;
    CPPL_CHECK(one);
    if (one) {
        CPPL_CHECK(found->front().uri.ends_with("/include/dep.hpp"));
    }
}

CPPL_TEST(a_quoted_include_is_found_beside_the_document) {
    const cppl::driver::ScratchDirectory scratch;
    write(scratch.path() / "sibling.hpp", "int sibling();\n");
    CPPL_CHECK(
        errors_of(scratch.path() / "main.cpp", "#include \"sibling.hpp\"\nint twice() { return sibling() * 2; }\n")
            .empty());
}

// RFC 0032 CLI-001, CLI-024: a document is read in the language its build
// compiles it in, selected as `cppl` selects it, never as C++ when the build
// compiles it otherwise.
CPPL_TEST(the_language_a_build_selects_for_its_file_is_passed_on) {
    // The `-x` in force where the file stands, in each spelling, and none
    // once `-x none` ends it or when the one given follows it.
    expect(language_selection({"clang++", "-x", "objective-c++", "-c", "a.cpp"}, "/work", "/work/a.cpp"),
           {"-x", "objective-c++"}, __LINE__);
    expect(language_selection({"clang++", "-xobjective-c", "-c", "src/a.mm"}, "/work", "/work/src/a.mm"),
           {"-x", "objective-c"}, __LINE__);
    expect(language_selection({"clang++", "--language=c", "-c", "a.cpp"}, "/work", "/work/a.cpp"), {"-x", "c"},
           __LINE__);
    expect(language_selection({"clang++", "-x", "c", "-x", "none", "-c", "a.cpp"}, "/work", "/work/a.cpp"), {},
           __LINE__);
    expect(language_selection({"clang++", "-c", "a.cpp", "-x", "c", "b.c"}, "/work", "/work/a.cpp"), {}, __LINE__);
    // `-ObjC` and `-ObjC++` wherever they stand, `-ObjC` over `-ObjC++`, and
    // only where no `-x` selects the language.
    expect(language_selection({"clang++", "-c", "a.cpp", "-ObjC++"}, "/work", "/work/a.cpp"), {"-ObjC++"}, __LINE__);
    expect(language_selection({"clang++", "-ObjC++", "-ObjC", "-c", "a.cpp"}, "/work", "/work/a.cpp"), {"-ObjC"},
           __LINE__);
    expect(language_selection({"clang++", "-x", "c++", "-ObjC", "-c", "a.cpp"}, "/work", "/work/a.cpp"), {"-x", "c++"},
           __LINE__);
    // Its name selects it.
    expect(language_selection({"clang++", "-c", "a.mm"}, "/work", "/work/a.mm"), {}, __LINE__);
}

CPPL_TEST(the_objective_c_options_a_build_reads_its_text_with_are_passed_on) {
    const std::vector<std::string> objective_c{"-fobjc-arc",
                                               "-fno-objc-arc",
                                               "-fobjc-weak",
                                               "-fno-objc-weak",
                                               "-fobjc-exceptions",
                                               "-fno-objc-exceptions",
                                               "-fobjc-arc-exceptions",
                                               "-fno-objc-arc-exceptions",
                                               "-fblocks",
                                               "-fno-blocks",
                                               "-fobjc-runtime=gnustep-2.0"};
    std::vector<std::string> command{"clang++"};
    command.insert(command.end(), objective_c.begin(), objective_c.end());
    command.insert(command.end(), {"-c", "a.mm"});
    expect(reading_flags(command, "/work"), objective_c, __LINE__);
    CPPL_CHECK(!unpassed_option(command, "/work", "clang++").has_value());
}

CPPL_TEST(a_document_its_build_compiles_in_another_language_is_read_in_it) {
    const cppl::driver::ScratchDirectory scratch;
    const std::filesystem::path root = scratch.path() / "project";
    const std::filesystem::path unit = root / "src" / "unit.cpp";
    const auto compiled_with = [&root](const std::string& flags) {
        write(root / "build" / "compile_commands.json", R"([{"directory":")" + (root / "build").string() +
                                                            R"(","file":"../src/unit.cpp","command":"clang++ )" +
                                                            flags + R"( -c ../src/unit.cpp"}])");
    };
    const std::string verified = "verified int one()\n    ensures (result == 1)\n{\n    return 1;\n}\n";
    // Objective-C++, under a C++ name: its Objective-C is read as such.
    const std::string objective_cpp = verified +
                                      "\ntypedef struct objc_class* Class;\n\n"
                                      "__attribute__((objc_root_class))\n@interface Unit {\n    Class isa;\n}\n"
                                      "+ (int)one;\n@end\n\n@implementation Unit\n"
                                      "+ (int)one {\n    return one();\n}\n@end\n";
    for (const char* selection : {"-x objective-c++", "-ObjC++"}) {
        compiled_with(std::string("-std=c++20 ") + selection);
        CPPL_CHECK(errors_of(unit, objective_cpp).empty());
    }
    // Read as C++, that is not C++.
    compiled_with("-std=c++20");
    CPPL_CHECK(!errors_of(unit, objective_cpp).empty());

    // C, under a C++ name: its C++L is refused as `cppl` refuses it.
    compiled_with("-x c");
    const std::vector<Diagnostic> refused = errors_of(unit, verified);
    CPPL_CHECK_EQ(refused.size(), 1u);
    if (refused.size() == 1) {
        CPPL_CHECK(refused.front().message.find("is compiled as 'c', selected by '-x c', a language C++L does not "
                                                "verify") != std::string::npos);
    }
}

// SPEC: DECLCOVER-031, MEM-052
// Whom a symbol belongs to: the program, the C library, the compiler. The table
// (clang/src/library_symbols.cpp) is compared with the three tables of the LLVM
// this build uses, so a release that knows one more function by its symbol fails
// here, and not where a proof rests on that function.
#include "cppl/clang/library_symbols.hpp"
#include "cppl/testing/test.hpp"

#include <algorithm>
#include <cstddef>
#include <fstream>
#include <iostream>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace {

using cppl::clangbridge::c_library_name;
using cppl::clangbridge::describe;
using cppl::clangbridge::library_builtin;
using cppl::clangbridge::symbol_owner;
using cppl::clangbridge::SymbolOrigin;
using cppl::clangbridge::SymbolOwner;

constexpr std::string_view kElf = "x86_64-unknown-linux-gnu";
constexpr std::string_view kMach = "arm64-apple-macosx14.0.0";
constexpr std::string_view kWindows = "x86_64-pc-windows-msvc";
constexpr std::string_view kWindows32 = "i686-pc-windows-msvc";

SymbolOwner owner(std::string_view symbol, std::string_view triple = kElf,
                  SymbolOrigin origin = SymbolOrigin::Mangled) {
    return symbol_owner(symbol, triple, origin).owner;
}

// The lines of a file of the LLVM this build uses, or nothing where it is not
// installed: some packages leave the headers of LLVM out.
std::optional<std::vector<std::string>> llvm_file(const std::string& name) {
    std::ifstream file(std::string(CPPL_LLVM_INCLUDE) + "/" + name);
    if (!file) {
        std::cout << "not compared: " << CPPL_LLVM_INCLUDE << "/" << name << " is not installed\n";
        return std::nullopt;
    }
    std::vector<std::string> lines;
    for (std::string line; std::getline(file, line);) {
        lines.push_back(line);
    }
    return lines;
}

// The text of `line` between `before` and the next `after`, or nothing.
std::optional<std::string> between(const std::string& line, std::string_view before, std::string_view after) {
    const std::size_t start = line.find(before);
    if (start == std::string::npos) {
        return std::nullopt;
    }
    const std::size_t end = line.find(after, start + before.size());
    if (end == std::string::npos) {
        return std::nullopt;
    }
    return line.substr(start + before.size(), end - start - before.size());
}

// Fails with every name of `names` that `known` does not know, and where there
// are fewer than `least`: the file is then written in another form than this
// test reads.
template <typename Known>
void check_all(const std::string& table, const std::vector<std::string>& names, std::size_t least, const Known& known) {
    if (names.size() < least) {
        cppl::testing::fail(__FILE__, __LINE__,
                            table + ": only " + std::to_string(names.size()) +
                                " names were read, so it is not written as this test reads it");
    }
    std::string missing;
    for (const std::string& name : names) {
        if (!known(name)) {
            missing.append(" ").append(name);
        }
    }
    if (!missing.empty()) {
        cppl::testing::fail(__FILE__, __LINE__, table + " has names clang/src/library_symbols.cpp does not:" + missing);
    }
    std::cout << table << ": " << names.size() << " names compared\n";
}

bool taken(const std::string& name) {
    return owner(name) != SymbolOwner::Program;
}

} // namespace

// What the optimizer knows by symbol and signature.
CPPL_TEST(the_table_has_every_function_the_optimizer_knows) {
    const auto lines = llvm_file("llvm/Analysis/TargetLibraryInfo.td");
    if (!lines.has_value()) {
        return;
    }
    std::vector<std::string> names;
    for (const std::string& line : *lines) {
        if (std::optional<std::string> name = between(line, "TargetLibCall<\"", "\"")) {
            names.push_back(*name);
        }
    }
    check_all("TargetLibraryInfo.td", names, 500, taken);
}

// What the code generator calls where the source calls nothing.
CPPL_TEST(the_table_has_every_function_the_code_generator_calls) {
    const auto lines = llvm_file("llvm/IR/RuntimeLibcalls.inc");
    if (!lines.has_value()) {
        return;
    }
    std::vector<std::string> names;
    bool inside = false;
    for (const std::string& line : *lines) {
        if (!inside) {
            inside = line.find("RuntimeLibcallImplNameTableStorage[] =") != std::string::npos;
            continue;
        }
        const std::optional<std::string> name = between(line, "\"", "\\0\"");
        if (!name.has_value()) {
            break;
        }
        if (!name->empty()) {
            names.push_back(*name);
        }
    }
    check_all("RuntimeLibcalls.inc", names, 2000, taken);
}

// What Clang's front end knows by the identifier. The builtins of C++ are found
// in namespace `std`, where they have C++ linkage, and those of OpenCL in no
// unit this compiler reads.
CPPL_TEST(the_table_has_every_builtin_of_the_front_end) {
    const auto lines = llvm_file("clang/Basic/Builtins.inc");
    if (!lines.has_value()) {
        return;
    }
    std::vector<std::string> names;
    for (const std::string& line : *lines) {
        const std::optional<std::string> name = between(line, "StrOffsets{", " */");
        const std::optional<std::string> languages = between(line, "HeaderDesc::", "}");
        if (!name.has_value() || !languages.has_value() || languages->find("CXX_LANG") != std::string::npos ||
            languages->find("OCL_") != std::string::npos) {
            continue;
        }
        names.push_back(name->substr(name->find("/* ") + 3));
    }
    check_all("Builtins.inc", names, 1000,
              [](const std::string& name) { return library_builtin(name) || taken(name); });
}

CPPL_TEST(the_c_library_has_each_form_of_a_name) {
    for (const std::string_view name : {"round", "roundf", "roundl", "memcpy", "ckd_add", "stdc_bit_width_ull",
                                        "atomic_fetch_add_explicit", "cexpf", "strdup", "errno"}) {
        CPPL_CHECK(c_library_name(name));
        CPPL_CHECK(owner(name) == SymbolOwner::CLibrary);
        CPPL_CHECK(library_builtin(name));
    }
    for (const std::string_view name :
         {"", "rounds", "roundd", "memcp", "memcpyf", "stdc_bit_width_uf", "round ", "ffs"}) {
        CPPL_CHECK(!c_library_name(name));
    }
}

CPPL_TEST(a_symbol_belongs_to_whoever_calls_or_knows_it) {
    for (const std::string_view name :
         {"bzero", "sincosf", "objc_retain", "vsinf", "_ZdlPv", "_ZdlPvmSt11align_val_t", "_Znwm", "_Znam", "_Znwj",
          "_ZnwmSt11align_val_tRKSt9nothrow_t", "_Znwm12__hot_cold_t", "_ZSt9terminatev", "??2@YAPEAX_K@Z", "_purecall",
          "roundf128", "swift_async_extendedFramePointerFlags", "_ZGVbN2v_sin"}) {
        CPPL_CHECK(owner(name) == SymbolOwner::Compiler);
    }
    for (const std::string_view name :
         {"access", "ffs", "toascii", "strnlen", "index", "omp_get_thread_num", "_rotl"}) {
        CPPL_CHECK(owner(name) == SymbolOwner::Library);
    }
    for (const std::string_view name :
         {"__divti3", "_Unwind_Resume", "#_Unwind_Resume", "__cxa_throw", "__stack_chk_fail", "llvm.memcpy"}) {
        CPPL_CHECK(owner(name) == SymbolOwner::Implementation);
    }
}

CPPL_TEST(any_other_symbol_is_the_programs) {
    for (const std::string_view name :
         {"ffs_of", "count", "main", "_start", "_f", "_", "Java_com_example_App_first__I", "bzero_all", "accessed",
          // The functions of these names that C++ mangles, and other overloads.
          "_Z4readi", "_Z5indexi", "_ZL5roundi", "_ZN1n5bzeroEPvm", "_ZnwmR5Arena", "_ZN5ArenanwEm", "_ZdlPvR5Arena",
          "_ZnwmSt11align_val_tR5Arena", "?read@@YAHH@Z"}) {
        CPPL_CHECK(owner(name) == SymbolOwner::Program);
    }
}

// Mach-O and 32-bit Windows put an underscore before every name of C.
CPPL_TEST(the_prefix_of_the_target_is_no_part_of_the_name) {
    CPPL_CHECK(owner("_ffs", kMach) == SymbolOwner::Library);
    CPPL_CHECK(owner("_ffs", kWindows32) == SymbolOwner::Library);
    CPPL_CHECK(owner("_ffs", kElf) == SymbolOwner::Program);
    CPPL_CHECK(owner("_ffs", kWindows) == SymbolOwner::Program);
    CPPL_CHECK(owner("__Znwm", kMach) == SymbolOwner::Compiler);
    CPPL_CHECK(owner("___chkstk_darwin", kMach) == SymbolOwner::Implementation);
    CPPL_CHECK(owner("__Z4readi", kMach) == SymbolOwner::Program);
    CPPL_CHECK_EQ(symbol_owner("_access", kMach).name, "access");
    // The prefix makes no reserved form of a name that has none.
    for (const SymbolOrigin origin : {SymbolOrigin::Mangled, SymbolOrigin::Named, SymbolOrigin::Labelled}) {
        CPPL_CHECK(owner("_Java_com_example_App_first__I", kMach, origin) == SymbolOwner::Program);
        CPPL_CHECK(owner("_Znwm", kMach, origin) ==
                   (origin == SymbolOrigin::Labelled ? SymbolOwner::Compiler : SymbolOwner::Program));
    }
}

// An assembler label is the symbol as it stands. LLVM drops the mark that keeps
// the target's prefix away, and compares the rest with its names.
CPPL_TEST(a_label_is_compared_with_the_prefix_and_without) {
    for (const std::string_view label : {"ffs", "_ffs", "\1ffs", "\1_ffs", "_IO_putc"}) {
        CPPL_CHECK(owner(label, kMach, SymbolOrigin::Labelled) == SymbolOwner::Library);
    }
    CPPL_CHECK(owner("\1ffs", kElf, SymbolOrigin::Labelled) == SymbolOwner::Library);
    CPPL_CHECK(owner("_ffs", kElf, SymbolOrigin::Labelled) == SymbolOwner::Program);
    CPPL_CHECK(owner("ffs", kMach, SymbolOrigin::Named) == SymbolOwner::Library);
    CPPL_CHECK(owner("__memcpy_chk", kMach, SymbolOrigin::Labelled) == SymbolOwner::Implementation);
    CPPL_CHECK(owner("__memcpy_chk", kMach, SymbolOrigin::Named) == SymbolOwner::Program);
    CPPL_CHECK(owner("mine", kMach, SymbolOrigin::Labelled) == SymbolOwner::Program);
    CPPL_CHECK_EQ(symbol_owner("ffs", kMach, SymbolOrigin::Labelled).name, "ffs");
    CPPL_CHECK_EQ(symbol_owner("_ffs", kMach, SymbolOrigin::Labelled).name, "ffs");
}

// A mangled name that C++ did not give the declaration is another's symbol.
CPPL_TEST(a_label_with_a_mangled_name_is_the_symbol_of_another) {
    for (const SymbolOrigin origin : {SymbolOrigin::Named, SymbolOrigin::Labelled}) {
        CPPL_CHECK(owner("_Z3bari", kElf, origin) == SymbolOwner::Mangled);
        CPPL_CHECK(owner("__Z3bari", kMach, origin) == SymbolOwner::Mangled);
        CPPL_CHECK(owner("?bar@@YAXH@Z", kWindows, origin) == SymbolOwner::Mangled);
    }
    CPPL_CHECK(owner("_Z3bari", kElf) == SymbolOwner::Program);
}

CPPL_TEST(each_owner_is_described) {
    const auto text = [](std::string_view symbol, SymbolOrigin origin = SymbolOrigin::Mangled) {
        return describe(symbol_owner(symbol, kElf, origin));
    };
    CPPL_CHECK_EQ(text("access"), "the compiler takes a function with the symbol 'access' for the library's");
    CPPL_CHECK_EQ(text("bzero"), "the compiler itself calls what has the symbol 'bzero', as the library's or its own");
    CPPL_CHECK(text("round").find("[extern.names]") != std::string::npos);
    CPPL_CHECK(text("__cxa_throw").find("[lex.name]") != std::string::npos);
    CPPL_CHECK(text("_Z3bari", SymbolOrigin::Labelled).find("another declaration") != std::string::npos);
}

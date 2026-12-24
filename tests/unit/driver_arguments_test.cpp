// Which options of a command the compile of a runtime program is given, and the
// analysis with it (compiler/driver/src/arguments.cpp).
//
// The program is preprocessed text, so an option only preprocessing reads is
// left out of both. One that Clang reads for more than headers stays in both:
// without it the program compiled is not the one the build asked for, and an
// analysis made with it would not show that (COMPATIBILITY.md COMPAT-ARGS-001,
// SPEC.md ARITH-014).

#include "arguments.hpp"
#include "cppl/driver/options.hpp"
#include "cppl/testing/test.hpp"
#include "target.hpp"

#include <cstddef>
#include <string>
#include <vector>

using cppl::driver::Options;
using cppl::driver::detail::CompileTarget;

namespace {

using Arguments = std::vector<std::string>;

// `command` as `cppl` reads it, compiling one unit to an object.
Options compiling(Arguments command) {
    command.insert(command.end(), {"-c", "unit.cpp"});
    std::vector<const char*> argv{"cppl"};
    for (const std::string& argument : command) {
        argv.push_back(argument.c_str());
    }
    return cppl::driver::parse(static_cast<int>(argv.size()), argv.data());
}

// The options of `command` with which the runtime program of its unit is
// compiled for `target`.
Arguments compiled_with(const Arguments& command, const std::string& target) {
    const Options options = compiling(command);
    Arguments given =
        cppl::driver::detail::compile_arguments(options, {{options.positional.front(), {"unit.ii"}}}, "", target);
    // The unit itself stands last, as it did in the command.
    const Arguments unit{"-c", "-x", "c++-cpp-output", "unit.ii"};
    CPPL_CHECK(given.size() >= unit.size());
    const std::size_t kept = given.size() < unit.size() ? 0 : given.size() - unit.size();
    CPPL_CHECK_EQ(Arguments(given.begin() + static_cast<std::ptrdiff_t>(kept), given.end()), unit);
    given.resize(kept);
    return given;
}

// The options of `command` with which the analysis of its unit is made for
// `target`.
Arguments analyzed_with(const Arguments& command, const std::string& target) {
    CompileTarget resolved;
    resolved.triple = target;
    resolved.effective = target;
    resolved.language.standard = 202002;
    Arguments given =
        cppl::driver::detail::analysis_arguments(cppl::driver::detail::base_arguments(compiling(command)), resolved);
    // What says how the driver resolved them stands last.
    const Arguments resolution{"--no-default-config", "--target=" + target, "-std=c++20"};
    CPPL_CHECK(given.size() >= resolution.size());
    const std::size_t kept = given.size() < resolution.size() ? 0 : given.size() - resolution.size();
    CPPL_CHECK_EQ(Arguments(given.begin() + static_cast<std::ptrdiff_t>(kept), given.end()), resolution);
    given.resize(kept);
    return given;
}

const std::vector<Arguments> kSdk{{"-isysroot", "SDK"}, {"-isysrootSDK"}};

} // namespace

// Clang's driver reads there the version a program says it was built with and,
// where no option names it, the system it runs on.
CPPL_TEST(an_sdk_stays_in_the_compile_for_an_apple_system) {
    for (const std::string target :
         {"arm64-apple-macosx14.0.0", "x86_64-apple-darwin23.0.0", "arm64-unknown-darwin", "arm64-apple-ios17.2.0",
          "arm64-apple-ios17.2.0-simulator", "arm64-apple-tvos17.0.0", "arm64_32-apple-watchos10.0.0",
          "arm64-apple-xros1.0.0", "arm64-apple-visionos1.0.0", "arm64-apple-driverkit23.0.0",
          "arm64-apple-bridgeos8.0.0"}) {
        for (const Arguments& sdk : kSdk) {
            CPPL_CHECK_EQ(compiled_with(sdk, target), sdk);
            CPPL_CHECK_EQ(analyzed_with(sdk, target), sdk);
        }
    }
}

// Elsewhere it holds headers and libraries alone, and `-Werror` refuses an
// option the compile does not use. An Apple vendor is not an Apple system.
CPPL_TEST(an_sdk_that_holds_headers_alone_is_left_out) {
    for (const std::string target :
         {"x86_64-unknown-linux-gnu", "arm64-apple-none-macho", "wasm32", "wasm32-unknown-wasi", "x86_64-scei-ps4"}) {
        for (const Arguments& sdk : kSdk) {
            CPPL_CHECK(compiled_with(sdk, target).empty());
            CPPL_CHECK(analyzed_with(sdk, target).empty());
        }
    }
}

// An option Clang reports unused is seen. One left out of the compile is not.
CPPL_TEST(an_sdk_stays_where_the_target_is_not_known) {
    for (const Arguments& sdk : kSdk) {
        CPPL_CHECK_EQ(compiled_with(sdk, ""), sdk);
    }
}

// SPEC: ARITH-014
CPPL_TEST(the_analysis_is_given_what_the_program_is_compiled_with) {
    const std::vector<Arguments> commands{
        {"-isysroot", "SDK", "-O2"},
        {"-F", "frameworks", "-Fframeworks", "-stdlib=libc++", "-nostdinc++"},
        {"-I", "include", "-Iinclude", "-isystem", "system", "-funsigned-char"},
        {"-DX=1", "-D", "Y", "-UX", "-U", "Y", "-include", "config.h"},
        {"-MD", "-MF", "unit.d", "-MT", "unit.o"},
        {"-target", "arm64-apple-ios17.0", "-fno-exceptions"},
        // A value is no option, whatever it says, and stays with the one it has.
        {"-Xclang", "-isysroot", "-Xclang", "-I", "-ftrapv"},
        {"-mllvm", "-MD", "-fno-rtti"},
    };
    for (const std::string target : {"arm64-apple-macosx14.0.0", "x86_64-unknown-linux-gnu", "wasm32"}) {
        for (const Arguments& command : commands) {
            CPPL_CHECK_EQ(analyzed_with(command, target), compiled_with(command, target));
        }
    }
    CPPL_CHECK_EQ(compiled_with(commands.back(), "wasm32"), commands.back());
}

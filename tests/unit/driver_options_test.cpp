// How `cppl` reads a command line: which argument is an option's value, as
// Clang's driver reads it (compiler/driver/src/options.cpp).
//
// The command line is handed on with its inputs and outputs taken out, to the
// preprocessor and to the analysis, and with the verified unit replaced, to
// the compile of the runtime program. An argument taken for an input or an
// option when it is a value would be taken out, or kept, apart from its option,
// which would then take the next argument as its value in one command and not
// in another, and the analysis would read other options than the program is
// compiled with (SPEC.md ARITH-014).

#include "cppl/driver/memory_safety.hpp"
#include "cppl/driver/options.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <string>
#include <vector>

using cppl::driver::Options;
using cppl::driver::parse;
using cppl::driver::separate_values;

namespace {

Options read(const std::vector<std::string>& arguments) {
    std::vector<const char*> argv{"cppl"};
    for (const std::string& argument : arguments) {
        argv.push_back(argument.c_str());
    }
    return parse(static_cast<int>(argv.size()), argv.data());
}

std::vector<std::size_t> values_of(const Options& options) {
    std::vector<std::size_t> values;
    for (std::size_t index = 0; index < options.option_value.size(); ++index) {
        if (options.option_value[index]) {
            values.push_back(index);
        }
    }
    return values;
}

} // namespace

// SPEC: ARITH-014
CPPL_TEST(each_kind_of_option_reads_as_many_values_as_the_driver_does) {
    // Separate, in each spelling the driver accepts.
    CPPL_CHECK_EQ(separate_values("--config"), 1U);
    CPPL_CHECK_EQ(separate_values("--include-directory"), 1U);
    CPPL_CHECK_EQ(separate_values("-dependency-file"), 1U);
    CPPL_CHECK_EQ(separate_values("-Xanalyzer"), 1U);
    CPPL_CHECK_EQ(separate_values("--serialize-diagnostics"), 1U);
    // JoinedOrSeparate written alone, and with its value joined to it.
    CPPL_CHECK_EQ(separate_values("-I"), 1U);
    CPPL_CHECK_EQ(separate_values("-Iinclude"), 0U);
    CPPL_CHECK_EQ(separate_values("-iapinotes-modules"), 1U);
    CPPL_CHECK_EQ(separate_values("--config=x.cfg"), 0U);
    // JoinedAndSeparate.
    CPPL_CHECK_EQ(separate_values("-Xarch_arm64"), 1U);
    CPPL_CHECK_EQ(separate_values("-Xopenmp-target=nvptx64"), 1U);
    // MultiArg.
    CPPL_CHECK_EQ(separate_values("-sectcreate"), 3U);
    CPPL_CHECK_EQ(separate_values("-segaddr"), 2U);
    // Flags and inputs.
    CPPL_CHECK_EQ(separate_values("-funsigned-char"), 0U);
    CPPL_CHECK_EQ(separate_values("-c"), 0U);
    CPPL_CHECK_EQ(separate_values("main.cpp"), 0U);
}

// SPEC: ARITH-014
CPPL_TEST(a_value_is_never_an_input) {
    const Options options = read({"--config", "x.cfg", "--include-directory", "include", "main.cpp"});
    CPPL_CHECK_EQ(values_of(options), (std::vector<std::size_t>{1, 3}));
    CPPL_CHECK_EQ(options.positional, (std::vector<std::size_t>{4}));
    CPPL_CHECK_EQ(options.inputs.size(), 1U);
    CPPL_CHECK_EQ(options.inputs.front().path, std::string("main.cpp"));
}

// SPEC: ARITH-014
CPPL_TEST(every_value_of_an_option_that_reads_several_is_its_own) {
    const Options options = read({"-sectcreate", "segment", "section", "file.cpp", "main.cpp"});
    CPPL_CHECK_EQ(values_of(options), (std::vector<std::size_t>{1, 2, 3}));
    CPPL_CHECK_EQ(options.positional, (std::vector<std::size_t>{4}));
}

// SPEC: ARITH-014
CPPL_TEST(a_value_that_reads_as_an_option_is_still_a_value) {
    const Options options = read({"-Xanalyzer", "-c", "-Xanalyzer", "-o", "-funsigned-char", "main.cpp"});
    CPPL_CHECK_EQ(values_of(options), (std::vector<std::size_t>{1, 3}));
    CPPL_CHECK(!options.compile_only);
    CPPL_CHECK(options.output.empty());
    CPPL_CHECK_EQ(options.positional, (std::vector<std::size_t>{5}));

    const Options explicit_language = read({"-Xclang", "-x", "main.cpp"});
    CPPL_CHECK(!explicit_language.explicit_language);

    const Options output = read({"-c", "main.cpp", "-o", "-o"});
    CPPL_CHECK(output.compile_only);
    CPPL_CHECK_EQ(output.output, std::string("-o"));
}

// SPEC: BIND-004. A command is handed to Clang unread only where an option has
// Clang compile and link nothing. With `-v` it does both.
CPPL_TEST(only_an_option_that_asks_is_handed_on_unread) {
    for (const char* asks : {"-E", "-M", "-MM", "--version", "-###", "-dumpversion", "-dumpmachine",
                             "-print-search-dirs", "-print-prog-name", "-print-file-name"}) {
        CPPL_CHECK(read({asks, "main.o"}).passthrough);
        CPPL_CHECK(!read({"-Xlinker", asks, "main.o"}).passthrough);
        CPPL_CHECK(!read({"main.o", "--", asks}).passthrough);
    }
    CPPL_CHECK(!read({"-v", "main.o"}).passthrough);
    CPPL_CHECK(!read({"--verbose", "main.o"}).passthrough);
}

// Clang's driver reads each of these as `-MD` or `-MMD`, and so does every
// command made of the arguments: a question that writes no dependency file, and
// the preprocessing that names the unit's object in it.
CPPL_TEST(a_dependency_file_is_asked_for_in_one_spelling) {
    using Arguments = std::vector<std::string>;
    const auto read_as = [](const Arguments& given) {
        return read(given).arguments;
    };
    CPPL_CHECK_EQ(read_as({"-Wp,-MD,unit.d"}), (Arguments{"-MD", "-MF", "unit.d"}));
    CPPL_CHECK_EQ(read_as({"-Wp,-MMD,unit.d"}), (Arguments{"-MMD", "-MF", "unit.d"}));
    CPPL_CHECK_EQ(read_as({"-Wp,,-MD,,unit.d,"}), (Arguments{"-MD", "-MF", "unit.d"}));
    CPPL_CHECK_EQ(read_as({"-Wp,-MD"}), (Arguments{"-MD"}));
    // The driver drops any other number of values.
    CPPL_CHECK_EQ(read_as({"-Wp,-MMD,unit.d,-MT,name"}), (Arguments{"-MMD"}));
    CPPL_CHECK_EQ(read_as({"--write-dependencies", "--write-user-dependencies"}), (Arguments{"-MD", "-MMD"}));
    // Handed on after another option, `-MD` is one the driver does not read. A
    // value is no option at all.
    for (const Arguments& kept : std::vector<Arguments>{
             {"-MD"}, {"-Wp,"}, {"-Wp,-DX=1,-MD,unit.d"}, {"-Wp,-MF,unit.d"}, {"-Xanalyzer", "-Wp,-MD,unit.d"}}) {
        CPPL_CHECK_EQ(read_as(kept), kept);
    }
    const Options options = read({"-Wp,-MD,unit.d", "main.cpp"});
    CPPL_CHECK_EQ(values_of(options), (std::vector<std::size_t>{2}));
    CPPL_CHECK_EQ(options.positional, (std::vector<std::size_t>{3}));
}

// `--` ends the options. It is not handed on, so what a command made of these
// arguments adds after them is still read, and an input never reads as an option.
CPPL_TEST(every_argument_after_the_options_end_names_an_input) {
    const Options options = read({"-o", "--", "-c", "main.cpp", "--", "-E", "--", "other.o"});
    CPPL_CHECK(options.arguments ==
               (std::vector<std::string>{"-o", "--", "-c", "main.cpp", "./-E", "./--", "other.o"}));
    CPPL_CHECK_EQ(options.output, std::string("--"));
    CPPL_CHECK_EQ(values_of(options), (std::vector<std::size_t>{1}));
    CPPL_CHECK_EQ(options.positional, (std::vector<std::size_t>{3, 4, 5, 6}));
}

// SPEC: ARITH-014
CPPL_TEST(the_standard_is_never_read_from_a_value) {
    const Options options = read({"-std=c++20", "-Xanalyzer", "-std=c++11", "main.cpp"});
    CPPL_CHECK_EQ(options.standard, std::string("c++20"));
}

// SPEC: TUBOUND-005. The mode recorded in an interface follows the last
// standard option, including the two-argument spelling.
CPPL_TEST(the_separate_standard_overrides_an_earlier_language_mode) {
    using cppl::driver::selected_standard;
    CPPL_CHECK_EQ(selected_standard({"-std=c++17", "--std", "c++20", "main.cpp"}), std::string("c++20"));
    CPPL_CHECK_EQ(selected_standard({"--std", "c++20", "--std=c++23"}), std::string("c++23"));
    CPPL_CHECK_EQ(selected_standard({"-std=c++17", "-Xanalyzer", "--std", "main.cpp"}), std::string("c++17"));
    CPPL_CHECK(selected_standard({"--std"}).empty());
}

// Evidence is what the kernel accepted for one unit (TRUST.md "Independent
// rechecking"), so it is written for a command that compiles exactly one.
CPPL_TEST(evidence_is_written_for_exactly_one_unit) {
    const Options one = read({"-c", "main.cpp", "--cppl-emit-evidence=main.evidence"});
    CPPL_CHECK(one.errors.empty());
    CPPL_CHECK_EQ(one.emit_evidence, std::string("main.evidence"));
    CPPL_CHECK(one.arguments == (std::vector<std::string>{"-c", "main.cpp"}));

    CPPL_CHECK_EQ(read({"-c", "a.cpp", "b.cpp", "--cppl-emit-evidence=x"}).errors.size(), 1U);
    CPPL_CHECK_EQ(read({"--version", "--cppl-emit-evidence=x"}).errors.size(), 1U);
    CPPL_CHECK_EQ(read({"main.o", "--cppl-emit-evidence=x"}).errors.size(), 1U);
    CPPL_CHECK_EQ(read({"main.cpp", "--cppl-emit-evidence="}).errors.size(), 1U);
    CPPL_CHECK_EQ(read({"main.cpp", "--cppl-emit-evidence=x", "--cppl-emit-evidence=y"}).errors.size(), 1U);
}

// The first argument alone names a command, and only in one of the commands'
// exact words: anything else, there or later, is read as Clang reads it.
CPPL_TEST(only_the_first_argument_names_a_command) {
    using cppl::driver::Command;
    CPPL_CHECK(read({"x.cpp", "-o", "x"}).command == Command::Build);
    CPPL_CHECK(read({"build", "x.cpp"}).command == Command::Build);
    const Options checked = read({"check", "-std=c++20", "x.cpp"});
    CPPL_CHECK(checked.command == Command::Check);
    CPPL_CHECK_EQ(checked.arguments.size(), std::size_t{2});
    CPPL_CHECK_EQ(checked.inputs.size(), std::size_t{1});
    CPPL_CHECK(read({"prove", "x.cpp"}).command == Command::Prove);
    CPPL_CHECK(read({"explain", "x.cpp"}).command == Command::Explain);
    const Options reported = read({"trust-report", "--cppl-json", "x.cpp"});
    CPPL_CHECK(reported.command == Command::TrustReport);
    CPPL_CHECK(reported.errors.empty());
    CPPL_CHECK(read({"trust_report", "x.cpp"}).command == Command::Build);
    CPPL_CHECK_EQ(read({"prove", "--cppl-json", "--cppl-trust-report", "x.cpp"}).errors.size(), std::size_t{1});
    // A later word is an argument, an input to Clang.
    const Options later = read({"x.cpp", "check"});
    CPPL_CHECK(later.command == Command::Build);
    CPPL_CHECK_EQ(later.positional.size(), std::size_t{2});
    // Not a command: another spelling, a path.
    CPPL_CHECK(read({"Check", "x.cpp"}).command == Command::Build);
    CPPL_CHECK(read({"./check", "x.cpp"}).command == Command::Build);
    CPPL_CHECK(read({"--check", "x.cpp"}).command == Command::Build);
}

CPPL_TEST(an_obligation_is_named_only_to_explain_it_and_only_by_its_identity) {
    const Options named = read({"explain", "--cppl-obligation=0123456789abcdef", "x.cpp"});
    CPPL_CHECK(named.errors.empty());
    CPPL_CHECK_EQ(named.obligation, std::string("0123456789abcdef"));
    for (const std::string& malformed :
         {std::string("--cppl-obligation="), std::string("--cppl-obligation=0123456789abcde"),
          std::string("--cppl-obligation=0123456789abcdef0"), std::string("--cppl-obligation=0123456789ABCDEF"),
          std::string("--cppl-obligation=0123456789abcdeg")}) {
        CPPL_CHECK_EQ(read({"explain", malformed, "x.cpp"}).errors.size(), std::size_t{1});
    }
    CPPL_CHECK_EQ(read({"explain", "--cppl-obligation=0123456789abcdef", "--cppl-obligation=0123456789abcdef", "x.cpp"})
                      .errors.size(),
                  std::size_t{1});
    CPPL_CHECK_EQ(read({"prove", "--cppl-obligation=0123456789abcdef", "x.cpp"}).errors.size(), std::size_t{1});
    CPPL_CHECK_EQ(read({"--cppl-obligation=0123456789abcdef", "x.cpp"}).errors.size(), std::size_t{1});
}

// RFC 0031: the memory safety profile is chosen with `--cppl-profile=`, and of
// several the strongest governs whatever their order (MSP-001, MSP-005). Only
// the `--cppl-` spelling is CPPL's: Clang's own `--profile` is Clang's.
// SPEC: MEM-034, MEM-035
CPPL_TEST(the_strongest_profile_named_governs_and_clangs_profile_is_clangs) {
    using cppl::driver::Policy;
    const Options none = read({"-c", "x.cpp"});
    CPPL_CHECK(none.profile == Policy::Ordinary);
    CPPL_CHECK(none.profile_requests.empty());

    const Options safe = read({"-c", "x.cpp", "--cppl-profile=memory-safe"});
    CPPL_CHECK(safe.errors.empty());
    CPPL_CHECK(safe.profile == Policy::MemorySafe);
    CPPL_CHECK(safe.arguments == (std::vector<std::string>{"-c", "x.cpp"}));

    for (const std::vector<std::string>& order :
         {std::vector<std::string>{"--cppl-profile=memory-safe-strict", "--cppl-profile=memory-safe"},
          std::vector<std::string>{"--cppl-profile=memory-safe", "--cppl-profile=memory-safe-strict"}}) {
        std::vector<std::string> arguments{"-c", "x.cpp"};
        arguments.insert(arguments.end(), order.begin(), order.end());
        const Options both = read(arguments);
        CPPL_CHECK(both.errors.empty());
        CPPL_CHECK(both.profile == Policy::MemorySafeStrict);
        CPPL_CHECK_EQ(both.profile_requests.size(), std::size_t{2});
    }

    // No other name, no other spelling, and no way to name the ordinary rules.
    for (const std::string& unknown :
         {std::string("--cppl-profile="), std::string("--cppl-profile=ordinary"),
          std::string("--cppl-profile=Memory-Safe"), std::string("--cppl-profile=memory_safe"),
          std::string("--cppl-profile=memory-safe "), std::string("--cppl-profile"),
          std::string("--cppl-profile-memory-safe")}) {
        const Options refused = read({"-c", "x.cpp", "--cppl-profile=memory-safe-strict", unknown});
        CPPL_CHECK_EQ(refused.errors.size(), std::size_t{1});
        CPPL_CHECK(refused.profile == Policy::MemorySafeStrict);
    }

    const Options clang = read({"--profile", "-c", "x.cpp"});
    CPPL_CHECK(clang.errors.empty());
    CPPL_CHECK(clang.profile == Policy::Ordinary);
    CPPL_CHECK(clang.arguments == (std::vector<std::string>{"--profile", "-c", "x.cpp"}));
}

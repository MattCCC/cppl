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

using cppl::driver::handed_options;
using cppl::driver::HandedOptions;
using cppl::driver::Options;
using cppl::driver::parse;
using cppl::driver::separate_values;
using cppl::driver::without_handed_rule;
using cppl::driver::without_printing;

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

// SPEC: ARITH-014. What `-Wp,` and `-Xpreprocessor` hand on is one list, in the
// order of the command. An option that is not known to be done once the source
// is preprocessed is one the compile of its text would lose.
CPPL_TEST(what_is_handed_to_the_preprocessor_is_told_apart) {
    using Arguments = std::vector<std::string>;
    const auto reads = [](const Arguments& given, const Arguments& words) {
        const HandedOptions handed = handed_options(given);
        CPPL_CHECK(!handed.other.has_value());
        CPPL_CHECK_EQ(handed.preprocessing, words);
    };
    reads({}, {});
    reads({"-O2", "-DX=1", "main.cpp"}, {});
    reads({"-Wp,-DX=1,-UY"}, {"-DX=1", "-UY"});
    reads({"-Wp,,-D,,X=1,"}, {"-D", "X=1"});
    reads({"-Xpreprocessor", "-D", "-Xpreprocessor", "X=1"}, {"-D", "X=1"});
    reads({"-Wp,-D", "-O2", "-Xpreprocessor", "X=1"}, {"-D", "X=1"});
    reads({"-Wp,-D,-fopenmp"}, {"-D", "-fopenmp"}); // the name of a macro, if not a good one
    reads({"-Wp,-MD,unit.d", "-Wp,-MP"}, {"-MP"});  // the first is the driver's own `-MD`
    reads({"-Xclang", "-Wp,-fopenmp", "-Xlinker", "-Xpreprocessor", "-O2"}, {});
    reads({"-Wp,-DX=1", "--", "-Wp,-fopenmp"}, {"-DX=1"});

    const auto loses = [](const Arguments& given, const std::string& option, const std::string& written) {
        const HandedOptions handed = handed_options(given);
        CPPL_CHECK(handed.other.has_value());
        CPPL_CHECK_EQ(handed.other->option, option);
        CPPL_CHECK_EQ(handed.other->written, written);
    };
    loses({"-Wp,-fopenmp"}, "-fopenmp", "-Wp,-fopenmp");
    loses({"-Xpreprocessor", "-fopenmp"}, "-fopenmp", "-Xpreprocessor -fopenmp");
    loses({"-Wp,-DX=1,-O2,-fopenmp"}, "-O2", "-Wp,-DX=1,-O2,-fopenmp");
    loses({"-Wp,-no-such-option"}, "-no-such-option", "-Wp,-no-such-option");
    // `-DX` is one word, and what follows it is no value. `-D` alone lacks its own.
    loses({"-Wp,-DX,X=1"}, "X=1", "-Wp,-DX,X=1");
    loses({"-DX=1", "-Wp,-D", "main.cpp"}, "-D", "-Wp,-D");
    // Names that only begin as a known one does.
    for (const char* option : {"-Pfoo", "-Cfoo", "-dDx", "-dM", "-undefined", "-vx", "-MPx", "-MD", "-MF", "-Hx"}) {
        loses({std::string("-Wp,-DX=1,") + option}, option, std::string("-Wp,-DX=1,") + option);
    }
}

CPPL_TEST(what_cppl_reads_is_printed_as_it_reads_it) {
    using Arguments = std::vector<std::string>;
    CPPL_CHECK_EQ(without_printing({"-O2", "-DX=1", "main.cpp"}), (Arguments{"-O2", "-DX=1", "main.cpp"}));
    CPPL_CHECK_EQ(without_printing({"-C", "-CC", "-P", "-dD", "-dI", "--comments", "--comments-in-macros",
                                    "--no-line-commands", "-DX=1"}),
                  (Arguments{"-DX=1"}));
    CPPL_CHECK_EQ(without_printing({"-Wp,-C,-DX=1,-P", "-Wp,-dI", "-Xpreprocessor", "-CC", "main.cpp"}),
                  (Arguments{"-Xpreprocessor", "-DX=1", "main.cpp"}));
    // One that drops nothing is the command as it was written.
    CPPL_CHECK_EQ(without_printing({"-Wp,-DX=1,-UY"}), (Arguments{"-Wp,-DX=1,-UY"}));
    // A value is no option, wherever it stands.
    CPPL_CHECK_EQ(without_printing({"-D", "-P", "-Wp,-D,-C", "-Xpreprocessor", "-I", "-Xpreprocessor", "-P"}),
                  (Arguments{"-D", "-P", "-Wp,-D,-C", "-Xpreprocessor", "-I", "-Xpreprocessor", "-P"}));
    CPPL_CHECK_EQ(without_printing({"-Wp,-P,-D", "-Wp,-C,-dD"}),
                  (Arguments{"-Xpreprocessor", "-D", "-Xpreprocessor", "-C"}));
    // Only inputs follow `--`.
    CPPL_CHECK_EQ(without_printing({"-P", "--", "-P", "-C"}), (Arguments{"--", "-P", "-C"}));
}

CPPL_TEST(a_rule_that_cppl_reads_has_the_target_it_names) {
    using Arguments = std::vector<std::string>;
    CPPL_CHECK_EQ(without_handed_rule({"-Wp,-MT,name,-DX=1,-MP", "-Wp,-MQname,-MV", "main.cpp"}),
                  (Arguments{"-Xpreprocessor", "-DX=1", "main.cpp"}));
    CPPL_CHECK_EQ(without_handed_rule({"-Xpreprocessor", "-MT", "-Xpreprocessor", "name"}), Arguments{});
    // The driver's own are for the caller to leave out, and `-MG` says how the
    // source reads: whether a header may be missing.
    CPPL_CHECK_EQ(without_handed_rule({"-MD", "-MT", "name", "-Wp,-MG"}), (Arguments{"-MD", "-MT", "name", "-Wp,-MG"}));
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
    const Options reported = read({"trust-report", "--json", "x.cpp"});
    CPPL_CHECK(reported.command == Command::TrustReport);
    CPPL_CHECK(reported.errors.empty());
    CPPL_CHECK(read({"trust_report", "x.cpp"}).command == Command::Build);
    CPPL_CHECK_EQ(read({"prove", "--json", "--cppl-trust-report", "x.cpp"}).errors.size(), std::size_t{1});
    // `--json` and `--coverage` are C++L's after a command that takes them,
    // and are then not given to Clang.
    for (const char* command : {"check", "prove", "explain", "trust-report"}) {
        const Options json = read({command, "--json", "x.cpp"});
        CPPL_CHECK(json.json_diagnostics);
        CPPL_CHECK(json.errors.empty());
        CPPL_CHECK_EQ(json.arguments.size(), std::size_t{1});
        // The earlier spelling.
        CPPL_CHECK(read({command, "--cppl-json", "x.cpp"}).json_diagnostics);
    }
    const Options covered = read({"check", "--coverage", "--json", "x.cpp"});
    CPPL_CHECK(covered.coverage);
    CPPL_CHECK(covered.json_diagnostics);
    CPPL_CHECK(covered.errors.empty());
    CPPL_CHECK_EQ(covered.arguments.size(), std::size_t{1});
    CPPL_CHECK_EQ(read({"check", "--coverage", "--cppl-trust-report", "x.cpp"}).errors.size(), std::size_t{1});
    CPPL_CHECK_EQ(read({"check", "--coverage"}).errors.size(), std::size_t{1});
    // Anywhere else they are Clang's: a build's `--coverage` instruments for
    // gcov, whichever way the build is spelled.
    for (const std::vector<std::string>& words : std::vector<std::vector<std::string>>{
             {"--coverage", "x.cpp"},
             {"build", "--coverage", "x.cpp"},
             {"prove", "--coverage", "x.cpp"},
             {"explain", "--coverage", "x.cpp"},
             {"trust-report", "--coverage", "x.cpp"},
             {"--json", "x.cpp"},
             {"build", "--json", "x.cpp"},
         }) {
        const Options clang = read(words);
        CPPL_CHECK(!clang.coverage);
        CPPL_CHECK(!clang.json_diagnostics);
        CPPL_CHECK(clang.errors.empty());
        CPPL_CHECK_EQ(clang.arguments.size(), std::size_t{2});
    }
    // An option's value is never read as an option of C++L's.
    const Options named = read({"check", "-o", "--coverage", "-MF", "--json", "x.cpp"});
    CPPL_CHECK(!named.coverage);
    CPPL_CHECK(!named.json_diagnostics);
    CPPL_CHECK_EQ(named.arguments.size(), std::size_t{5});
    // `--cppl-coverage` never was an option.
    CPPL_CHECK_EQ(read({"check", "--cppl-coverage", "x.cpp"}).errors.size(), std::size_t{1});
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

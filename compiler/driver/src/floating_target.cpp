#include "floating_target.hpp"

#include "cppl/clang/bridge.hpp"
#include "cppl/driver/options.hpp"
#include "cppl/driver/scratch.hpp"
#include "target.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <filesystem>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::driver::detail {

namespace {

constexpr std::string_view kRule = " (SPEC.md FLOAT-004)";

// What a `-dM` dump of a target whose `float` and `double` are binary32 and
// binary64 with infinities, a quiet NaN and subnormals defines.
struct Expected {
    std::string_view macro;
    std::string_view value;
};

constexpr auto kExpected = std::to_array<Expected>({
    {"__FLT_RADIX__", "2"},
    {"__SIZEOF_FLOAT__", "4"},
    {"__SIZEOF_DOUBLE__", "8"},
    {"__FLT_MANT_DIG__", "24"},
    {"__DBL_MANT_DIG__", "53"},
    {"__FLT_MAX_EXP__", "128"},
    {"__DBL_MAX_EXP__", "1024"},
    {"__FLT_MIN_EXP__", "(-125)"},
    {"__DBL_MIN_EXP__", "(-1021)"},
    {"__FLT_HAS_INFINITY__", "1"},
    {"__DBL_HAS_INFINITY__", "1"},
    {"__FLT_HAS_QUIET_NAN__", "1"},
    {"__DBL_HAS_QUIET_NAN__", "1"},
    {"__FLT_HAS_DENORM__", "1"},
    {"__DBL_HAS_DENORM__", "1"},
    {"__FINITE_MATH_ONLY__", "0"},
});

// Options that only restore IEEE 754 semantics or bear on nothing the model
// states: a library call's `errno`, which rounding mode code may run in
// (the default one is assumed and reported), and whether traps may be
// assumed off (they are).
constexpr auto kHarmless = std::to_array<std::string_view>({
    "-fno-unsafe-math-optimizations",
    "-fno-associative-math",
    "-fno-reciprocal-math",
    "-fno-finite-math-only",
    "-fhonor-infinities",
    "-fhonor-nans",
    "-fsigned-zeros",
    "-fno-approx-func",
    "-fmath-errno",
    "-fno-math-errno",
    "-frounding-math",
    "-fno-rounding-math",
    "-ftrapping-math",
    "-fno-trapping-math",
    "-ffp-exception-behavior=ignore",
    "-ffp-exception-behavior=maytrap",
    "-ffp-exception-behavior=strict",
    "-ffp-eval-method=source",
    "-fexcess-precision=standard",
    "-mfpmath=sse",
    "-fstrict-float-cast-overflow",
    "-fno-strict-float-cast-overflow",
});

// Prefixes of the options that bear on floating-point evaluation. One of them
// not read above makes floating-point code unmodeled, whatever it does.
constexpr auto kFamily = std::to_array<std::string_view>({
    "-ffp-",
    "-ffast-math",
    "-fno-fast-math",
    "-funsafe-math",
    "-fassociative-math",
    "-freciprocal-math",
    "-ffinite-math",
    "-fno-honor-",
    "-fno-signed-zeros",
    "-fapprox-func",
    "-fdenormal-fp-math",
    "-mdaz-ftz",
    "-fexcess-precision",
    "-fcx-",
    "-fno-cx-",
    "-fcomplex-arithmetic",
    "-mfpmath",
    "-msoft-float",
    "-mhard-float",
    "-mfloat-abi",
    "-mno-sse",
    "-mno-80387",
    "-mno-x87",
    "-mno-fp-ret-in-387",
    "-Ofast",
    "-Xclang",
    "-mllvm",
    "-Xarch",
});

std::string_view trimmed(std::string_view text) {
    while (!text.empty() && (text.front() == ' ' || text.front() == '\t')) {
        text.remove_prefix(1);
    }
    while (!text.empty() && (text.back() == ' ' || text.back() == '\t' || text.back() == '\r')) {
        text.remove_suffix(1);
    }
    return text;
}

// The words of `text` that `separators` keep apart.
std::vector<std::string_view> words(std::string_view text, std::string_view separators) {
    std::vector<std::string_view> found;
    std::size_t start = text.find_first_not_of(separators);
    while (start != std::string_view::npos) {
        const std::size_t end = std::min(text.find_first_of(separators, start), text.size());
        found.push_back(text.substr(start, end - start));
        start = text.find_first_not_of(separators, end);
    }
    return found;
}

// The options a configuration file of Clang holds, where each of its lines is
// blank, a comment or options written as plain words. Quotes, a line continued
// on the next, a file it includes, `<CFGDIR>` and an option that `$` moves
// behind the command line have readings of Clang's own: a file with any of
// them is not read.
std::optional<std::vector<std::string>> plain_options(const std::string& file) {
    const std::optional<std::string> text = read_answer(file);
    if (!text.has_value()) {
        return std::nullopt;
    }
    std::vector<std::string> options;
    for (const std::string_view written : words(*text, "\n")) {
        const std::string_view line = trimmed(written);
        if (line.starts_with('#')) {
            continue;
        }
        const bool plain = std::ranges::all_of(line, [](char byte) {
            return byte == '\t' || (byte >= ' ' && byte <= '~' && !std::string_view("\"'\\@$<>").contains(byte));
        });
        if (!plain) {
            return std::nullopt;
        }
        for (const std::string_view option : words(line, " \t")) {
            options.emplace_back(option);
        }
    }
    return options;
}

bool floating_pragma_words(const std::vector<std::string_view>& pragma) {
    if (pragma.empty()) {
        return false;
    }
    // `STDC FP_CONTRACT`, `STDC FENV_ACCESS`, `STDC FENV_ROUND` and
    // `STDC CX_LIMITED_RANGE` all bear on floating-point evaluation.
    if (pragma[0] == "STDC") {
        return true;
    }
    if (pragma[0] == "float_control" || pragma[0] == "fenv_access" || pragma[0] == "fp_contract" || pragma[0] == "fp") {
        return true;
    }
    if (pragma.size() >= 2 && pragma[0] == "clang" && pragma[1] == "fp") {
        return true;
    }
    // `GCC optimize` and `GCC push_options` may turn on any optimization,
    // fast-math among them.
    return pragma.size() >= 2 && pragma[0] == "GCC" && (pragma[1] == "optimize" || pragma[1] == "push_options");
}

} // namespace

std::optional<std::string> floating_macros_refusal(std::string_view dump) {
    if (defined_value(dump, "__FAST_MATH__").has_value()) {
        return "the program is compiled with fast-math, which relaxes IEEE 754" + std::string(kRule);
    }
    for (const Expected& expected : kExpected) {
        const std::optional<std::string> value = defined_value(dump, expected.macro);
        if (!value.has_value() || *value != expected.value) {
            return "the target does not define " + std::string(expected.macro) + " as " + std::string(expected.value) +
                   ", which IEC 559 binary32 and binary64 have" + std::string(kRule);
        }
    }
    // On x86, `float` and `double` are evaluated in SSE registers only where
    // the target says so; the x87 unit holds excess precision.
    const bool x86 = defined_value(dump, "__x86_64__").has_value() || defined_value(dump, "__i386__").has_value();
    if (x86 &&
        (!defined_value(dump, "__SSE_MATH__").has_value() || !defined_value(dump, "__SSE2_MATH__").has_value())) {
        return "the target evaluates 'float' or 'double' outside SSE registers, where the x87 unit holds excess "
               "precision" +
               std::string(kRule);
    }
    return std::nullopt;
}

std::optional<std::string> floating_options_refusal(const std::vector<std::string>& arguments) {
    // Clang contracts `a * b + c` into a fused multiply-add by default in C++,
    // so contraction must be turned off by name.
    bool contraction_off = false;
    for (std::size_t index = 0; index < arguments.size(); ++index) {
        const std::string& argument = arguments[index];
        const std::size_t values = separate_values(argument);
        if (argument == "-ffp-contract=off" || argument == "-ffp-model=strict") {
            contraction_off = true;
        } else if (argument == "-ffp-contract=on" || argument == "-ffp-contract=fast" ||
                   argument == "-ffp-contract=fast-honor-pragmas" || argument == "-ffp-model=precise" ||
                   argument == "-fno-fast-math") {
            contraction_off = false;
        } else if (std::ranges::find(kHarmless, argument) == kHarmless.end() &&
                   std::ranges::any_of(kFamily,
                                       [&](std::string_view prefix) { return argument.starts_with(prefix); })) {
            return "the program is compiled with '" + argument +
                   "', which bears on floating-point evaluation in a way this compiler does not model" +
                   std::string(kRule);
        }
        index += values;
    }
    if (!contraction_off) {
        return std::string("floating-point contraction is not turned off, so 'a * b + c' may be evaluated with one "
                           "rounding; compile with -ffp-contract=off") +
               std::string(kRule);
    }
    return std::nullopt;
}

std::optional<std::string> floating_pragma(std::string_view preprocessed) {
    std::size_t start = 0;
    while (start < preprocessed.size()) {
        std::size_t end = preprocessed.find('\n', start);
        if (end == std::string_view::npos) {
            end = preprocessed.size();
        }
        std::string_view line = trimmed(preprocessed.substr(start, end - start));
        start = end + 1;
        if (!line.starts_with('#')) {
            continue;
        }
        line = trimmed(line.substr(1));
        if (!line.starts_with("pragma") || line.size() == 6 || (line[6] != ' ' && line[6] != '\t')) {
            continue;
        }
        const std::string_view text = trimmed(line.substr(6));
        if (floating_pragma_words(words(text, " \t()"))) {
            return std::string(text);
        }
    }
    return std::nullopt;
}

std::optional<std::string> evaluation_method(const std::string& clang, const std::vector<std::string>& arguments,
                                             Language language) {
    const ScratchDirectory scratch;
    const std::filesystem::path probe = scratch.path() / "evaluation.cpp";
    if (scratch.path().empty() || !write_scratch_file(probe, "__FLT_EVAL_METHOD__\n")) {
        return std::nullopt;
    }
    std::vector<std::string> asked;
    for (std::size_t index = 0; index < arguments.size();) {
        const std::size_t end = std::min(arguments.size(), index + 1 + separate_values(arguments[index]));
        if (!arguments[index].starts_with("-M")) {
            asked.insert(asked.end(), arguments.begin() + static_cast<std::ptrdiff_t>(index),
                         arguments.begin() + static_cast<std::ptrdiff_t>(end));
        }
        index = end;
    }
    asked.insert(asked.end(), {"-Wno-everything", "-x", source_type(language), "-E", "-P", probe.string()});
    const std::optional<std::string> answer = ask_driver(clang, asked, scratch.path() / "evaluation.out");
    if (!answer.has_value()) {
        return std::nullopt;
    }
    std::string_view value = *answer;
    while (!value.empty() && (value.back() == '\n' || value.back() == '\r' || value.back() == ' ')) {
        value.remove_suffix(1);
    }
    while (!value.empty() && (value.front() == '\n' || value.front() == ' ')) {
        value.remove_prefix(1);
    }
    return std::string(value);
}

clangbridge::FloatingTarget floating_target(const std::string& clang, const std::vector<std::string>& arguments,
                                            std::string_view macros,
                                            const std::vector<std::string>& configuration_files, Language language) {
    const auto refused = [](std::string reason) {
        return clangbridge::FloatingTarget{false, std::move(reason)};
    };
    if (std::optional<std::string> reason = floating_macros_refusal(macros)) {
        return refused(std::move(*reason));
    }
    // The driver reads the options of its configuration files before those of
    // the command line.
    std::vector<std::string> options;
    for (const std::string& file : configuration_files) {
        const std::optional<std::vector<std::string>> held = plain_options(file);
        if (!held.has_value()) {
            return refused("the driver reads the configuration file '" + file +
                           "', which holds more than plain options, so how floating-point code is evaluated is not "
                           "read from it" +
                           std::string(kRule));
        }
        options.insert(options.end(), held->begin(), held->end());
    }
    options.insert(options.end(), arguments.begin(), arguments.end());
    if (std::optional<std::string> reason = floating_options_refusal(options)) {
        return refused(std::move(*reason));
    }
    const std::optional<std::string> method = evaluation_method(clang, arguments, language);
    if (!method.has_value() || *method != "0") {
        return refused("the program is compiled with __FLT_EVAL_METHOD__ " + method.value_or("unknown") +
                       ", not 0, so 'float' and 'double' may be evaluated with excess precision" + std::string(kRule));
    }
    return clangbridge::FloatingTarget{true, {}};
}

} // namespace cppl::driver::detail

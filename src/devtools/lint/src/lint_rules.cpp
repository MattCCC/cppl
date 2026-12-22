#include "cppl/devtools/lint.hpp"

#include <algorithm>
#include <array>
#include <optional>
#include <span>
#include <string_view>

// The rules of `cppl-dev lint` and their stable codes (tools/cppl-dev/README.md,
// "Linting"). A code names one meaning for good: a rule that is withdrawn keeps
// its code out of use.
namespace cppl::devtools::lint {

namespace {

// clang-format off
constexpr std::array kRules = {
    // The compiler's diagnostics, one code per category of
    // compiler/diagnostics/include/cppl/diagnostics/diagnostic.hpp. The level
    // is the diagnostic's own; `fixed` applies when it is an error.
    Rule{"cppl.compiler.cppl-syntax", Level::Error, Origin::Compiler, false,
         "A C++L construct is malformed.",
         "Correct the construct as docs/GRAMMAR.md writes it."},
    Rule{"cppl.compiler.cpp-semantic", Level::Error, Origin::Compiler, false,
         "Clang rejected the C++.",
         "Fix the C++ error Clang reports."},
    Rule{"cppl.compiler.elaboration", Level::Error, Origin::Compiler, false,
         "A construct could not be given formal meaning.",
         "Restate it inside the verified subset (docs/STATUS.md)."},
    Rule{"cppl.compiler.unsupported-semantics", Level::Error, Origin::Compiler, false,
         "The code, or the build configuration, is outside what C++L models.",
         "The message and its notes name what is not modeled: change that construct or configuration, or keep "
         "it out of verified code."},
    Rule{"cppl.compiler.proof-failure", Level::Error, Origin::Compiler, false,
         "An obligation was not discharged.",
         "Run 'cppl explain' on the file: fix the implementation, the Law, or give the proof the step it lacks."},
    Rule{"cppl.compiler.kernel-rejection", Level::Error, Origin::Compiler, false,
         "The proof kernel did not accept the evidence offered for a claim.",
         "Run 'cppl explain' on the file: its notes give the goal and why the evidence was refused. Fix the proof, "
         "the Law or the implementation."},
    Rule{"cppl.compiler.verification-interface", Level::Error, Origin::Compiler, false,
         "A contract of another translation unit is not available here.",
         "Emit the other unit's interface and import it ('--cppl-emit-interface', '--cppl-import-interface')."},
    Rule{"cppl.compiler.policy", Level::Error, Origin::Compiler, false,
         "The build policy refuses the result.",
         "Meet the policy the build selects, or select another profile on purpose."},
    Rule{"cppl.compiler.style", Level::Warning, Origin::Compiler, false,
         "Canonical formatting is violated.",
         "Run 'cppl-format' on the file."},
    Rule{"cppl.compiler.partial-correctness", Level::Warning, Origin::Compiler, false,
         "A contract is proven for partial correctness only: it holds if the function returns.",
         "The message names what is not shown to return: a loop, recursion, a call or an unsafe block. Establish "
         "its termination, or accept the contract as partial."},
    Rule{"cppl.compiler.internal", Level::Error, Origin::Compiler, false,
         "The compiler failed. This is never a verification result.",
         "Report it with 'cppl-dev reproduce'."},
    // A category this linter does not know yet: reported, never dropped.
    Rule{"cppl.compiler.other", Level::Error, Origin::Compiler, false,
         "A compiler diagnostic of a category this linter does not know.",
         "Update cppl-dev to the compiler's release."},

    // What the documents record, reported by the linter.
    Rule{"cppl.obligation.unresolved", Level::Error, Origin::Record, true,
         "An obligation is UNRESOLVED.",
         "Run 'cppl explain --cppl-obligation=<id>' on the file to see the goal and what is known."},
    Rule{"cppl.claim.trusted", Level::Warning, Origin::Record, false,
         "A claim is TRUSTED: it is assumed, and nothing proves it.",
         "Prove it, or keep the trusted Law and record why it is believed."},
    Rule{"cppl.claim.unsafe", Level::Warning, Origin::Record, false,
         "A claim is UNSAFE: its guarantees are suspended.",
         "Keep the unsafe region as small as possible and validate what leaves it."},
    Rule{"cppl.claim.unverified", Level::Warning, Origin::Record, false,
         "A claim is UNVERIFIED: no verification was attempted for it.",
         "Verify it, or state why it stays outside verification."},
    Rule{"cppl.claim.runtime-checked", Level::Note, Origin::Record, false,
         "A claim is RUNTIME-CHECKED: it is established by a check at run time, not by a proof.",
         "Nothing, if a runtime check is intended; prove it statically where the value is known."},
    Rule{"cppl.claim.rests-on-trusted", Level::Note, Origin::Record, false,
         "A claim is PROVEN relative to trusted Laws, and holds only if they do.",
         "Review the trusted Laws it names, or prove them.", false, true},
    Rule{"cppl.claim.rests-on-unsafe", Level::Note, Origin::Record, false,
         "A PROVEN claim depends on an unsafe block.",
         "Review the unsafe blocks it names.", false, true},
    Rule{"cppl.claim.unknown-status", Level::Error, Origin::Record, true,
         "A claim has a status this linter does not know, so whether it is established cannot be read.",
         "Update cppl-dev to the compiler's release. A refusal: it cannot be lowered or suppressed."},
    Rule{"cppl.contract.vacuous", Level::Warning, Origin::Record, false,
         "A contract holds vacuously: no path of the function's body returns normally, so its "
         "postcondition constrains nothing.",
         "Check that the function can return; a contract that holds vacuously proves nothing about results."},
    Rule{"cppl.trust.unused", Level::Warning, Origin::Record, false,
         "A trusted Law is assumed and no proven claim of its unit rests on it.",
         "Remove it, or note why it is kept: an unused assumption is easy to start relying on unreviewed.", false,
         true},
    Rule{"cppl.law.unused", Level::Note, Origin::Record, false,
         "A proven Law that no claim of the linted units uses.",
         "Nothing, if it is a specification in its own right; otherwise use it or remove it. Units not "
         "linted may still use it.", true, true},
    Rule{"cppl.proof.unused", Level::Note, Origin::Record, false,
         "A proven standalone proof whose result no claim of the linted units uses.",
         "Nothing, if it states a fact worth keeping; otherwise use it or remove it. Units not linted may "
         "still use it.", true, true},
    Rule{"cppl.results.incomplete", Level::Warning, Origin::Record, false,
         "The compiler reported an error that is not about an obligation, so claims may be missing.",
         "Fix the compiler errors first; until then the findings do not cover the whole unit."},
    Rule{"cppl.results.missing", Level::Error, Origin::Record, true,
         "The compiler wrote no results for a unit, or results its exit status contradicts.",
         "Run the 'cppl check' command the linter names on the file to see why."},

    // About the linter's own input.
    Rule{"cppl.lint.suppression-unused", Level::Warning, Origin::Linter, false,
         "A suppression matched no finding.",
         "Remove it: a stale suppression would hide a future finding.", true},
    Rule{"cppl.lint.suppression-invalid", Level::Error, Origin::Linter, true,
         "A suppression comment is malformed, names no rule, has no reason, or names a refusal.",
         "Write it as '// cppl-lint: allow <rule> -- <reason>'. A refusal cannot be suppressed."},
    Rule{"cppl.lint.not-checked", Level::Note, Origin::Linter, false,
         "Some rules were not run here, so that none of their findings is reported says nothing.",
         "Run 'cppl-dev lint' over the project for the rules it names; turn this note off once that is known."},
};
// clang-format on

} // namespace

std::string_view describe(Level level) {
    switch (level) {
        case Level::Off:
            return "off";
        case Level::Note:
            return "note";
        case Level::Warning:
            return "warning";
        case Level::Error:
            return "error";
    }
    return "error";
}

std::optional<Level> parse_level(std::string_view text) {
    for (const Level level : {Level::Off, Level::Note, Level::Warning, Level::Error}) {
        if (describe(level) == text) {
            return level;
        }
    }
    return std::nullopt;
}

std::span<const Rule> rules() {
    return kRules;
}

const Rule* find_rule(std::string_view id) {
    const auto* found = std::ranges::find(kRules, id, &Rule::id);
    return found == kRules.end() ? nullptr : &*found;
}

const Rule* compiler_rule(std::string_view category) {
    constexpr std::string_view kPrefix = "cppl.compiler.";
    for (const Rule& rule : kRules) {
        if (rule.origin == Origin::Compiler && rule.id.substr(kPrefix.size()) == category &&
            rule.id != "cppl.compiler.other") {
            return &rule;
        }
    }
    return nullptr;
}

std::optional<Format> parse_format(std::string_view text) {
    if (text == "text") {
        return Format::Text;
    }
    if (text == "json") {
        return Format::Json;
    }
    if (text == "sarif") {
        return Format::Sarif;
    }
    return std::nullopt;
}

} // namespace cppl::devtools::lint

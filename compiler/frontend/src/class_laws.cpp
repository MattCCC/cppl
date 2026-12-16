// Laws and proofs declared in a class (SPEC.md LAW-005, LAW-006).
//
// What one states is stated of an object of its class, so its projection is a
// `const` member function of that class: `this`, member lookup and access mean
// there what they mean in any member function. A member is found by ordinary
// member lookup, though, and no ordinary C++ may find a Law (SPEC.md LAW-008):
// the detection of a member named as the Law is would see it in the program
// verified and not in the program run. So the member has a name ordinary C++
// cannot write, and only the propositions that may name the Law are given it.

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/frontend/projection.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"
#include "projector.hpp"

#include <algorithm>
#include <cstddef>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::frontend {

using detail::projector::Generated;
using detail::projector::Projector;
using detail::projector::resume_at;

// The laws of the class `owner` that a declaration at byte `offset` of the
// scanned text may name: those declared up to it, itself included, as a
// declaration of a namespace's Law sees itself. Applying one that is not stated
// yet is refused where it is stated to the formal core.
std::vector<std::string_view> Projector::class_laws(const std::optional<ClassScope>& owner, std::size_t offset) const {
    std::vector<std::string_view> names;
    if (!owner.has_value()) {
        return names;
    }
    for (const LawDeclaration& law : syntax.laws) {
        if (law.owner.has_value() && law.owner->body == owner->body && law.range.span.offset <= offset &&
            std::ranges::find(names, std::string_view(law.name)) == names.end()) {
            names.push_back(law.name);
        }
    }
    return names;
}

std::string Projector::class_law_name(std::string_view name) const {
    return options.generated_prefix + std::string(kClassLawWord) + std::string(name);
}

// `text`, generated from a class-scope Law or proof at `at`, with each
// application of one of `names` naming the member that Law is projected into.
//
// A Law is found before any ordinary declaration of its name (SPEC.md LAW-008),
// so an unqualified application is the Law's. A name written after `::`, `.` or
// `->` is ordinary C++'s, and so is one written as a value: a parameter, a
// binder or a data member. A declaration writing the name both ways may mean a
// parameter hiding the Law, and which it means is C++ lookup this does not
// repeat, so it is refused by name rather than resolved by position.
//
// The generated name is longer than the written one, so the text after it
// resumes at the column it had (SPEC.md ERASE-018).
Generated Projector::naming_class_laws(const Generated& stated, const std::vector<std::string_view>& names,
                                       const source::SourceLocation& at) {
    if (names.empty()) {
        return stated;
    }
    const TokenStream analysis = lex(stated.text, {}, stream.dialect());
    const std::vector<Token>& tokens = analysis.tokens();
    std::vector<source::ByteSpan> applications;
    std::vector<std::string_view> applied;
    std::vector<std::string_view> valued;
    for (std::size_t index = 0; index < tokens.size(); ++index) {
        const Token& token = tokens[index];
        if (token.kind != TokenKind::Identifier || std::ranges::find(names, token.text) == names.end()) {
            continue;
        }
        if (index > 0 &&
            (tokens[index - 1].text == "::" || tokens[index - 1].text == "." || tokens[index - 1].text == "->" ||
             tokens[index - 1].text == ".*" || tokens[index - 1].text == "->*")) {
            continue;
        }
        if (index + 1 < tokens.size() && tokens[index + 1].is_punctuator("(")) {
            applications.push_back(token.span);
            applied.push_back(token.text);
        } else {
            valued.push_back(token.text);
        }
    }
    const auto misused = std::ranges::find_first_of(applied, valued);
    if (misused != applied.end()) {
        diagnostics::Diagnostic diagnostic;
        diagnostic.severity = diagnostics::Severity::Error;
        diagnostic.category = diagnostics::Category::UnsupportedSemantics;
        diagnostic.location = at;
        diagnostic.message = "'" + std::string(*misused) +
                             "' names a law of this class, and is written here both as an application and as a value";
        diagnostic.notes.push_back(
            diagnostics::Note{"rename the law, or the parameter, binder or member of its name (SPEC.md LAW-008)", at});
        projection.diagnostics.push_back(std::move(diagnostic));
        return stated;
    }

    Generated named;
    std::size_t from = 0;
    const auto keep = [&](std::size_t end) {
        for (const Projection::Copy& copy : stated.copies) {
            const std::size_t begin = std::max(from, copy.analysis);
            const std::size_t stop = std::min(end, copy.analysis + copy.original.length);
            if (begin < stop) {
                named.copies.push_back(
                    Projection::Copy{named.text.size() + (begin - from),
                                     source::ByteSpan{copy.original.offset + (begin - copy.analysis), stop - begin}});
            }
        }
        named.text.append(stated.text, from, end - from);
        from = end;
    };
    for (const source::ByteSpan& application : applications) {
        keep(application.offset);
        named += class_law_name(std::string_view(stated.text).substr(application.offset, application.length));
        named += resume_at(analysis, application.end());
        from = application.end();
    }
    keep(stated.text.size());
    return named;
}

// `declarations` where the class-scope declaration at `span` stood: members of
// its class, with the directives it held stated after them.
Generated Projector::in_class_scope(const Generated& declarations, const source::ByteSpan& span) const {
    Generated scoped;
    scoped += declarations;
    scoped += detail::projector::directives_within(stream, span);
    scoped += resume_at(stream, span.end());
    return scoped;
}

} // namespace cppl::frontend

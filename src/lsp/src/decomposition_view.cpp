#include "cppl/lsp/decomposition_view.hpp"

#include "cppl/elaboration/elaborate.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/lsp/protocol.hpp"
#include "cppl/source/location.hpp"

#include <algorithm>
#include <cstddef>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::lsp {
namespace {

// Whether `offset` falls inside the arm block of `statement`.
//
// `arms_span` covers '{' through '}' inclusive, so an offset on either brace
// counts as inside: completing right after typing '{' is the common case.
bool encloses(const frontend::ProofStatement& statement, std::size_t offset) {
    const source::ByteSpan& span = statement.arms_span;
    return span.length != 0 && offset >= span.offset && offset <= span.end();
}

// `induction` is included: its arms are the principle's cases, which the
// compiler records the same way, so the same completion and hover serve it.
bool is_decomposition(const frontend::ProofStatement& statement) {
    return statement.kind == frontend::ProofStatementKind::Cases ||
           statement.kind == frontend::ProofStatementKind::Decompose ||
           statement.kind == frontend::ProofStatementKind::Induction;
}

// Whether the statement's text, keyword through closing brace, overlaps the
// bytes [from, to). An empty selection asks about the byte at the cursor.
bool overlaps(const frontend::ProofStatement& statement, std::size_t from, std::size_t to) {
    const source::ByteSpan& span = statement.span;
    if (from == to)
        return span.offset <= from && from < span.end();
    return from < to && span.length != 0 && span.offset < to && from < span.end();
}

// The innermost decomposition statement `wanted` accepts, searching the
// proof-step tree depth-first.
//
// Innermost wins: an arm of an outer `cases` may hold another `cases`, and the
// editor is completing in whichever one the cursor actually sits in.
template <typename Wanted>
const frontend::ProofStatement* innermost(const std::vector<frontend::ProofStatement>& statements,
                                          const Wanted& wanted) {
    const frontend::ProofStatement* found = nullptr;
    for (const frontend::ProofStatement& statement : statements) {
        for (const frontend::ProofArm& arm : statement.arms) {
            if (const frontend::ProofStatement* nested = innermost(arm.statements, wanted)) {
                return nested;
            }
        }
        if (is_decomposition(statement) && wanted(statement)) {
            found = &statement;
        }
    }
    return found;
}

// The innermost decomposition statement `wanted` accepts, in a proof or in a
// split on a runtime path.
template <typename Wanted>
const frontend::ProofStatement* innermost_site(const frontend::Syntax& syntax, const Wanted& wanted) {
    for (const frontend::ProofDeclaration& proof : syntax.proofs) {
        if (const frontend::ProofStatement* statement = innermost(proof.statements, wanted)) {
            return statement;
        }
    }
    // A split on a runtime path is one statement with the same arms, so the
    // same search finds the innermost split.
    for (const frontend::PathCaseSplit& split : syntax.path_splits) {
        for (const frontend::ProofArm& arm : split.statement.arms) {
            if (const frontend::ProofStatement* statement = innermost(arm.statements, wanted)) {
                return statement;
            }
        }
        if (wanted(split.statement)) {
            return &split.statement;
        }
    }
    return nullptr;
}

// The engine's record for the statement written at `location`.
//
// Records are matched by source location because that is what both sides
// already carry unchanged: the record is produced from the same
// `ProofStatement::location` the recognizer assigned.
const elaboration::SubjectStates* record_for(const std::vector<elaboration::SubjectStates>& recorded,
                                             const source::SourceLocation& location) {
    const auto match = std::ranges::find_if(
        recorded, [&](const elaboration::SubjectStates& entry) { return entry.location == location; });
    return match == recorded.end() ? nullptr : &*match;
}

// The arm of `site` that accounts for `state` in the text as written now: one
// spelled as its label or, where the compiler matched every arm, the one it
// found covering the state, which may be spelled as an alias of the label. The
// record can lag the text by an edit, so the arm it names counts only while
// it is still written.
const frontend::ProofArm* arm_for(const CaseSite& site, const elaboration::SubjectStates::State& state) {
    const std::vector<frontend::ProofArm>& arms = site.statement->arms;
    auto found = std::ranges::find_if(arms, [&](const frontend::ProofArm& arm) { return arm.spelling == state.label; });
    if (found == arms.end() && site.states->coverage_known && !state.covered_by.empty()) {
        found =
            std::ranges::find_if(arms, [&](const frontend::ProofArm& arm) { return arm.spelling == state.covered_by; });
    }
    return found == arms.end() ? nullptr : &*found;
}

// The compiler suggests binder names in the scope of this particular arm.
std::string arm_header(const elaboration::SubjectStates::State& state) {
    std::string text = state.label;
    if (!state.binders.empty()) {
        text += "(";
        for (std::size_t i = 0; i < state.binders.size(); ++i) {
            if (i != 0) {
                text += ", ";
            }
            text += state.binders[i];
        }
        text += ")";
    }
    return text;
}

// An arm skeleton for `state`, ready to insert.
std::string arm_skeleton(const elaboration::SubjectStates::State& state) {
    return arm_header(state) + " => {\n    \n}";
}

// Where the line holding byte `at` of `text` starts.
std::size_t line_start(std::string_view text, std::size_t at) {
    const std::size_t newline = at == 0 ? std::string_view::npos : text.rfind('\n', at - 1);
    return newline == std::string_view::npos ? 0 : newline + 1;
}

// The spaces and tabs that begin the line holding byte `at` of `text`.
std::string indentation(std::string_view text, std::size_t at) {
    const std::size_t start = line_start(text, at);
    const std::size_t end = std::min(text.find_first_not_of(" \t", start), text.size());
    return std::string(text.substr(start, end - start));
}

} // namespace

std::optional<CaseSite> enclosing_case_site(const frontend::Syntax& syntax,
                                            const std::vector<elaboration::SubjectStates>& recorded,
                                            std::size_t offset) {
    const frontend::ProofStatement* statement = innermost_site(
        syntax, [offset](const frontend::ProofStatement& candidate) { return encloses(candidate, offset); });
    if (statement == nullptr) {
        return std::nullopt;
    }
    return CaseSite{statement, record_for(recorded, statement->location)};
}

std::optional<CaseSite> case_site_overlapping(const frontend::Syntax& syntax,
                                              const std::vector<elaboration::SubjectStates>& recorded, std::size_t from,
                                              std::size_t to) {
    const frontend::ProofStatement* statement = innermost_site(
        syntax, [from, to](const frontend::ProofStatement& candidate) { return overlaps(candidate, from, to); });
    if (statement == nullptr) {
        return std::nullopt;
    }
    return CaseSite{statement, record_for(recorded, statement->location)};
}

std::optional<MissingCasesFix> missing_cases_fix(const CaseSite& site, std::string_view text) {
    if (site.statement == nullptr || site.states == nullptr || !site.states->coverage_known) {
        return std::nullopt;
    }
    std::vector<const elaboration::SubjectStates::State*> missing;
    for (const elaboration::SubjectStates::State& state : site.states->states) {
        if (!state.covered) {
            missing.push_back(&state);
        }
    }
    // The arm block must still be where the recognizer put it, `{` through
    // `}`, with an arm in it: a split with none is refused before the engine
    // records any coverage.
    const source::ByteSpan& arms = site.statement->arms_span;
    if (missing.empty() || site.statement->arms.empty() || arms.length < 2 || arms.end() > text.size() ||
        text[arms.offset] != '{' || text[arms.end() - 1] != '}') {
        return std::nullopt;
    }

    const std::size_t close = arms.end() - 1;
    const std::size_t brace_line = line_start(text, close);
    const std::size_t first_arm = site.statement->arms.front().label.offset;
    const std::string outer = indentation(text, site.statement->span.offset);
    // New arms line up with the written ones, or sit one level in from the
    // statement when the first arm is on the statement's own line.
    const std::string inner = line_start(text, first_arm) == line_start(text, site.statement->span.offset)
                                  ? outer + "    "
                                  : indentation(text, first_arm);
    std::string arms_text;
    for (const elaboration::SubjectStates::State* state : missing) {
        // Each arm starts a line of its own, a blank line after the arm before
        // it, as written arms are separated.
        arms_text += '\n';
        arms_text.append(inner).append(arm_header(*state)).append(" => {\n").append(inner).append("}\n");
    }

    MissingCasesFix fix;
    if (text.substr(brace_line, close - brace_line).find_first_not_of(" \t") == std::string_view::npos) {
        // The closing brace begins its line: the arms go on the lines above it.
        fix.replaced = {brace_line, 0};
        fix.text = std::move(arms_text);
    } else {
        // Something precedes the brace on its line, as in a split written on
        // one line: the arms go on lines of their own after it, and the brace,
        // in place of the spaces before it, onto the next.
        const std::size_t content_end = text.find_last_not_of(" \t", close - 1) + 1;
        fix.replaced = {content_end, close - content_end};
        fix.text = arms_text + outer;
    }
    fix.title = missing.size() == 1 ? "Add the missing case '" + missing.front()->label + "'"
                                    : "Add the " + std::to_string(missing.size()) + " missing cases";
    return fix;
}

std::vector<CompletionItem> missing_case_completions(const CaseSite& site) {
    if (site.statement == nullptr || site.states == nullptr) {
        return {};
    }

    std::vector<CompletionItem> items;
    for (std::size_t i = 0; i < site.states->states.size(); ++i) {
        const elaboration::SubjectStates::State& state = site.states->states[i];
        if (arm_for(site, state) != nullptr) {
            continue;
        }

        CompletionItem item;
        item.label = state.label;
        // A label a representation reserves has no C++ expression to resolve;
        // one spelled as an enumerator does. That is the distinction
        // `decomposition::LabelKind` draws, surfaced for the editor's icon.
        item.kind =
            state.label.find("::") == std::string::npos ? CompletionItemKind::Keyword : CompletionItemKind::EnumMember;
        item.detail = site.states->representation;
        item.documentation =
            site.states->induction ? "A case of " + site.states->provider + " over " + site.states->representation + "."
            : state.residual       ? "The state completing " + site.states->representation +
                                         "'s partition, derived by negating the others. It is a real semantic state, "
                                         "not a catch-all."
                             : "A state of " + site.states->representation + ", from " + site.states->provider + ".";
        item.insertText = arm_skeleton(state);
        // Two digits keep the provider's own order stable; no representation
        // here lists more than the 64 arms the recognizer admits.
        item.sortText = (i < 10 ? "0" : "") + std::to_string(i);
        items.push_back(std::move(item));
    }
    return items;
}

std::optional<Hover> case_site_hover(const CaseSite& site) {
    if (site.statement == nullptr || site.states == nullptr) {
        return std::nullopt;
    }

    const elaboration::SubjectStates& states = *site.states;
    std::string text = "`" + states.subject + "` : `" + states.representation + "`\n\n";
    if (states.induction) {
        // The principle's premises, as SPEC.md INDUCT-003 states them; which
        // of them a proof names is the proof's business.
        text += "Induction, by " + states.provider +
                ": the successor case assumes the claim at the predecessor and, for a bounded type, "
                "that the predecessor is below the maximum.\n\n";
    } else {
        text += states.product ? "Product decomposition, from " : "Sum decomposition, from ";
        text += states.provider + ".\n\n";
    }

    for (const elaboration::SubjectStates::State& state : states.states) {
        const frontend::ProofArm* arm = arm_for(site, state);
        const bool written = arm != nullptr;
        text += written ? "- [x] `" : "- [ ] `";
        text += arm_header(state);
        text += "`";
        if (state.residual) {
            text += " — residual";
        }
        // An arm spelled with an alias of the label, as the compiler matched it.
        if (written && arm->spelling != state.label) {
            text += " — written as `" + arm->spelling + "`";
        }
        // Accounted for, but by a claim that it cannot occur rather than by an
        // arm (SPEC.md CASE-004), so the checklist says which. This reads the
        // written syntax, so it states the claim and never whether it checked.
        if (written && arm->omitted) {
            text += " — omitted, claimed impossible by contradiction";
        }
        text += "\n";
    }
    return Hover{std::move(text), std::nullopt};
}

} // namespace cppl::lsp

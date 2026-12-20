#include "cppl/erasure/erase.hpp"

#include "boundaries.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/frontend/projection.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"

#include <algorithm>
#include <cstddef>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::erasure {

namespace {

// Reject malformed spans before computing `end()`: offset + length itself
// may overflow size_t. Untrusted projection metadata must not turn a wrapped
// interval into permission to erase a different part of a program.
bool within(source::ByteSpan span, std::size_t length) {
    return span.offset <= length && span.length <= length - span.offset;
}

// SPEC: ERASE-003, ERASE-016. Checking the projected bytes against the
// recognizer's own interval alone cannot catch a specifier widened over
// `static`, or a contract extended into a function body. Check boundaries
// against the lexer before permitting the projector to remove these tokens.
// Directives and trivia between tokens are checked by the byte walk below.
class Boundary {
  public:
    Boundary(const frontend::TokenStream& stream, std::size_t offset) {
        const auto& tokens = stream.tokens();
        const auto first = std::ranges::lower_bound(tokens, offset, {},
                                                    [](const frontend::Token& token) { return token.span.offset; });
        remaining_ = std::span(first, tokens.end());
    }

    bool at(std::size_t offset) const {
        return !remaining_.empty() && remaining_.front().span.offset == offset;
    }

    bool word(source::ByteSpan span, std::string_view spelling) {
        if (remaining_.empty() || remaining_.front().span != span || !remaining_.front().is_identifier(spelling))
            return false;
        remaining_ = remaining_.subspan(1);
        return true;
    }

    bool parenthesized(source::ByteSpan contents) {
        if (remaining_.empty() || !remaining_.front().is_punctuator("(") ||
            remaining_.front().span.end() != contents.offset)
            return false;
        std::size_t depth = 0;
        while (!remaining_.empty()) {
            const auto& token = remaining_.front();
            remaining_ = remaining_.subspan(1);
            if (token.is_punctuator("("))
                ++depth;
            else if (token.is_punctuator(")") && --depth == 0)
                return token.span.offset - contents.offset == contents.length;
        }
        return false;
    }

    bool clause(const frontend::Clause& clause) {
        return word(clause.keyword, frontend::describe(clause.kind)) && parenthesized(clause.expression);
    }

    // ERASE-012. The only replaceable tokens are validate, <, R and >.
    // Re-read the argument boundary independently of the recognizer.
    bool validation(const frontend::ValidationExpression& site, std::string_view name) {
        if (remaining_.size() < 6 || !at(site.callee.offset) || !remaining_[0].is_identifier("validate") ||
            !remaining_[1].is_punctuator("<") || !remaining_[2].is_identifier(name) ||
            !remaining_[3].is_punctuator(">") || remaining_[3].span.end() != site.callee.end() ||
            !remaining_[4].is_punctuator("("))
            return false;
        const auto start = remaining_[4].span.end();
        if (site.call_end <= start)
            return false;
        remaining_ = remaining_.subspan(4);
        return parenthesized({start, site.call_end - start - 1});
    }

    // TRUSTED-010. Check the balanced request and the evidence tokens
    // independently. An ordinary call with the same name must survive.
    bool memory_request(const frontend::MemoryRequest& use) {
        if (remaining_.size() < 9 || !at(use.erased.offset) ||
            (!word(use.access.keyword, "readable") && !word(use.access.keyword, "writable")))
            return false;
        const auto start = remaining_.front().span.end();
        const auto end = use.access.expression.end();
        if (end <= start || !parenthesized({start, end - start - 1}) || remaining_.size() < 6 ||
            !remaining_[0].is_identifier("by") || !remaining_[1].is_identifier(use.law) ||
            !remaining_[2].is_punctuator("(") || use.arguments.empty())
            return false;
        remaining_ = remaining_.subspan(3);
        bool first = true;
        for (const auto& name : use.arguments) {
            if (!first) {
                if (remaining_.empty() || !remaining_.front().is_punctuator(","))
                    return false;
                remaining_ = remaining_.subspan(1);
            }
            if (remaining_.empty() || !remaining_.front().is_identifier(name))
                return false;
            remaining_ = remaining_.subspan(1);
            first = false;
        }
        return remaining_.size() >= 2 && remaining_[0].is_punctuator(")") && remaining_[1].is_punctuator(";") &&
               remaining_[1].span.offset == use.erased.end();
    }

    bool ends_law(std::size_t end) const {
        if (remaining_.empty())
            return false;
        const auto& next = remaining_.front();
        return (next.is_punctuator(";") && next.span.end() == end) ||
               (next.is_punctuator("{") && next.span.offset == end);
    }

    // The first complete statement ends at the outer semicolon. Keep
    // that token for a path claim, remove it for a ghost declaration.
    bool ends_statement(std::size_t end, bool keep_semicolon) const {
        std::size_t depth = 0;
        for (const auto& token : remaining_) {
            if (token.is_punctuator("(") || token.is_punctuator("[") || token.is_punctuator("{"))
                ++depth;
            else if (token.is_punctuator(")") || token.is_punctuator("]") || token.is_punctuator("}")) {
                if (depth == 0)
                    return false;
                --depth;
            } else if (depth == 0 && token.is_punctuator(";"))
                return end == (keep_semicolon ? token.span.offset : token.span.end());
        }
        return false;
    }

    bool body(source::ByteSpan span) const {
        if (!at(span.offset) || !remaining_.front().is_punctuator("{"))
            return false;
        std::size_t depth = 0;
        for (const auto& token : remaining_) {
            if (token.is_punctuator("{"))
                ++depth;
            else if (token.is_punctuator("}") && --depth == 0)
                return token.span.end() - span.offset == span.length;
        }
        return false;
    }

  private:
    std::span<const frontend::Token> remaining_;
};

} // namespace

bool detail::checked_boundaries(const frontend::TokenStream& stream, const frontend::Syntax& syntax) {
    const auto modifier = [&](source::ByteSpan span, std::string_view spelling) {
        return Boundary(stream, span.offset).word(span, spelling);
    };
    for (const auto& marker : syntax.pure_markers)
        if (!modifier(marker.keyword, "pure"))
            return false;
    for (const auto& function : syntax.unsafe_functions)
        if (!modifier(function.keyword, "unsafe"))
            return false;
    for (const auto& block : syntax.unsafe_blocks)
        if (!modifier(block.keyword, "unsafe"))
            return false;
    for (const auto& function : syntax.verified_functions) {
        if (!modifier(function.keyword, "verified") || !within(function.parameters, stream.text().size()) ||
            !within(function.trailing_return, stream.text().size()))
            return false;
        Boundary cursor(stream, function.clause_region.offset);
        for (const auto& clause : function.clauses)
            if (!cursor.clause(clause))
                return false;
        for (const auto& use : function.memory_requests) {
            Boundary statement(stream, use.erased.offset);
            if (!within(use.erased, stream.text().size()) || use.erased.offset < function.body_open ||
                use.erased.end() >= function.body_end || !statement.memory_request(use))
                return false;
        }
        if (!cursor.at(function.clause_region.end()))
            return false;
    }
    std::vector<bool> used(syntax.refinement_types.size());
    for (const auto& site : syntax.validations) {
        if (site.function_index >= syntax.verified_functions.size() ||
            site.refinement_index >= syntax.refinement_types.size() || !within(site.callee, stream.text().size()))
            return false;
        const auto& owner = syntax.verified_functions[site.function_index];
        const auto& refinement = syntax.refinement_types[site.refinement_index];
        if (owner.body_open == 0 || site.callee.offset < owner.body_open || site.call_end > owner.body_end ||
            refinement.indexed || refinement.validator != "__cppl_v_" + refinement.name ||
            !modifier(refinement.name_span, refinement.name) ||
            !Boundary(stream, site.callee.offset).validation(site, refinement.name))
            return false;
        used[site.refinement_index] = true;
    }
    for (std::size_t i = 0; i < used.size(); ++i)
        if (used[i] != !syntax.refinement_types[i].validator.empty())
            return false;
    for (const auto& loop : syntax.loops) {
        Boundary cursor(stream, loop.clause_region.offset);
        for (const auto& invariant : loop.invariants)
            if (!cursor.clause(invariant))
                return false;
        if (const auto& measure = loop.decreases; measure.has_value() && !cursor.clause(*measure))
            return false;
        if (!cursor.at(loop.clause_region.end()))
            return false;
    }
    for (const auto& ghost : syntax.ghost_declarations) {
        Boundary cursor(stream, ghost.erased.offset);
        if (!cursor.word(ghost.keyword, "ghost") || !cursor.ends_statement(ghost.erased.end(), false))
            return false;
    }
    for (const auto& claim : syntax.path_contradictions) {
        if (claim.split)
            continue;
        Boundary cursor(stream, claim.erased.offset);
        if (!cursor.word(claim.statement.keyword, "contradiction") || !cursor.ends_statement(claim.erased.end(), true))
            return false;
    }
    for (const auto& law : syntax.laws) {
        Boundary cursor(stream, law.range.span.offset);
        if ((law.trusted && !cursor.word(law.trusted_keyword, "trusted")) || !cursor.word(law.keyword, "law") ||
            !cursor.word(law.name_span, law.name) || !cursor.parenthesized(law.parameters))
            return false;
        for (const auto& clause : law.clauses)
            if (!cursor.clause(clause))
                return false;
        if (!cursor.ends_law(law.range.span.end()))
            return false;
    }
    for (const auto& proof : syntax.proofs) {
        Boundary cursor(stream, proof.range.span.offset);
        // An inline proof starts at its opening brace. Its header belongs to the Law.
        if (proof.keyword.length &&
            (!cursor.word(proof.keyword, "proof") || !cursor.word(proof.name_span, proof.name) ||
             !cursor.parenthesized(proof.parameters) || !cursor.word(proof.proves_keyword, "proves") ||
             !cursor.parenthesized(proof.proposition)))
            return false;
        if (!cursor.body(proof.body) || proof.body.end() != proof.range.span.end())
            return false;
    }
    return true;
}

namespace {

// The proof-only spans as disjoint intervals in source order, so the walk below
// decides whether a byte was erased without searching every span for it.
// Every span has already passed `within` before this operation.
std::vector<source::ByteSpan> disjoint(std::vector<source::ByteSpan> spans) {
    std::ranges::sort(spans,
                      [](const source::ByteSpan& lhs, const source::ByteSpan& rhs) { return lhs.offset < rhs.offset; });
    std::vector<source::ByteSpan> merged;
    for (const source::ByteSpan& span : spans) {
        if (span.length == 0) {
            continue;
        }
        if (!merged.empty() && span.offset <= merged.back().end()) {
            merged.back().length = std::max(merged.back().end(), span.end()) - merged.back().offset;
            continue;
        }
        merged.push_back(span);
    }
    return merged;
}

// What an erased byte must read as in the runtime program: a space, except that
// a newline stays so no line below it moves.
char blanked(char original) {
    return original == '\n' ? '\n' : ' ';
}

// The column, from zero, of byte `offset` of `text`.
std::size_t column_of(std::string_view text, std::size_t offset) {
    const std::size_t newline = offset == 0 ? std::string_view::npos : text.rfind('\n', offset - 1);
    return newline == std::string_view::npos ? offset : offset - newline - 1;
}

// Whether nothing but spaces follows byte `offset` of `text` on its line, so
// that no column after it can be observed.
bool rest_of_line_blank(std::string_view text, std::size_t offset) {
    const std::size_t end = std::min(text.find('\n', offset), text.size());
    return text.substr(offset, end - offset).find_first_not_of(" \t\r") == std::string_view::npos;
}

// A runtime-bearing declaration and the canonical C++ it must have become.
struct Lowering {
    source::ByteSpan span;
    std::string expected;
    bool proof_split = false;
};

} // namespace

std::vector<source::ByteSpan> proof_only_spans(const frontend::Syntax& syntax) {
    std::vector<source::ByteSpan> spans;
    spans.reserve(syntax.laws.size() + syntax.proofs.size() + syntax.pure_markers.size());
    for (const frontend::LawDeclaration& law : syntax.laws) {
        spans.push_back(law.range.span);
    }
    for (const frontend::ProofDeclaration& proof : syntax.proofs) {
        spans.push_back(proof.range.span);
    }
    for (const frontend::PureMarker& marker : syntax.pure_markers) {
        spans.push_back(marker.keyword);
    }
    // `unsafe` marks a boundary and nothing else: the word goes, and the
    // declaration or the block's statements stay exactly as written (SPEC.md
    // ERASE-003, Annex M).
    for (const frontend::UnsafeFunction& function : syntax.unsafe_functions) {
        spans.push_back(function.keyword);
    }
    for (const frontend::UnsafeBlock& block : syntax.unsafe_blocks) {
        spans.push_back(block.keyword);
    }
    // Ghost state leaves whole, its initializer with it (SPEC.md GHOST-001,
    // ERASE-011, Annex M).
    for (const frontend::GhostDeclaration& ghost : syntax.ghost_declarations) {
        spans.push_back(ghost.erased);
    }
    // A verified function stays in the program; its specifier and its contract
    // do not.
    for (const frontend::VerifiedFunction& verified : syntax.verified_functions) {
        spans.push_back(verified.keyword);
        spans.push_back(verified.clause_region);
        for (const auto& use : verified.memory_requests)
            spans.push_back(use.erased);
    }
    // A loop stays in the program; its specification clauses do not.
    for (const frontend::LoopSpecification& loop : syntax.loops) {
        spans.push_back(loop.clause_region);
    }
    // A claim that a path cannot occur leaves its `;` behind as an empty
    // statement, so only the words before it are erased. A claim inside a
    // split's arm goes with that split.
    for (const frontend::PathContradiction& claim : syntax.path_contradictions) {
        if (!claim.split.has_value()) {
            spans.push_back(claim.erased);
        }
    }
    return spans;
}

Erased erase(const frontend::TokenStream& stream, const frontend::Syntax& syntax,
             const frontend::Projection& projection, diagnostics::Engine& engine) {
    const std::string_view original = stream.text();
    const std::string_view runtime = projection.runtime;

    const std::vector<source::ByteSpan> spans = proof_only_spans(syntax);
    // Validate all externally constructed intervals before asking a canonical
    // lowering helper to read a substring. Validate directive ordering before
    // the linear walk relies on it; a wrapped endpoint is never admissible.
    const auto invalid = [&](source::ByteSpan span) {
        return !within(span, original.size());
    };
    bool malformed = std::ranges::any_of(spans, invalid);
    std::size_t directive_end = 0;
    for (const auto& directive : stream.directives()) {
        if (invalid(directive.span) || directive.span.offset < directive_end) {
            malformed = true;
            break;
        }
        directive_end = directive.span.end();
    }
    const auto inside = [&](source::ByteSpan outer, source::ByteSpan inner) {
        return !invalid(outer) && !invalid(inner) && inner.offset >= outer.offset && inner.offset <= outer.end() &&
               inner.length <= outer.end() - inner.offset;
    };
    malformed =
        malformed ||
        std::ranges::any_of(syntax.refinement_types,
                            [&](const auto& item) {
                                const auto whole = item.range.span;
                                return invalid(whole) || whole.length == 0 || !inside(whole, item.name_span) ||
                                       !inside(whole, item.base) || item.base.length == 0 ||
                                       !inside(whole, item.predicate) || item.predicate.length == 0 ||
                                       (item.indexed && (!inside(whole, item.indices) || item.indices.length == 0));
                            }) ||
        std::ranges::any_of(syntax.validations,
                            [&](const auto& item) {
                                return invalid(item.callee) || item.callee.length == 0 ||
                                       item.call_end <= item.callee.end() || item.call_end > stream.text().size() ||
                                       stream.text()[item.call_end - 1] != ')' ||
                                       item.refinement_index >= syntax.refinement_types.size() ||
                                       syntax.refinement_types[item.refinement_index].validator.empty();
                            }) ||
        std::ranges::any_of(syntax.path_splits,
                            [&](const auto& item) { return invalid(item.span) || item.span.length == 0; });
    if (malformed || !detail::checked_boundaries(stream, syntax)) {
        diagnostics::Diagnostic diagnostic;
        diagnostic.severity = diagnostics::Severity::Error;
        diagnostic.category = diagnostics::Category::Internal;
        diagnostic.message = "erasure metadata has an invalid source interval or directive ordering";
        engine.report(std::move(diagnostic));
        return Erased{runtime, Report{}};
    }

    // A refinement type is runtime-bearing: what must stand in its place is the
    // alias it means, recomputed here from the declaration so that nothing the
    // projector produced is taken on trust (SPEC.md 17.8).
    std::vector<Lowering> lowerings;
    lowerings.reserve(syntax.refinement_types.size() + syntax.validations.size() + syntax.path_splits.size());
    for (const frontend::RefinementType& refinement : syntax.refinement_types) {
        lowerings.push_back(Lowering{refinement.range.span, frontend::canonical_lowering(stream, refinement)});
    }
    for (const auto& function : syntax.verified_functions) {
        const auto lowering = frontend::canonical_dependent_result(stream, syntax, function);
        if (lowering)
            lowerings.push_back(Lowering{lowering->span, lowering->text});
        for (const auto& parameter : frontend::canonical_dependent_parameters(stream, syntax, function))
            lowerings.push_back(Lowering{parameter.span, parameter.text});
    }
    // A validation expression stays runtime code; only `validate<R>` becomes the
    // name of the validator its refinement lowers to (SPEC.md RUNTIMECHECK-021,
    // ERASE-012).
    for (const frontend::ValidationExpression& validation : syntax.validations) {
        lowerings.push_back(Lowering{validation.callee, frontend::lowered_validation(stream, syntax, validation)});
    }
    // A case split on a runtime path becomes an empty statement, so whatever
    // statement it was the body of still has one (SPEC.md CASE-017, ERASE-016).
    for (const frontend::PathCaseSplit& split : syntax.path_splits) {
        lowerings.push_back(Lowering{split.span, frontend::erased_split(stream, split), true});
    }
    std::ranges::sort(lowerings,
                      [](const Lowering& lhs, const Lowering& rhs) { return lhs.span.offset < rhs.span.offset; });

    Report report;
    report.erased_spans = spans.size();
    report.lowered_spans = lowerings.size();

    // Walks both texts together. Outside a lowering the two must agree byte for
    // byte, except inside a proof-only span, where every byte must be blank and
    // only its newlines may remain; a lowering must be exactly the canonical C++
    // its declaration means. Checking that a span is blank, and not merely that
    // what changed lies inside one, is what stops proof syntax the projector
    // failed to remove from reaching Clang as runtime code (SPEC.md ERASE-005,
    // ERASE-007, ERASE-016; TRUST.md TCB-ERASE-006).
    // Validate the original intervals before sorting/merging them. The old
    // `span.end() <= original.size()` test could accept an overflowed end,
    // and `disjoint()` would then use the corrupted end during its merge.
    bool spans_erased =
        std::ranges::all_of(spans, [&original](const source::ByteSpan& span) { return within(span, original.size()); });
    const std::vector<source::ByteSpan> erased = spans_erased ? disjoint(spans) : std::vector<source::ByteSpan>{};
    bool only_deletions = true;
    bool directives_kept = true;
    bool columns_preserved = true;
    bool lowerings_canonical = true;
    // A preprocessor directive line is never C++L, so one inside a proof-only
    // span stays in the program exactly as written: a `#pragma` erased with the
    // span would change what follows it, and a line marker erased would move
    // every line below it (SPEC.md ERASE-005, TRUST.md TCB-ERASE-011).
    const std::vector<frontend::Directive>& directives = stream.directives();
    std::size_t next_directive = 0; // the first directive not wholly before the walk
    const auto directive_at = [&directives, &next_directive](std::size_t offset) {
        while (next_directive < directives.size() && directives[next_directive].span.end() <= offset) {
            ++next_directive;
        }
        return next_directive < directives.size() && directives[next_directive].span.offset <= offset;
    };
    std::size_t next_erased = 0; // the first erased span not wholly before the walk
    const auto erased_at = [&erased, &next_erased](std::size_t offset) {
        while (next_erased < erased.size() && erased[next_erased].end() <= offset) {
            ++next_erased;
        }
        return next_erased < erased.size() && erased[next_erased].offset <= offset;
    };
    std::size_t source_offset = 0;
    std::size_t runtime_offset = 0;
    const auto compare_until = [&](std::size_t source_end) {
        while (source_offset < source_end) {
            if (runtime_offset >= runtime.size()) {
                only_deletions = false;
                return;
            }
            const char kept = runtime[runtime_offset];
            const char written = original[source_offset];
            if (erased_at(source_offset) && directive_at(source_offset)) {
                if (kept != written) {
                    directives_kept = false; // a directive erased with the C++L around it
                    return;
                }
            } else if (erased_at(source_offset)) {
                if (kept == blanked(written)) {
                    if (kept != written) {
                        ++report.erased_bytes;
                    }
                } else if (kept == written) {
                    spans_erased = false; // proof-only text left in the program
                } else {
                    only_deletions = false;
                    return;
                }
            } else if (kept != written) {
                only_deletions = false;
                return;
            }
            ++source_offset;
            ++runtime_offset;
        }
    };

    for (const Lowering& lowering : lowerings) {
        if (!within(lowering.span, original.size()) || lowering.span.offset < source_offset) {
            lowerings_canonical = false; // overlapping, overflowed or out of range
            break;
        }
        compare_until(lowering.span.offset);
        if (!only_deletions || !directives_kept) {
            break;
        }
        // Independently check the complete byte relation for a proof-only
        // split: blanks, original newlines/directives, and the one empty
        // statement. Comparing with the projector's canonical string alone
        // would not detect a shared bug in that string's construction.
        const bool at_directive = directive_at(lowering.span.offset);
        const bool intersects_directive =
            at_directive ||
            (next_directive < directives.size() && directives[next_directive].span.offset < lowering.span.end());
        if (lowering.proof_split) {
            if (lowering.span.length == 0 || lowering.expected.size() != lowering.span.length ||
                lowering.expected.size() > runtime.size() - runtime_offset) {
                lowerings_canonical = false;
                break;
            }
            for (std::size_t i = next_directive;
                 i < directives.size() && directives[i].span.offset < lowering.span.end(); ++i) {
                const auto directive = directives[i].span;
                if (directive.offset < lowering.span.offset || directive.end() > lowering.span.end()) {
                    directives_kept = false;
                    break;
                }
            }
            if (!directives_kept)
                break;
            for (std::size_t i = 0; i < lowering.span.length; ++i) {
                const auto offset = lowering.span.offset + i;
                const bool directive = directive_at(offset);
                const bool last = i + 1 == lowering.span.length;
                const auto written = original[offset];
                const auto actual = runtime[runtime_offset + i];
                if (last && (directive || written == '\n' || written == '\r')) {
                    lowerings_canonical = false;
                    break;
                }
                const char required = directive ? written : last ? ';' : blanked(written);
                if (actual != required) {
                    if (directive)
                        directives_kept = false;
                    else
                        lowerings_canonical = false;
                    break;
                }
            }
            if (!directives_kept || !lowerings_canonical)
                break;
        } else if (intersects_directive) {
            // A directive inside a runtime-bearing lowering keeps its exact
            // bytes on its exact relative line (SPEC.md ERASE-017).
            const auto original_part = original.substr(lowering.span.offset, lowering.span.length);
            if (at_directive || lowering.expected.size() > runtime.size() - runtime_offset) {
                lowerings_canonical = false;
                break;
            }
            const auto actual_part = runtime.substr(runtime_offset, lowering.expected.size());
            std::size_t original_line = 0, actual_line = 0, directive_line = 0;
            for (std::size_t i = next_directive;
                 i < directives.size() && directives[i].span.offset < lowering.span.end(); ++i) {
                const auto& directive = directives[i];
                if (directive.span.offset < lowering.span.offset || directive.span.end() > lowering.span.end()) {
                    lowerings_canonical = false;
                    break;
                }
                const auto relative = directive.span.offset - lowering.span.offset;
                while (original_line < relative) {
                    const auto next = original_part.find('\n', original_line);
                    const auto actual_next = actual_part.find('\n', actual_line);
                    if (next == std::string_view::npos || actual_next == std::string_view::npos) {
                        lowerings_canonical = false;
                        break;
                    }
                    original_line = next + 1;
                    actual_line = actual_next + 1;
                    ++directive_line;
                }
                if (!lowerings_canonical || directive_line == 0 || original_line != relative ||
                    actual_part.substr(actual_line, directive.span.length) !=
                        original_part.substr(relative, directive.span.length) ||
                    actual_line + directive.span.length >= actual_part.size() ||
                    actual_part[actual_line + directive.span.length] != '\n') {
                    lowerings_canonical = false;
                    break;
                }
            }
            if (!lowerings_canonical)
                break;
        }
        // A runtime-bearing declaration is never also proof-only: its bytes are
        // replaced, not blanked, so a span reaching into it cannot be checked.
        if (erased_at(lowering.span.offset) ||
            (next_erased < erased.size() && erased[next_erased].offset < lowering.span.end())) {
            lowerings_canonical = false;
            break;
        }
        // Checking only the file's total newlines permits one lowering to
        // steal a line and another to restore it. Runtime source locations in
        // the interval between them would then change unnoticed.
        const auto written = original.substr(lowering.span.offset, lowering.span.length);
        if (std::ranges::count(written, '\n') != std::ranges::count(lowering.expected, '\n') ||
            lowering.expected.size() > runtime.size() - runtime_offset ||
            runtime.substr(runtime_offset, lowering.expected.size()) != lowering.expected) {
            lowerings_canonical = false;
            break;
        }
        report.lowered_bytes += lowering.expected.size();
        runtime_offset += lowering.expected.size();
        source_offset = lowering.span.end();
        // What follows a lowering on its line keeps its column, which C++
        // observes through `__builtin_COLUMN()` and `std::source_location`,
        // unless nothing follows it there (SPEC.md ERASE-018).
        if (column_of(runtime, runtime_offset) != column_of(original, source_offset) &&
            !rest_of_line_blank(original, source_offset)) {
            columns_preserved = false;
        }
    }
    if (only_deletions && directives_kept && lowerings_canonical) {
        compare_until(original.size());
        if (runtime_offset != runtime.size()) {
            only_deletions = false;
        }
    }

    const auto count_lines = [](std::string_view text) {
        return std::ranges::count(text, '\n');
    };
    report.lines_preserved = count_lines(original) == count_lines(runtime);
    report.only_deletions = only_deletions;
    report.spans_erased = spans_erased;
    report.lowerings_canonical = lowerings_canonical;
    report.directives_kept = directives_kept;
    report.columns_preserved = columns_preserved;

    if (!report.preserved()) {
        diagnostics::Diagnostic diagnostic;
        diagnostic.severity = diagnostics::Severity::Error;
        diagnostic.category = diagnostics::Category::Internal;
        diagnostic.message = "erasure did not preserve the runtime program";
        diagnostic.notes.push_back(diagnostics::Note{
            "the runtime program must be the analysed program with proof-only spans removed, each "
            "runtime-bearing declaration replaced by the canonical C++ it means, and nothing else changed",
            source::SourceLocation{}});
        engine.report(std::move(diagnostic));
    }

    return Erased{runtime, report};
}

} // namespace cppl::erasure

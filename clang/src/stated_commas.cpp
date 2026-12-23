#include "stated_commas.hpp"

#include "collect.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/projection.hpp"
#include "nested_effects.hpp"
#include "places.hpp"
#include "refinements.hpp"

#include <algorithm>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <optional>
#include <string>
#include <utility>
#include <vector>

// A proposition written as a comma expression (SPEC.md SPECEXPR-009). `P, Q`
// shows two, and its value is that of `Q` alone (EXPR-020), so what a clause or
// a proof statement stated would not be what its text shows. Clang decides which
// comma is the operator: an overloaded one is a call, and one that separates
// arguments, binders or the elements of a braced list is no expression's.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::strip_parens;
using bridge::take;

namespace {

// The expression `cursor` is written as: without its parentheses, and without
// the conversions C++ adds around it, a call of a conversion function included,
// each of which stands where its one operand does.
CXCursor as_written(CXCursor cursor) {
    while (true) {
        const std::vector<CXCursor> parts = children_of(cursor);
        if (parts.size() != 1 ||
            (clang_getCursorKind(cursor) != CXCursor_ParenExpr &&
             clang_equalRanges(clang_getCursorExtent(cursor), clang_getCursorExtent(parts.front())) == 0)) {
            return cursor;
        }
        cursor = parts.front();
    }
}

// Where the operator of the comma expression `comma` stands: between its
// operands, with nothing else but comments there.
source::SourceLocation comma_location(CXCursor comma) {
    const std::vector<CXCursor> operands = children_of(comma);
    CXSourceLocation at = clang_getCursorLocation(comma);
    if (operands.size() == 2) {
        CXTranslationUnit unit = clang_Cursor_getTranslationUnit(comma);
        CXToken* tokens = nullptr;
        unsigned count = 0;
        clang_tokenize(unit,
                       clang_getRange(clang_getRangeEnd(clang_getCursorExtent(operands.front())),
                                      clang_getRangeStart(clang_getCursorExtent(operands.back()))),
                       &tokens, &count);
        for (unsigned index = 0; index < count; ++index) {
            if (clang_getTokenKind(tokens[index]) == CXToken_Punctuation &&
                take(clang_getTokenSpelling(unit, tokens[index])) == ",") {
                at = clang_getTokenLocation(unit, tokens[index]);
                break;
            }
        }
        clang_disposeTokens(unit, tokens, count);
    }
    return presumed_location(at);
}

// The block a function or a lambda expression runs.
std::optional<CXCursor> block_of(CXCursor cursor) {
    const std::vector<CXCursor> parts = children_of(cursor);
    const auto block = std::ranges::find(parts, CXCursor_CompoundStmt, clang_getCursorKind);
    return block == parts.end() ? std::nullopt : std::optional{*block};
}

// What the `return` that ends the block of `cursor` returns.
std::optional<CXCursor> returned_by(CXCursor cursor) {
    const std::optional<CXCursor> block = block_of(cursor);
    const std::vector<CXCursor> statements = block ? children_of(*block) : std::vector<CXCursor>{};
    if (statements.empty() || clang_getCursorKind(statements.back()) != CXCursor_ReturnStmt) {
        return std::nullopt;
    }
    const std::vector<CXCursor> value = children_of(statements.back());
    return value.size() == 1 ? std::optional{value.front()} : std::nullopt;
}

// Reads the propositions of clauses and proof statements as the projector
// wrote them (projection.cpp, formal_projection.cpp).
class Reading {
  public:
    // `stated` is a whole proposition, or an operand of one, in the form
    // `shape`. The body of a quantifier is a whole one; an operand of a
    // connective is a part of a larger one, whose comma is an operand's.
    void read(CXCursor stated, const source::ProjectionShape& shape, bool whole) {
        if (shape.kind == source::ProjectionKind::Expression) {
            if (whole) {
                refuse_comma(stated, shape.negated);
            }
            return;
        }
        const CXCursor scope = strip_parens(stated);
        if (shape.kind == source::ProjectionKind::Universal || shape.kind == source::ProjectionKind::Existential) {
            std::optional<CXCursor> body = returned_by(scope);
            // A binder of an indexed refinement is declared in a scope inside
            // the one its index is resolved in.
            if (body && !shape.dependent_refinement.empty()) {
                body = returned_by(strip_parens(*body));
            }
            if (body && shape.children.size() == 1) {
                read(*body, shape.children.front(), true);
            }
            return;
        }
        const std::optional<CXCursor> block = block_of(scope);
        const std::vector<CXCursor> operands = block ? children_of(*block) : std::vector<CXCursor>{};
        for (std::size_t index = 0; index < std::min(operands.size(), shape.children.size()); ++index) {
            read(operands[index], shape.children[index], false);
        }
    }

    std::vector<Diagnostic> refusals;

  private:
    // `negated` says the projector wrote the `!` around the proposition, whose
    // operand is then what the text shows.
    void refuse_comma(CXCursor stated, bool negated) {
        const CXCursor written = as_written(stated);
        for (const CXCursor part : negated ? children_of(written) : std::vector<CXCursor>{written}) {
            const CXCursor proposition = as_written(part);
            if (!is_comma(proposition)) {
                continue;
            }
            Diagnostic refusal{Severity::Error, Category::UnsupportedSemantics,
                               "this proposition is a comma expression, which states its right operand alone; write "
                               "'P && Q', or a clause for each where the clause may be repeated (SPEC.md SPECEXPR-009)",
                               comma_location(proposition)};
            // A template's proposition is read once for each specialization,
            // and that of a function's `invariant` before and after its body.
            if (!std::ranges::contains(refusals, refusal.location, &Diagnostic::location)) {
                refusals.push_back(std::move(refusal));
            }
        }
    }
};

// Whether `function`, which is no verified one, was written by the projector to
// return the proposition of a Law, a clause, a refinement or a proof statement:
// each is declared `bool`, but for one a proof assumes or binds, whose type is
// the expression's own. What else the projector writes returns a value.
bool states_proposition(CXCursor function, const std::string& name, const Selection& selection) {
    if (std::ranges::contains(selection.law_offsets, physical_offset(function))) {
        return true;
    }
    return !selection.specification_prefix.empty() && name.starts_with(selection.specification_prefix) &&
           (clang_getCursorResultType(function).kind == CXType_Bool ||
            name.starts_with(selection.specification_prefix + "assumption_"));
}

struct LoopInvariants {
    const Selection* selection = nullptr;
    Reading* reading = nullptr;
};

// The invariants of the loops of a body, each the initializer of a local the
// projector declared at the loop's head.
CXChildVisitResult visit_invariants(CXCursor cursor, CXCursor /*parent*/, CXClientData data) {
    const auto& found = *static_cast<LoopInvariants*>(data);
    const std::string name =
        clang_getCursorKind(cursor) == CXCursor_VarDecl ? take(clang_getCursorSpelling(cursor)) : std::string{};
    if (name.empty() || !name.starts_with(found.selection->specification_prefix + "invariant_")) {
        return CXChildVisit_Recurse;
    }
    const std::vector<Selection::InvariantForm>& forms = found.selection->invariant_forms;
    const auto form = std::ranges::find(forms, name, &Selection::InvariantForm::name);
    found.reading->read(clang_Cursor_getVarDeclInitializer(cursor),
                        form == forms.end() ? source::ProjectionShape{} : form->shape, true);
    return CXChildVisit_Continue;
}

} // namespace

std::vector<Diagnostic> stated_comma_refusals(const Collector& collector) {
    const Selection& selection = *collector.selection;
    Reading reading;
    // What the projector writes is defined where it is declared, and a loop
    // with an invariant stands in a definition that is itself `verified`.
    for (const CXCursor function : collector.selected) {
        const std::string name = take(clang_getCursorSpelling(function));
        const auto probe = std::ranges::find(selection.proposition_probes, name, &Selection::PropositionProbe::name);
        if (probe != selection.proposition_probes.end() || states_proposition(function, name, selection)) {
            if (const std::optional<CXCursor> stated = returned_by(function)) {
                reading.read(*stated,
                             probe == selection.proposition_probes.end() ? source::ProjectionShape{} : probe->shape,
                             true);
            }
            continue;
        }
        if (!selection.specification_prefix.empty()) {
            LoopInvariants invariants{.selection = &selection, .reading = &reading};
            clang_visitChildren(function, visit_invariants, &invariants);
        }
    }
    return std::move(reading.refusals);
}

} // namespace cppl::clangbridge::detail

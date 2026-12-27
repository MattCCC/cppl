#pragma once

#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "refinement_scope.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <expected>
#include <optional>
#include <span>
#include <string>
#include <vector>

// The refinements a written type names (refinements.cpp, where each is
// documented).
namespace cppl::clangbridge::detail {

// ERASE-019. Only a resolved family whose defaults require no instantiation
// or lookup at the use can supply omitted indices in proof-only text.
bool neutral_refinement_alias(CXCursor declaration, std::span<const Selection::Refinement> families);

// Why the refinements a written type names could not be read, and what kind of
// failure that is. Where the failure is reported as a diagnostic of its own,
// its category says which; elsewhere the message is a reason a construct is
// not modeled.
struct RefinementFailure {
    Category category = Category::Internal;
    std::string message;
};

// For a nested collection the declaration owns several separate alias
// applications. Consume only the reference for this written argument.
std::expected<std::vector<Refinement>, RefinementFailure> refinements_of(
    CXCursor declared, CXType written, const RefinementScope& known, std::span<const CXCursor>* applications = nullptr);
std::expected<std::vector<Refinement>, RefinementFailure> value_refinements(CXCursor declaration,
                                                                            const RefinementScope& known);
std::expected<std::vector<Refinement>, RefinementFailure> object_refinements(CXCursor declaration,
                                                                             const RefinementScope& known);

std::vector<Diagnostic> hidden_refinement_refusals(CXTranslationUnit unit, const ParseRequest& request);

std::string unfollowed_spelling(CXType written);

std::expected<Type, std::string> sequence_element(CXCursor declared, CXType written, const RefinementScope* known);
std::expected<std::vector<Refinement>, RefinementFailure> array_element_refinements(CXType written,
                                                                                    const RefinementScope& known);

std::size_t physical_offset(CXCursor cursor);

std::optional<std::string> validation_refusal(CXCursor call, CXCursor predicate, const RefinementScope& known);

} // namespace cppl::clangbridge::detail

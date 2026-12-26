#pragma once

#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <map>
#include <optional>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

// Which declarations of a unit are verified (collect.cpp, where each is
// documented).
namespace cppl::clangbridge::detail {

void check_validation_lookups(CXTranslationUnit unit, const ParseRequest& request, TranslationUnit& result);
void check_validation_positions(CXTranslationUnit unit, const ParseRequest& request, TranslationUnit& result);

struct RefinedTemplateArgument {
    std::string refinement;
    std::string template_name;
};

struct Collector {
    const Selection* selection = nullptr;
    std::vector<CXCursor> selected;
    // Uses of a verified template's specialization at a refined argument.
    std::vector<std::pair<std::string, CXCursor>> refused_arguments;
    // Specializations of verified function templates, and instantiated members
    // of verified class templates, with the probes of their contracts,
    // deduplicated by USR.
    std::vector<CXCursor> specializations;
    // The function whose body names each probe instantiated with it, both by
    // USR, or nothing where two do.
    std::map<std::string, std::string> probe_owners;
    std::vector<CXCursor> functions;
    std::vector<CXCursor> unverified_storage;
};

bool generated_name(CXCursor declaration, const Selection& selection);

// Includes local exports through the indexer. A caller without the parse's
// index can pass nullptr. Failure to enumerate is never an empty result.
[[nodiscard]] bool visit_declarations(CXIndex index, CXTranslationUnit unit, CXCursorVisitor visit,
                                      CXClientData context, bool* imports = nullptr);

// For queries that must rule out a competing declaration. Imported module
// exports are opaque to the indexer and cannot establish absence.
[[nodiscard]] bool visit_visible_declarations(CXTranslationUnit unit, CXCursorVisitor visit, CXClientData context);

std::vector<TemplateArgument> template_arguments_of(CXCursor cursor, const Collector& collector);

std::optional<CXCursor> specialized_template(CXCursor cursor);

CXCursor stated_declaration(CXCursor primary, const Selection& selection);

std::size_t stated_offset(CXCursor primary, const Selection& selection);

bool explicit_specialization(CXCursor specialization, CXCursor primary, const Collector& collector);

bool in_class_template(CXCursor function);

bool marked_verified(CXCursor function, const Selection& selection);

std::vector<CXCursor> verified_declarations(const Collector& collector);

std::string refined_template_argument_refusal(const RefinedTemplateArgument& refined);

CXChildVisitResult collect(CXCursor cursor, CXCursor, CXClientData data);

CXChildVisitResult collect_specializations(CXCursor cursor, CXCursor, CXClientData data);

std::optional<std::string> refinement_use(CXCursor declaration, const Selection& selection, unsigned depth = 0,
                                          std::unordered_set<std::size_t>* visited = nullptr);

std::optional<RefinedTemplateArgument> refined_template_argument(CXCursor cursor, const Selection& selection,
                                                                 unsigned depth = 0);

} // namespace cppl::clangbridge::detail

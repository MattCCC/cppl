#include "instantiations.hpp"

#include "collect.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "places.hpp"
#include "refinements.hpp"
#include "symbols.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <optional>
#include <set>
#include <string>
#include <utility>
#include <vector>

// The instantiations of a unit's verified templates (SPEC.md 42, TEMPLATE-001).
//
// A specialization is verified only if it is found, so one Clang instantiated
// and this did not find would be used unverified. Each body Clang instantiates
// names the probes of its own contract, and Clang's indexer reports every
// reference every instantiated body makes, whatever made C++ instantiate it: a
// call, a virtual function table, a constructor, a destructor or an explicit
// instantiation. So every instantiated body is reached from its contract.
namespace cppl::clangbridge::detail {

using bridge::presumed_location;
using bridge::take;

namespace {

bool generated_name(const std::string& name, const Selection& selection) {
    return !selection.specification_prefix.empty() && name.starts_with(selection.specification_prefix);
}

// Whether `cursor` is a specialization whose contract is stated on a selected
// declaration.
bool stated_specialization(CXCursor cursor, const Selection& selection) {
    const std::optional<CXCursor> primary = specialized_template(cursor);
    return primary.has_value() && std::ranges::contains(selection.offsets, stated_offset(*primary, selection));
}

// Every specialization of a verified template, or of a probe of one, that the
// unit references, by name with one cursor for it, as Clang's indexer reports
// references from every body it instantiated, implicit instantiations included,
// and every function whose instantiated body references such a probe. The cursor
// search in `collect_specializations` sees only what an expression of the
// written program names, and no instantiated body. Nothing when the indexer
// fails, which the caller refuses.
std::optional<std::vector<std::pair<std::string, CXCursor>>> indexed_specializations(CXIndex index,
                                                                                     CXTranslationUnit unit,
                                                                                     const Selection& selection) {
    struct Found {
        const Selection* selection = nullptr;
        std::vector<std::pair<std::string, CXCursor>> specializations;
        std::set<std::string> known;

        void add(CXCursor specialization) {
            std::string symbol = symbol_of(specialization);
            if (known.insert(symbol).second) {
                specializations.emplace_back(std::move(symbol), specialization);
            }
        }
    } found{&selection, {}, {}};
    IndexerCallbacks callbacks{};
    callbacks.indexEntityReference = [](CXClientData data, const CXIdxEntityRefInfo* reference) {
        if (reference == nullptr || reference->referencedEntity == nullptr) {
            return;
        }
        auto& into = *static_cast<Found*>(data);
        // The indexer names a specialization by its template; the reference
        // itself, in the instantiated body, resolves to the specialization.
        const CXCursor referenced = clang_getCursorReferenced(reference->cursor);
        if (clang_Cursor_isNull(referenced) != 0 || !specialized_template(referenced).has_value()) {
            return;
        }
        const bool generated = generated_name(take(clang_getCursorSpelling(referenced)), *into.selection);
        if (!generated && !stated_specialization(referenced, *into.selection)) {
            return;
        }
        into.add(referenced);
        // The body referring to a probe is the instantiation the probe states
        // the contract of.
        if (generated && reference->container != nullptr &&
            stated_specialization(reference->container->cursor, *into.selection)) {
            into.add(reference->container->cursor);
        }
    };
    CXIndexAction action = clang_IndexAction_create(index);
    if (action == nullptr) {
        return std::nullopt;
    }
    const int status = clang_indexTranslationUnit(action, &found, &callbacks, sizeof(callbacks),
                                                  CXIndexOpt_IndexImplicitTemplateInstantiations, unit);
    clang_IndexAction_dispose(action);
    if (status != 0) {
        return std::nullopt;
    }
    return std::move(found.specializations);
}

// The name of each probe the body of `function` names in the declarations the
// projector wrote there, `force_...`, which no ordinary declaration is named.
std::vector<std::string> named_probes(CXCursor function, const Selection& selection) {
    struct Walk {
        std::string prefix;
        std::vector<std::string> probes;
    } walk{selection.specification_prefix + "force_", {}};
    clang_visitChildren(
        function,
        [](CXCursor cursor, CXCursor, CXClientData data) {
            auto& state = *static_cast<Walk*>(data);
            switch (clang_getCursorKind(cursor)) {
                case CXCursor_CompoundStmt:
                case CXCursor_CXXTryStmt:
                case CXCursor_DeclStmt:
                    return CXChildVisit_Recurse;
                case CXCursor_VarDecl:
                    if (!take(clang_getCursorSpelling(cursor)).starts_with(state.prefix)) {
                        return CXChildVisit_Continue;
                    }
                    clang_visitChildren(
                        cursor,
                        [](CXCursor part, CXCursor, CXClientData into) {
                            if (clang_getCursorKind(part) == CXCursor_DeclRefExpr) {
                                static_cast<std::vector<std::string>*>(into)->push_back(
                                    symbol_of(clang_getCursorReferenced(part)));
                            }
                            return CXChildVisit_Recurse;
                        },
                        &state.probes);
                    return CXChildVisit_Continue;
                default:
                    return CXChildVisit_Continue;
            }
        },
        &walk);
    return std::move(walk.probes);
}

} // namespace

std::vector<Diagnostic> collect_instantiations(CXIndex index, CXTranslationUnit unit, Collector& collector) {
    const Selection& selection = *collector.selection;
    const CXCursor root = clang_getTranslationUnitCursor(unit);
    // Template specializations are reached from their uses rather than from the
    // declaration list (SPEC.md 42).
    clang_visitChildren(root, collect_specializations, &collector);
    const bool verified_templates = std::ranges::any_of(collector.functions, [&](CXCursor function) {
        return (clang_getCursorKind(function) == CXCursor_FunctionTemplate || in_class_template(function)) &&
               std::ranges::contains(selection.offsets, physical_offset(function));
    });
    if (!verified_templates) {
        return {};
    }
    const auto refused = [&](CXCursor at, std::string message, Category category) {
        return std::vector<Diagnostic>{
            {Severity::Error, category, std::move(message), presumed_location(clang_getCursorLocation(at))}};
    };
    const auto indexed = indexed_specializations(index, unit, selection);
    if (!indexed.has_value()) {
        // libclang's indexer failed on a unit Clang accepted: the bridge could
        // not run, which says nothing about the program.
        return refused(root,
                       "the instantiations of this unit's verified templates could not be enumerated, so which of "
                       "them are verified cannot be shown (SPEC.md TEMPLATE-001)",
                       Category::Internal);
    }
    // A specialization the cursor search did not reach, such as one a class
    // template's destructor uses, is verified as every other is, with whatever
    // its own body instantiates.
    for (const auto& [symbol, specialization] : *indexed) {
        if (std::ranges::any_of(collector.specializations,
                                [&](CXCursor known) { return symbol_of(known) == symbol; })) {
            continue;
        }
        // One the program writes, which only an instantiated body names, is
        // no instantiation of the template.
        const std::optional<CXCursor> primary = specialized_template(specialization);
        if (primary.has_value() && explicit_specialization(specialization, *primary, collector)) {
            continue;
        }
        collector.specializations.push_back(specialization);
        clang_visitChildren(specialization, collect_specializations, &collector);
    }
    // Which body names each probe. One a member template's body names is that
    // specialization's and no other's: two bodies naming one probe own it
    // neither (`template_arguments_of`).
    std::set<std::string> named;
    for (const CXCursor specialization : collector.specializations) {
        if (generated_name(take(clang_getCursorSpelling(specialization)), selection)) {
            continue;
        }
        const std::string owner = symbol_of(specialization);
        for (const std::string& probe : named_probes(specialization, selection)) {
            named.insert(probe);
            const auto [known, added] = collector.probe_owners.try_emplace(probe, owner);
            if (!added && known->second != owner) {
                known->second.clear();
            }
        }
    }
    // A contract instantiated by no body found belongs to one that was not.
    const std::string postcondition = selection.specification_prefix + "ensures_";
    for (const CXCursor specialization : collector.specializations) {
        if (take(clang_getCursorSpelling(specialization)).starts_with(postcondition) &&
            !named.contains(symbol_of(specialization))) {
            return refused(specialization,
                           "the function whose contract was instantiated here could not be found, so it cannot be "
                           "shown to be verified (SPEC.md TEMPLATE-001)",
                           Category::UnsupportedSemantics);
        }
    }
    return {};
}

} // namespace cppl::clangbridge::detail

#include "collect.hpp"

#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "domains.hpp"
#include "places.hpp"
#include "refinements.hpp"
#include "statements.hpp"
#include "symbols.hpp"
#include "types.hpp"

#include <algorithm>
#include <cctype>
#include <clang-c/CXFile.h>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/CXString.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <limits>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <unordered_set>
#include <utility>
#include <vector>

// Which declarations of a unit are verified (SPEC.md 42, TEMPLATE-001,
// TEMPLATE-002): the functions the projector selected, the specializations of
// verified function templates the unit instantiates, and every place a
// refinement is written as a template argument or used at an unverified
// boundary (SPEC.md 17.6, STDMODEL-020).
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::take;

// Whether the projector wrote the name of `declaration`. The driver refuses a
// unit in which a name of the program begins with that prefix.
bool generated_name(CXCursor declaration, const Selection& selection) {
    return !selection.specification_prefix.empty() &&
           take(clang_getCursorSpelling(declaration)).starts_with(selection.specification_prefix);
}

namespace {

bool is_selected(CXCursor cursor, const Selection& selection) {
    if (generated_name(cursor, selection)) {
        return true;
    }

    const auto offset = physical_offset(cursor);
    return std::ranges::find(selection.offsets, offset) != selection.offsets.end();
}

bool in_namespace_std(CXCursor cursor) {
    for (CXCursor scope = clang_getCursorSemanticParent(cursor);
         clang_Cursor_isNull(scope) == 0 && clang_getCursorKind(scope) != CXCursor_TranslationUnit;
         scope = clang_getCursorSemanticParent(scope)) {
        if (clang_getCursorKind(scope) == CXCursor_Namespace && take(clang_getCursorSpelling(scope)) == "std") {
            return true;
        }
    }
    return false;
}

// The template argument list Clang prints for the specialization `cursor`,
// split into its arguments: from `unsigned int f<<int, int>, 3>(int, int)` this
// yields `<int, int>` and `3`. The list is the one following the function's
// own name and followed by its parameters, so a name or a `<` in the return
// type is not taken for it. Nothing where no such list is found.
std::optional<std::vector<std::string>> printed_template_arguments(CXCursor cursor) {
    CXPrintingPolicy policy = clang_getCursorPrintingPolicy(cursor);
    clang_PrintingPolicy_setProperty(policy, CXPrintingPolicy_TerseOutput, 1);
    clang_PrintingPolicy_setProperty(policy, CXPrintingPolicy_FullyQualifiedName, 1);
    const std::string printed = take(clang_getCursorPrettyPrinted(cursor, policy));
    clang_PrintingPolicy_dispose(policy);
    const std::string name = take(clang_getCursorSpelling(cursor)) + "<";
    const auto identifier = [](char character) {
        return (std::isalnum(static_cast<unsigned char>(character)) != 0) || character == '_';
    };
    for (std::size_t at = printed.find(name); at != std::string::npos; at = printed.find(name, at + 1)) {
        if (at != 0 && identifier(printed[at - 1])) {
            continue;
        }
        const std::size_t open = at + name.size() - 1;
        std::vector<std::string> arguments;
        std::string current;
        int depth = 0;
        std::size_t index = open;
        for (; index < printed.size(); ++index) {
            const char character = printed[index];
            if (character == '<' || character == '(' || character == '{' || character == '[') {
                if (depth++ == 0) {
                    continue;
                }
            } else if (character == '>' || character == ')' || character == '}' || character == ']') {
                if (--depth == 0) {
                    break;
                }
            } else if (character == ',' && depth == 1) {
                arguments.push_back(std::move(current));
                current.clear();
                continue;
            }
            if (!current.empty() || character != ' ') {
                current += character;
            }
        }
        if (index + 1 >= printed.size() || printed[index + 1] != '(') {
            continue;
        }
        if (!current.empty() || !arguments.empty()) {
            arguments.push_back(std::move(current));
        }
        return arguments;
    }
    return std::nullopt;
}

bool is_member_function(CXCursorKind kind) {
    return kind == CXCursor_CXXMethod || kind == CXCursor_ConversionFunction || kind == CXCursor_Constructor ||
           kind == CXCursor_Destructor;
}

// What tells an instantiated member or a specialization apart, as a contract
// is paired with it (`template_arguments_of`).
TemplateArgument enclosing(std::string symbol) {
    TemplateArgument argument;
    argument.kind = TemplateArgument::Kind::Enclosing;
    argument.spelling = std::move(symbol);
    return argument;
}

// The specialization whose body names `specialization` among the probes of its
// contract, or `specialization` itself where it is no probe: what pairs a
// function template's specialization with the instantiation of its contract.
// Nothing where two bodies name the probe, which is then neither's.
TemplateArgument named_by(CXCursor specialization, const Collector& collector) {
    std::string symbol = symbol_of(specialization);
    const auto owner = collector.probe_owners.find(symbol);
    if (owner == collector.probe_owners.end()) {
        return enclosing(std::move(symbol));
    }
    return enclosing(owner->second);
}

} // namespace

// The template arguments a specialization was instantiated at, as Clang
// resolved them (SPEC.md 42).
//
// Clang owns substitution: these are read back only to pair a specialization
// with the instantiation of its own contract, never to perform substitution
// here. A form this implementation does not read becomes `Other`, which
// compares equal only to the same position of another argument list and so
// never merges two specializations that differ in it.
//
// A member of a class template's specialization has none of its own, and a
// probe of its contract is a member of the same specialization, which is named
// as the class Clang instantiated it in. A member function template's are not
// read from libclang either: its contract is the one its own body names, so the
// two are paired by the name of that body's function.
//
// A function template's are read, and paired by that body as well: what
// libclang reads of two specializations may be alike where the specializations
// are not, as an integral argument is its value without its type, and a class
// its spelling, which two local classes share (SPEC.md TEMPLATE-003).
std::vector<TemplateArgument> template_arguments_of(CXCursor cursor, const Collector& collector) {
    std::vector<TemplateArgument> arguments;
    if (is_member_function(clang_getCursorKind(cursor))) {
        const std::optional<CXCursor> pattern = specialized_template(cursor);
        if (!pattern.has_value()) {
            return arguments;
        }
        arguments.push_back(enclosing(symbol_of(clang_getCursorSemanticParent(cursor))));
        if (clang_getCursorKind(*pattern) == CXCursor_FunctionTemplate) {
            arguments.push_back(named_by(cursor, collector));
        }
        return arguments;
    }
    const int count = clang_Cursor_getNumTemplateArguments(cursor);
    // libclang names a pack's kind and nothing of its elements, so a pack is
    // read from the arguments Clang prints, read once for the specialization.
    std::optional<std::optional<std::vector<std::string>>> printed;
    for (int index = 0; index < count; ++index) {
        const auto position = static_cast<unsigned>(index);
        TemplateArgument argument;
        switch (clang_Cursor_getTemplateArgumentKind(cursor, position)) {
            case CXTemplateArgumentKind_Integral:
                argument.kind = TemplateArgument::Kind::Integral;
                argument.integral = clang_Cursor_getTemplateArgumentValue(cursor, position);
                break;
            case CXTemplateArgumentKind_Type: {
                argument.kind = TemplateArgument::Kind::Type;
                const CXType type = clang_Cursor_getTemplateArgumentType(cursor, position);
                argument.spelling = take(clang_getTypeSpelling(clang_getCanonicalType(type)));
                break;
            }
            case CXTemplateArgumentKind_Pack:
                if (!printed.has_value()) {
                    printed = printed_template_arguments(cursor);
                }
                // A list that does not have one argument per position is not
                // read: the pack stays `Other`, which never tells two
                // specializations apart, so a contract it would pair is
                // refused as not resolved rather than paired with another's.
                if (*printed && (*printed)->size() == static_cast<std::size_t>(count)) {
                    argument.kind = TemplateArgument::Kind::Pack;
                    argument.spelling = (**printed)[position];
                } else {
                    argument.kind = TemplateArgument::Kind::Other;
                    argument.spelling = std::to_string(index);
                }
                break;
            default:
                argument.kind = TemplateArgument::Kind::Other;
                argument.spelling = std::to_string(index);
                break;
        }
        arguments.push_back(std::move(argument));
    }
    arguments.push_back(named_by(cursor, collector));
    return arguments;
}

// Whether `cursor` is a specialization of a function template or a member
// instantiated with its class template, and if so the primary template, or the
// member of the class template, it came from. A specialization of a class
// template, such as one the projector writes for a case split, has template
// arguments too and is no function.
std::optional<CXCursor> specialized_template(CXCursor cursor) {
    const CXCursorKind kind = clang_getCursorKind(cursor);
    if (!is_member_function(kind) &&
        (kind != CXCursor_FunctionDecl || clang_Cursor_getNumTemplateArguments(cursor) <= 0)) {
        return std::nullopt;
    }
    const CXCursor primary = clang_getSpecializedCursorTemplate(cursor);
    if (clang_Cursor_isNull(primary) != 0) {
        return std::nullopt;
    }
    return primary;
}

// The declaration stating the contract of the template `primary`: `primary`
// itself, or whichever of the template's first declaration and its definition
// is selected where `primary` is another declaration of it.
CXCursor stated_declaration(CXCursor primary, const Selection& selection) {
    for (const CXCursor declaration :
         {primary, clang_getCanonicalCursor(primary), clang_getCursorDefinition(primary)}) {
        if (clang_Cursor_isNull(declaration) == 0 &&
            std::ranges::contains(selection.offsets, physical_offset(declaration))) {
            return declaration;
        }
    }
    return primary;
}

std::size_t stated_offset(CXCursor primary, const Selection& selection) {
    return physical_offset(stated_declaration(primary, selection));
}

// Whether `specialization` of the template `primary` is an explicit
// specialization: a function the program writes at a place of its own, where
// the walk of its declarations met it (`Collector::functions`). That walk
// never meets an instantiation of a function template, implicit or explicit,
// and a member instantiated with its class it meets only in a class the
// program instantiates explicitly, at the place of the member it came from.
//
// An explicit specialization is no instantiation of the template. Where it is
// `verified` it states its own contract and the walk selected it; where it is
// not it states none: an ordinary function, which owes the template's contract
// nothing and is not checked against it (SPEC.md DECLCOVER-027, TEMPLATE-003).
bool explicit_specialization(CXCursor specialization, CXCursor primary, const Collector& collector) {
    // What stands where the template is declared or defined was instantiated
    // from it, which spares the search for nearly every specialization.
    const std::size_t offset = physical_offset(specialization);
    for (const CXCursor declaration :
         {primary, clang_getCanonicalCursor(primary), clang_getCursorDefinition(primary)}) {
        if (clang_Cursor_isNull(declaration) == 0 && physical_offset(declaration) == offset) {
            return false;
        }
    }
    const CXCursor canonical = clang_getCanonicalCursor(specialization);
    return std::ranges::any_of(collector.functions, [&](CXCursor function) {
        return clang_equalCursors(clang_getCanonicalCursor(function), canonical) != 0;
    });
}

// Whether `function` is declared in a class template, or in a class nested in
// one: the pattern of a member, which no program runs, rather than a member of
// a class.
bool in_class_template(CXCursor function) {
    for (CXCursor scope = clang_getCursorSemanticParent(function);
         clang_Cursor_isNull(scope) == 0 && clang_isDeclaration(clang_getCursorKind(scope)) != 0;
         scope = clang_getCursorSemanticParent(scope)) {
        const CXCursorKind kind = clang_getCursorKind(scope);
        if (kind == CXCursor_ClassTemplate || kind == CXCursor_ClassTemplatePartialSpecialization) {
            return true;
        }
    }
    return false;
}

// Whether `declaration` stands in a file other than the unit's own text, which
// the offsets of a selection are in: a header may declare another function at
// an offset the unit's text has a verified one at.
static bool in_another_file(CXCursor declaration) {
    CXTranslationUnit unit = clang_Cursor_getTranslationUnit(declaration);
    CXFile own = clang_getFile(unit, take(clang_getTranslationUnitSpelling(unit)).c_str());
    CXFile file = nullptr;
    clang_getFileLocation(clang_getCursorLocation(declaration), &file, nullptr, nullptr, nullptr);
    return file != nullptr && own != nullptr && clang_File_isEqual(file, own) == 0;
}

// Whether `function` is a declaration its author marked `verified`. A
// specialization is verified through the template marked so.
bool marked_verified(CXCursor function, const Selection& selection) {
    const std::optional<CXCursor> primary = specialized_template(function);
    const CXCursor stated = primary.has_value() ? stated_declaration(*primary, selection) : function;
    return std::ranges::contains(selection.verified_offsets, physical_offset(stated)) && !in_another_file(stated);
}

// Every declaration of each verified function, those included that do not say
// `verified` and declare a function one of which does.
std::vector<CXCursor> verified_declarations(const Collector& collector) {
    std::vector<CXCursor> declarations = collector.functions;
    declarations.insert(declarations.end(), collector.selected.begin(), collector.selected.end());
    std::vector<CXCursor> verified;
    for (const CXCursor declaration : declarations) {
        if (marked_verified(declaration, *collector.selection)) {
            verified.push_back(clang_getCanonicalCursor(declaration));
        }
    }
    std::erase_if(declarations, [&](CXCursor declaration) {
        const CXCursor canonical = clang_getCanonicalCursor(declaration);
        return std::ranges::none_of(verified,
                                    [&](CXCursor known) { return clang_equalCursors(known, canonical) != 0; });
    });
    return declarations;
}

std::string refined_template_argument_refusal(const RefinedTemplateArgument& refined) {
    return "refinement '" + refined.refinement + "' is written as a template argument of '" + refined.template_name +
           "', whose instantiation holds it as its base type, where nothing charges its predicate; a refinement is a "
           "template argument only where the sequence model states its elements (SPEC.md STDMODEL-020)";
}

// MODULE-001, MODULE-002. In libclang 22 ExportDecl is an unexposed
// declaration without cursor children. Its declarations are available
// through Clang's indexer. Use the same collector, including the checks
// for unverified storage, and never select declarations from a BMI.
static bool export_block(CXCursor cursor) {
    if (clang_getCursorKind(cursor) != CXCursor_UnexposedDecl)
        return false;
    const auto at = clang_getRangeStart(clang_getCursorExtent(cursor));
    if (!clang_Location_isFromMainFile(at))
        return false;
    const auto unit = clang_Cursor_getTranslationUnit(cursor);
    auto* token = clang_getToken(unit, at);
    if (!token)
        return false;
    const auto spelling = clang_getTokenSpelling(unit, *token);
    clang_disposeTokens(unit, token, 1);
    const auto* name = clang_getCString(spelling);
    const bool exported = name && std::string_view(name) == "export";
    clang_disposeString(spelling);
    return exported;
}

bool visit_declarations(CXIndex index, CXTranslationUnit unit, CXCursorVisitor visit, CXClientData context,
                        bool* imports) {
    struct Walk {
        CXCursorVisitor visit = nullptr;
        CXClientData context = nullptr;
        bool* imports = nullptr;
        bool exports = false;
    } walk{visit, context, imports};
    const auto stopped = clang_visitChildren(
        clang_getTranslationUnitCursor(unit),
        [](CXCursor cursor, CXCursor parent, CXClientData data) {
            auto& current = *static_cast<Walk*>(data);
            if (current.imports && clang_getCursorKind(cursor) == CXCursor_ModuleImportDecl)
                *current.imports = true;
            if (export_block(cursor)) {
                current.exports = true;
                return CXChildVisit_Continue;
            }
            return current.visit(cursor, parent, current.context);
        },
        &walk);
    if (stopped || !walk.exports)
        return true;
    struct ExportIndex {
        std::vector<CXCursor> roots;
        bool failed = false;
    } exports;
    IndexerCallbacks callbacks{};
    callbacks.indexDeclaration = [](CXClientData data, const CXIdxDeclInfo* declaration) {
        auto& found = *static_cast<ExportIndex*>(data);
        if (found.failed || !declaration || declaration->isImplicit ||
            !clang_Location_isFromMainFile(clang_getCursorLocation(declaration->cursor)))
            return;
        auto parent = clang_getCursorLexicalParent(declaration->cursor);
        // The indexer reports the function but not the intervening
        // language linkage declaration in export extern "C++" ...
        while (clang_getCursorKind(parent) == CXCursor_LinkageSpec)
            parent = clang_getCursorLexicalParent(parent);
        if (clang_getCursorKind(parent) != CXCursor_UnexposedDecl)
            return;
        try {
            if (export_block(parent))
                found.roots.push_back(declaration->cursor);
        } catch (...) {
            found.failed = true;
        }
    };
    // Most queries have only a cursor. Allocate a temporary index only for
    // units that actually require the additional export walk.
    std::unique_ptr<void, decltype(&clang_disposeIndex)> owned(nullptr, clang_disposeIndex);
    if (!index) {
        owned.reset(clang_createIndex(0, 0));
        if (!owned)
            return false;
        index = owned.get();
    }
    const auto action = clang_IndexAction_create(index);
    if (!action)
        return false;
    const auto status =
        clang_indexTranslationUnit(action, &exports, &callbacks, sizeof(callbacks), CXIndexOpt_None, unit);
    clang_IndexAction_dispose(action);
    if (status != 0 || exports.failed)
        return false;
    for (const auto root : exports.roots) {
        const auto result = visit(root, clang_getCursorLexicalParent(root), context);
        if (result == CXChildVisit_Break ||
            (result == CXChildVisit_Recurse && clang_visitChildren(root, visit, context)))
            break;
    }
    return true;
}

bool visit_visible_declarations(CXTranslationUnit unit, CXCursorVisitor visit, CXClientData context) {
    bool imports = false;
    return visit_declarations(nullptr, unit, visit, context, &imports) && !imports;
}

CXChildVisitResult collect(CXCursor cursor, CXCursor, CXClientData data) {
    auto& collector = *static_cast<Collector*>(data);
    const CXCursorKind kind = clang_getCursorKind(cursor);

    if (kind == CXCursor_Namespace || kind == CXCursor_UnexposedDecl || kind == CXCursor_LinkageSpec ||
        kind == CXCursor_StructDecl || kind == CXCursor_ClassDecl || kind == CXCursor_ClassTemplate ||
        kind == CXCursor_ClassTemplatePartialSpecialization || kind == CXCursor_UnionDecl) {
        return CXChildVisit_Recurse;
    }

    // A member function is selected like any other: a verified member by the
    // offset of its declaration in the class, and a contract probe of one --
    // itself a member of that class -- by its generated name. A conversion
    // function is a member function named by the type it converts to (SPEC.md
    // CONSTRUCT-063).
    const bool member = kind == CXCursor_CXXMethod || kind == CXCursor_ConversionFunction;
    // A member of a class template is a pattern: each specialization of it is
    // selected where the unit instantiates it (instantiations.cpp).
    if ((kind == CXCursor_FunctionDecl || member || kind == CXCursor_Constructor || kind == CXCursor_Destructor) &&
        is_selected(cursor, *collector.selection) && !in_class_template(cursor)) {
        collector.selected.push_back(cursor);
    }
    if (kind == CXCursor_FunctionDecl || member || kind == CXCursor_FunctionTemplate || kind == CXCursor_Constructor ||
        kind == CXCursor_Destructor) {
        collector.functions.push_back(cursor);
        const bool verified = std::ranges::find(collector.selection->verified_offsets, physical_offset(cursor)) !=
                              collector.selection->verified_offsets.end();
        return verified || generated_name(cursor, *collector.selection) ? CXChildVisit_Continue : CXChildVisit_Recurse;
    }
    // A variable declared outside a verified body is storage ordinary C++
    // establishes without any obligation, so a refinement on it would be a fact
    // nothing proved.
    //
    // A data member is different: it has no value of its own until an object is
    // constructed, and every construction and write is checked where it happens
    // (SPEC.md 17.6). Declaring one is therefore sound, and the objects built
    // from it are what carry the obligations.
    //
    // The pointer the projector declares to what an explicit instantiation
    // names has the type written there, which may name a refinement, and is no
    // storage of the program.
    if (kind == CXCursor_VarDecl && !generated_name(cursor, *collector.selection))
        collector.unverified_storage.push_back(cursor);

    return collector.selection->refinements.empty() ? CXChildVisit_Continue : CXChildVisit_Recurse;
}

// Collect the specializations of function templates that this unit actually
// instantiated (SPEC.md 42, TEMPLATE-001).
//
// An implicit instantiation is not a child of the translation unit cursor, so
// it cannot be found by walking declarations: it is reached from the use that
// caused it. Every reference is followed and the referenced declaration taken,
// which is the specialization Clang selected and instantiated. Nothing here
// decides which specialization a use denotes -- Clang already did, including
// overload resolution and constraints (SPEC.md TEMPLATE-002).
CXChildVisitResult collect_specializations(CXCursor cursor, CXCursor, CXClientData data) {
    auto& collector = *static_cast<Collector*>(data);
    const CXCursorKind kind = clang_getCursorKind(cursor);
    if (kind != CXCursor_CallExpr && kind != CXCursor_DeclRefExpr && kind != CXCursor_MemberRefExpr) {
        return CXChildVisit_Recurse;
    }
    const CXCursor referenced = clang_getCursorReferenced(cursor);
    if (clang_Cursor_isNull(referenced) != 0) {
        return CXChildVisit_Recurse;
    }
    const auto primary = specialized_template(referenced);
    if (!primary) {
        return CXChildVisit_Recurse;
    }
    // Only a specialization of a declaration this unit marked verified is
    // checked here, or of a probe the projector generated for one. The
    // primary's own location is what the projector recorded, because that is
    // where the author wrote the declaration.
    if (!generated_name(referenced, *collector.selection) &&
        !std::ranges::contains(collector.selection->offsets, stated_offset(*primary, *collector.selection))) {
        return CXChildVisit_Recurse;
    }
    if (explicit_specialization(referenced, *primary, collector)) {
        return CXChildVisit_Recurse;
    }
    if (const auto refined = refined_template_argument(cursor, *collector.selection)) {
        collector.refused_arguments.emplace_back(refined_template_argument_refusal(*refined), cursor);
    }
    const auto symbol = symbol_of(referenced);
    const bool known = std::ranges::any_of(collector.specializations,
                                           [&](CXCursor candidate) { return symbol_of(candidate) == symbol; });
    if (!known) {
        collector.specializations.push_back(referenced);
        // The instantiated body refers to this specialization's own contract
        // probes, which C++ instantiates at the same arguments. Those
        // instantiations exist only inside the body, so they are collected by
        // descending into it: that is what makes the proposition checked the
        // one written for these arguments (SPEC.md TEMPLATE-001).
        clang_visitChildren(referenced, collect_specializations, &collector);
    }
    return CXChildVisit_Recurse;
}

// Detect an explicit refinement use at an unverified storage/callable boundary.
// These are Clang declaration-reference edges, including ordinary aliases and
// type constructors; no pointer/pointee or container-wide fact is inferred.
std::optional<std::string> refinement_use(CXCursor declaration, const Selection& selection, unsigned depth,
                                          std::unordered_set<std::size_t>* visited) {
    if (depth > kMaxExpressionDepth)
        return "unresolved alias chain";

    // Record types reach one another, and themselves: a glibc `FILE` is a
    // `struct _IO_FILE` whose fields point back at `_IO_FILE`. Walking that
    // without remembering where we have been revisits the same declarations
    // until the depth guard trips, and the guard's "unresolved alias chain"
    // would then be reported as a refinement on a standard header that
    // declares none. A declaration is therefore visited once per query.
    std::unordered_set<std::size_t> owned;

    if (visited == nullptr)
        visited = &owned;

    if (!visited->insert(physical_offset(declaration)).second)
        return std::nullopt;
    const auto entry =
        std::ranges::find(selection.refinements, physical_offset(declaration), &Selection::Refinement::alias_offset);
    if (entry != selection.refinements.end())
        return entry->name;
    const auto initializer = clang_Cursor_getVarDeclInitializer(declaration);
    for (const auto child : children_of(declaration)) {
        const auto kind = clang_getCursorKind(child);
        if ((!clang_Cursor_isNull(initializer) && clang_equalCursors(initializer, child)) ||
            kind == CXCursor_ParmDecl || clang_isStatement(kind))
            break;
        if (kind == CXCursor_TypeRef || kind == CXCursor_TemplateRef) {
            const auto referenced = clang_getCursorReferenced(child);
            const auto referenced_kind = clang_getCursorKind(referenced);
            if (referenced_kind == CXCursor_TypeAliasDecl || referenced_kind == CXCursor_TypedefDecl ||
                referenced_kind == CXCursor_TypeAliasTemplateDecl) {
                if (auto use = refinement_use(referenced, selection, depth + 1, visited))
                    return use;
            }
        }
        if (kind == CXCursor_TypeAliasDecl) {
            if (auto use = refinement_use(child, selection, depth + 1, visited))
                return use;
        }
        // A record's refined member is storage this declaration establishes
        // too. Constructing the object outside a verified body would put a
        // value in that member without proving its predicate, so the record
        // counts as a refinement use exactly as a directly refined type does
        // (SPEC.md 17.6).
        if (kind == CXCursor_TypeRef) {
            const auto definition = clang_getCursorDefinition(clang_getCursorReferenced(child));
            const auto definition_kind = clang_getCursorKind(definition);
            if (definition_kind == CXCursor_StructDecl || definition_kind == CXCursor_ClassDecl) {
                for (const auto field : children_of(definition)) {
                    if (clang_getCursorKind(field) != CXCursor_FieldDecl)
                        continue;
                    if (auto use = refinement_use(field, selection, depth + 1, visited))
                        return use;
                }
            }
        }
    }
    return std::nullopt;
}

static bool charges_arguments(CXCursor named_template) {
    return in_namespace_std(named_template) || mathematical_namespace(named_template);
}

// A refinement written as a template argument of a template outside the
// standard library, among the references `cursor` holds directly: a
// declaration whose type names such a template, or a reference to a
// specialization of such a function template. The instantiation holds the
// refinement as its base type, so nothing there charges the predicate while
// the refinement is still written (SPEC.md STDMODEL-020). A standard template
// with a refined argument is governed by the sequence model or refused by it, and a mathematical collection keeps the
// refinement in its element type, whose membership is charged (CXXTYPE-006).
std::optional<RefinedTemplateArgument> refined_template_argument(CXCursor cursor, const Selection& selection,
                                                                 unsigned depth) {
    if (selection.refinements.empty() || depth > kMaxExpressionDepth) {
        return std::nullopt;
    }
    std::optional<std::string> user_template;
    // A refinement a template's own parameter takes by default reaches every
    // use that leaves that argument out.
    const auto defaulted = [&](CXCursor named_template) -> std::optional<RefinedTemplateArgument> {
        for (const CXCursor parameter : children_of(named_template)) {
            if (clang_getCursorKind(parameter) != CXCursor_TemplateTypeParameter) {
                continue;
            }
            for (const CXCursor argument : children_of(parameter)) {
                if (clang_getCursorKind(argument) != CXCursor_TypeRef) {
                    continue;
                }
                if (auto refinement = refinement_use(clang_getCursorReferenced(argument), selection)) {
                    return RefinedTemplateArgument{std::move(*refinement), qualified_name_of(named_template)};
                }
            }
        }
        return std::nullopt;
    };
    const CXCursor referenced = clang_getCursorReferenced(cursor);
    if (clang_isExpression(clang_getCursorKind(cursor)) != 0 && clang_Cursor_isNull(referenced) == 0) {
        const CXCursor primary = clang_getSpecializedCursorTemplate(referenced);
        if (clang_Cursor_isNull(primary) == 0 && !charges_arguments(primary)) {
            user_template = qualified_name_of(primary);
            if (auto by_default = defaulted(primary)) {
                return by_default;
            }
        }
    }
    const CXCursor initializer = clang_Cursor_getVarDeclInitializer(cursor);
    for (const CXCursor child : bridge::written_children_of(cursor)) {
        if (clang_Cursor_isNull(initializer) == 0 && clang_equalCursors(child, initializer) != 0) {
            break;
        }
        const CXCursorKind kind = clang_getCursorKind(child);
        if (kind == CXCursor_TemplateRef) {
            const CXCursor named = clang_getCursorReferenced(child);
            if (!user_template.has_value() && !charges_arguments(named)) {
                user_template = qualified_name_of(named);
                if (auto by_default = defaulted(named)) {
                    return by_default;
                }
            }
            continue;
        }
        // `Box<decltype(p)>` names `p`'s type through `p`.
        if (kind == CXCursor_DeclRefExpr && user_template.has_value()) {
            if (auto refinement = refinement_use(clang_getCursorReferenced(child), selection)) {
                return RefinedTemplateArgument{std::move(*refinement), *user_template};
            }
            continue;
        }
        if (kind != CXCursor_TypeRef) {
            continue;
        }
        const CXCursor named = clang_getCursorReferenced(child);
        if (user_template.has_value()) {
            if (auto refinement = refinement_use(named, selection)) {
                return RefinedTemplateArgument{std::move(*refinement), *user_template};
            }
        }
        // An alias of such a specialization hides it from the declaration.
        const CXCursorKind named_kind = clang_getCursorKind(named);
        if (named_kind == CXCursor_TypeAliasDecl || named_kind == CXCursor_TypedefDecl) {
            if (auto hidden = refined_template_argument(named, selection, depth + 1)) {
                return hidden;
            }
        }
    }
    return std::nullopt;
}

namespace {

// RUNTIMECHECK-019. Check the actual operand of each admitted construct.
// Merely being nested inside a return, call or condition does not suffice.
// Match the projected callee's physical offset so ordinary C++ calls named
// validate, repeated #line coordinates and parentheses cause no ambiguity.
struct ValidationPositions {
    std::set<std::size_t> pending;

    void operand(CXCursor expression) {
        const auto call = bridge::strip_parens(expression);
        if (clang_getCursorKind(call) == CXCursor_CallExpr)
            pending.erase(physical_offset(call));
    }

    void inspect(CXCursor cursor) {
        switch (clang_getCursorKind(cursor)) {
            case CXCursor_ReturnStmt:
            case CXCursor_ConditionalOperator:
            case CXCursor_WhileStmt:
            case CXCursor_DoStmt: {
                const auto parts = children_of(cursor);
                if (!parts.empty())
                    operand(clang_getCursorKind(cursor) == CXCursor_DoStmt ? parts.back() : parts.front());
                break;
            }
            case CXCursor_IfStmt: {
                const auto head = selection_head(cursor);
                if (!head || head->immediate)
                    break;
                for (const auto part : children_of(cursor)) {
                    const auto start = start_of(part);
                    if (before(start, head->file, head->close) && (!head->separator || start.offset > *head->separator))
                        operand(part);
                }
                break;
            }
            case CXCursor_ForStmt:
                if (const auto parts = for_parts(cursor); parts && parts->condition)
                    operand(*parts->condition);
                break;
            case CXCursor_BinaryOperator: {
                const auto op = clang_getCursorBinaryOperatorKind(cursor);
                if (op == CXBinaryOperator_LAnd || op == CXBinaryOperator_LOr)
                    for (const auto part : children_of(cursor))
                        operand(part);
                break;
            }
            case CXCursor_UnaryOperator:
                if (clang_getCursorUnaryOperatorKind(cursor) == CXUnaryOperator_LNot)
                    for (const auto part : children_of(cursor))
                        operand(part);
                break;
            case CXCursor_VarDecl: {
                if (clang_getCanonicalType(clang_getCursorType(cursor)).kind != CXType_Bool)
                    break;
                const auto value = bridge::strip_parens(clang_Cursor_getVarDeclInitializer(cursor));
                if (clang_getCursorKind(value) == CXCursor_InitListExpr) {
                    const auto list = children_of(value);
                    if (list.size() == 1)
                        operand(list.front());
                } else {
                    operand(value);
                }
                break;
            }
            case CXCursor_CallExpr:
                for (int i = 0; i < clang_Cursor_getNumArguments(cursor); ++i)
                    operand(clang_Cursor_getArgument(cursor, static_cast<unsigned>(i)));
                break;
            default:
                break;
        }
    }
};

CXChildVisitResult validation_position(CXCursor cursor, CXCursor, CXClientData data) {
    auto& positions = *static_cast<ValidationPositions*>(data);
    if (positions.pending.empty())
        return CXChildVisit_Break;
    // The full preprocessed translation unit includes all headers. Visit
    // only subtrees whose physical extent still contains a written site.
    const auto range = clang_getCursorExtent(cursor);
    unsigned begin = 0;
    unsigned end = 0;
    clang_getFileLocation(clang_getRangeStart(range), nullptr, nullptr, nullptr, &begin);
    clang_getFileLocation(clang_getRangeEnd(range), nullptr, nullptr, nullptr, &end);
    const auto next = positions.pending.lower_bound(begin);
    if (next == positions.pending.end() || *next >= end)
        return CXChildVisit_Continue;
    const auto kind = clang_getCursorKind(cursor);
    if (kind == CXCursor_UnaryExpr || kind == CXCursor_CXXTypeidExpr || kind == CXCursor_TypeAliasDecl ||
        kind == CXCursor_TypedefDecl || kind == CXCursor_StaticAssert)
        return CXChildVisit_Continue;
    positions.inspect(cursor);
    return CXChildVisit_Recurse;
}

} // namespace

void check_validation_positions(CXTranslationUnit unit, const ParseRequest& request, TranslationUnit& result) {
    ValidationPositions positions;
    for (const auto& refinement : request.selection.refinements)
        positions.pending.insert(refinement.validation_calls.begin(), refinement.validation_calls.end());
    if (positions.pending.empty())
        return;
    if (!visit_declarations(nullptr, unit, validation_position, &positions)) {
        result.has_errors = true;
        result.diagnostics.push_back({Severity::Error,
                                      Category::Internal,
                                      "Clang could not enumerate module exports for validation (SPEC.md MODULE-002)",
                                      {}});
        return;
    }
    const auto file = clang_getFile(unit, request.path.c_str());
    for (const auto offset : positions.pending) {
        const auto location = file && std::in_range<unsigned>(offset)
                                  ? clang_getLocationForOffset(unit, file, static_cast<unsigned>(offset))
                                  : clang_getNullLocation();
        result.has_errors = true;
        result.diagnostics.push_back(
            {Severity::Error, Category::UnsupportedSemantics,
             "a validation expression must be an if, loop or conditional test, an operand of &&, || or !, "
             "a bool local initializer, a return value or an argument (SPEC.md RUNTIMECHECK-019)",
             bridge::presumed_location(location)});
    }
}

// RUNTIMECHECK-018, RUNTIMECHECK-021. The alias and its runtime
// validator undergo separate C++ lookups. Either can be shadowed without
// changing the other. Compare declarations, even for equal carriers.
void check_validation_lookups(CXTranslationUnit unit, const ParseRequest& request, TranslationUnit& result) {
    const auto file = clang_getFile(unit, request.path.c_str());
    const auto denotes = [&](std::size_t use, std::size_t expected, CXCursorKind kind) {
        if (file == nullptr || use > std::numeric_limits<unsigned>::max())
            return false;
        const auto location = clang_getLocationForOffset(unit, file, static_cast<unsigned>(use));
        const auto declaration = clang_getCursorReferenced(clang_getCursor(unit, location));
        if (clang_getCursorKind(declaration) != kind)
            return false;
        CXFile source = nullptr;
        unsigned position = 0;
        clang_getSpellingLocation(clang_getCursorLocation(declaration), &source, nullptr, nullptr, &position);
        return source == file && position == expected;
    };
    for (const auto& site : request.validation_lookups) {
        if (denotes(site.type_use, site.alias_declaration, CXCursor_TypeAliasDecl) &&
            denotes(site.function_use, site.function_declaration, CXCursor_FunctionDecl))
            continue;
        result.has_errors = true;
        result.diagnostics.push_back({Severity::Error, Category::UnsupportedSemantics,
                                      "validate<" + site.refinement +
                                          "> must name the same refinement as its runtime validator "
                                          "(SPEC.md RUNTIMECHECK-018, RUNTIMECHECK-021)",
                                      site.location});
    }
}

} // namespace cppl::clangbridge::detail

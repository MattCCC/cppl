#include "proof_instantiation.hpp"

#include "collect.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "domains.hpp"
#include "entry_values.hpp"
#include "implementation_entities.hpp"
#include "places.hpp"
#include "proof_instantiation_checker.hpp"
#include "types.hpp"

#include <algorithm>
#include <array>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <functional>
#include <iterator>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::clangbridge::detail {

using bridge::main_file_offset;
using instantiation::Checker;
using instantiation::children_of;
using instantiation::considered;
using instantiation::Hazard;
using instantiation::is_function;
using instantiation::is_null;
using instantiation::is_operator_name;
using instantiation::is_record;
using instantiation::kind_of;
using instantiation::kMaxDepth;
using instantiation::library_lookup_name;
using instantiation::qualified;
using instantiation::spelling;
using instantiation::usr;

std::vector<Diagnostic> proof_only_instantiations(CXTranslationUnit unit, const Selection& selection,
                                                  const std::vector<CXCursor>& specializations) {
    if (selection.proof_only.empty()) {
        return {};
    }
    Checker checker(unit, selection);
    checker.walk(clang_getTranslationUnitCursor(unit));
    for (const CXCursor specialization : specializations) {
        checker.walk_specialization(specialization);
    }
    return checker.take_findings();
}

void Checker::walk(CXCursor root) {
    if (kind_of(root) == CXCursor_TranslationUnit) {
        if (!visit_declarations(nullptr, translation_unit_, &Checker::visit, this)) {
            findings_.push_back({Severity::Error,
                                 Category::Internal,
                                 "Clang could not enumerate module exports in proof-only text (SPEC.md ERASE-019)",
                                 {}});
        }
        return;
    }
    clang_visitChildren(root, &Checker::visit, this);
}

void Checker::walk_specialization(CXCursor specialization) {
    CXCursor scope = clang_getCursorSemanticParent(specialization);
    for (unsigned depth = 0; depth < kMaxDepth && !is_null(scope) && is_record(kind_of(scope)); ++depth) {
        if (!is_null(clang_getSpecializedCursorTemplate(scope))) {
            completed_.insert(usr(scope));
        }
        scope = clang_getCursorSemanticParent(scope);
    }
    if (contract_probe(spelling(specialization))) {
        enter_probe(specialization);
    } else {
        walk(specialization);
    }
    completed_.clear();
}

std::vector<Diagnostic> Checker::take_findings() {
    return std::move(findings_);
}

CXChildVisitResult Checker::visit(CXCursor cursor, CXCursor parent, CXClientData data) {
    auto& self = *static_cast<Checker*>(data);
    self.parent_ = parent;
    return self.enter(cursor);
}

void Checker::visit_subtree(CXCursor cursor) {
    if (enter(cursor) == CXChildVisit_Recurse) {
        clang_visitChildren(cursor, &Checker::visit, this);
    }
}

bool Checker::proof_only(std::size_t offset) const {
    const auto after = std::ranges::upper_bound(spans_, offset, {}, &source::ByteSpan::offset);
    return after != spans_.begin() && offset < std::prev(after)->end();
}

bool Checker::overlaps(std::size_t begin, std::size_t end) const {
    const auto first = std::ranges::upper_bound(spans_, begin, {}, &source::ByteSpan::end);
    return first != spans_.end() && first->offset <= end;
}

bool Checker::generated_name(std::string_view name) const {
    return !prefix_.empty() && name.starts_with(prefix_);
}

bool Checker::contract_probe(std::string_view name) const {
    if (!generated_name(name)) {
        return false;
    }
    const std::string_view rest = name.substr(prefix_.size());
    return rest.starts_with("ensures_") || rest.starts_with("expects_") || rest.starts_with("decreases_");
}

bool Checker::generated(CXCursor declaration) const {
    // The projector's `$ol`, which a postcondition's old(...) is written as
    // (SPEC.md 11.4), is declared and never defined: a specialization of it
    // instantiates its signature and reaches no code. So are the observations
    // of the mathematical collections, in the projector's `$math`.
    if (entry_marker(declaration) || mathematical_namespace(declaration)) {
        return true;
    }
    CXCursor scope = declaration;
    for (unsigned depth = 0; depth < kMaxDepth && !is_null(scope); ++depth) {
        const CXCursorKind kind = kind_of(scope);
        if (kind == CXCursor_TranslationUnit || kind == CXCursor_Namespace) {
            return false;
        }
        if (generated_name(spelling(scope))) {
            return true;
        }
        scope = clang_getCursorSemanticParent(scope);
    }
    return false;
}

bool Checker::scaffolding(CXCursorKind kind, std::string_view name, bool inside) const {
    if (generated_name(name)) {
        const std::string_view rest = name.substr(prefix_.size());
        if (rest.starts_with("force_") || rest.starts_with("instantiate_")) {
            return true;
        }
        if (kind == CXCursor_ClassTemplate || kind == CXCursor_ClassTemplatePartialSpecialization ||
            kind == CXCursor_FunctionTemplate || is_record(kind)) {
            return true;
        }
    }
    return inside &&
           (kind == CXCursor_TypeAliasDecl || kind == CXCursor_TypedefDecl || kind == CXCursor_TypeAliasTemplateDecl);
}

CXChildVisitResult Checker::enter(CXCursor cursor) {
    const CXSourceRange extent = clang_getCursorExtent(cursor);
    const auto begin = main_file_offset(clang_getRangeStart(extent));
    const auto end = main_file_offset(clang_getRangeEnd(extent));
    if (begin.has_value() && end.has_value() && !overlaps(*begin, *end)) {
        return CXChildVisit_Continue;
    }
    const CXCursorKind kind = kind_of(cursor);
    const auto at = main_file_offset(clang_getCursorLocation(cursor));
    const bool inside = at.has_value() && proof_only(*at);
    if (clang_isDeclaration(kind) != 0) {
        const std::string name = spelling(cursor);
        if (contract_probe(name)) {
            enter_probe(cursor);
            return CXChildVisit_Continue;
        }
        if (scaffolding(kind, name, inside)) {
            return CXChildVisit_Continue;
        }
    }
    if (inside) {
        check(cursor, kind);
    }
    return CXChildVisit_Recurse;
}

void Checker::enter_probe(CXCursor probe) {
    const auto at = main_file_offset(clang_getCursorLocation(probe));
    if (at.has_value() && proof_only(*at)) {
        check(probe, kind_of(probe));
    }
    const bool defined = std::ranges::find(defined_probes_, spelling(probe)) != defined_probes_.end();
    for (const CXCursor child : children_of(probe)) {
        const CXCursorKind kind = kind_of(child);
        if (kind == CXCursor_ParmDecl) {
            const CXTypeKind passing = clang_getCanonicalType(clang_getCursorType(child)).kind;
            if (defined || passing == CXType_LValueReference || passing == CXType_RValueReference) {
                continue;
            }
        } else if (kind != CXCursor_CompoundStmt) {
            continue;
        }
        visit_subtree(child);
    }
}

namespace {

// The final definition Clang returns need not have been visible at the
// proof-only use. A trait instantiated on a reference can observe completion.
// For concepts even a complete class is insufficient. A later overload can
// change argument-dependent lookup. These are properties of a particular
// use, so do not cache them with the declaration's structural hazards.
std::optional<Hazard> lookup_hazard(CXType type, std::size_t use, bool in_concept, unsigned depth,
                                    std::set<std::string>& seen) {
    if (depth > kMaxDepth)
        return Hazard{"depth", "a type nested more deeply than this implementation follows"};
    const auto canonical = clang_getCanonicalType(type);
    switch (canonical.kind) {
        case CXType_Pointer:
        case CXType_LValueReference:
        case CXType_RValueReference:
            return lookup_hazard(clang_getPointeeType(canonical), use, in_concept, depth + 1, seen);
        case CXType_ConstantArray:
        case CXType_IncompleteArray:
            return lookup_hazard(clang_getArrayElementType(canonical), use, in_concept, depth + 1, seen);
        case CXType_Record:
        case CXType_Enum:
            break;
        default:
            return std::nullopt;
    }
    const auto declaration = clang_getTypeDeclaration(canonical);
    if (const auto key = usr(declaration); !key.empty() && !seen.insert(key).second)
        return std::nullopt;
    if (!is_null(declaration) && !implementation_entity(declaration)) {
        const auto definition = clang_getCursorDefinition(declaration);
        if (!is_null(definition)) {
            const auto at = main_file_offset(clang_getCursorLocation(definition));
            if (at && use < *at)
                return Hazard{usr(declaration), "a template before the definition of '" + qualified(declaration) + "'"};
        }
        if (in_concept)
            return Hazard{usr(declaration), "a concept whose lookup can change for '" + qualified(declaration) + "'"};
    }
    const int count = clang_Type_getNumTemplateArguments(canonical);
    for (int i = 0; i < count; ++i) {
        const auto argument = clang_Type_getTemplateArgumentAsType(canonical, static_cast<unsigned>(i));
        if (argument.kind != CXType_Invalid) {
            if (auto hazard = lookup_hazard(argument, use, in_concept, depth + 1, seen))
                return hazard;
        }
    }
    return std::nullopt;
}

// The first class or enumeration of the program a type involves.
std::optional<CXCursor> program_type(CXType type, unsigned depth, std::set<std::string>& seen) {
    if (depth > kMaxDepth)
        return std::nullopt;
    const auto canonical = clang_getCanonicalType(type);
    const auto any_of = [&](int count, const auto& at) -> std::optional<CXCursor> {
        for (int i = 0; i < count; ++i) {
            if (const CXType inner = at(static_cast<unsigned>(i)); inner.kind != CXType_Invalid) {
                if (auto found = program_type(inner, depth + 1, seen))
                    return found;
            }
        }
        return std::nullopt;
    };
    switch (canonical.kind) {
        case CXType_Pointer:
        case CXType_LValueReference:
        case CXType_RValueReference:
        case CXType_MemberPointer:
            return program_type(clang_getPointeeType(canonical), depth + 1, seen);
        case CXType_ConstantArray:
        case CXType_IncompleteArray:
            return program_type(clang_getArrayElementType(canonical), depth + 1, seen);
        case CXType_FunctionProto:
            if (auto found = program_type(clang_getResultType(canonical), depth + 1, seen))
                return found;
            return any_of(clang_getNumArgTypes(canonical), [&](unsigned i) { return clang_getArgType(canonical, i); });
        case CXType_Record:
        case CXType_Enum:
            break;
        default:
            return std::nullopt;
    }
    const auto declaration = clang_getTypeDeclaration(canonical);
    if (const auto key = usr(declaration); !key.empty() && !seen.insert(key).second)
        return std::nullopt;
    if (!is_null(declaration) && !implementation_entity(declaration))
        return declaration;
    return any_of(clang_Type_getNumTemplateArguments(canonical),
                  [&](unsigned i) { return clang_Type_getTemplateArgumentAsType(canonical, i); });
}

std::optional<CXCursor> program_type(CXType type) {
    std::set<std::string> seen;
    return program_type(type, 0, seen);
}

// The class templates of the library this implementation models. Their
// definitions are trusted to look nothing up for their arguments where they
// are instantiated (TRUST.md TCB-SOURCE-010).
bool modeled_class(CXCursor specialization) {
    return library_kind(specialization) != source::RepresentationKind::Record;
}

bool modeled_template(CXCursor primary) {
    constexpr auto modeled =
        std::to_array<std::string_view>({"variant", "optional", "expected", "pair", "tuple", "array", "vector",
                                         "basic_string", "basic_string_view", "span"});
    CXCursor scope = bridge::enclosing_scope(clang_getCanonicalCursor(primary));
    while (kind_of(scope) == CXCursor_Namespace && clang_Cursor_isInlineNamespace(scope) != 0)
        scope = bridge::enclosing_scope(scope);
    return kind_of(scope) == CXCursor_Namespace && spelling(scope) == "std" &&
           kind_of(bridge::enclosing_scope(scope)) == CXCursor_TranslationUnit &&
           std::ranges::contains(modeled, spelling(primary));
}

// The first class or enumeration of the program that a type hands to a
// template of the library which may look functions up for it: an argument of
// one that is not modeled, written out or held by a specialization of a
// template of the program's. A class of the program's that is no
// specialization was completed where the program's text defines it.
std::optional<CXCursor> handed_to_library(CXType type, unsigned depth, std::set<std::string>& seen) {
    if (depth > kMaxDepth)
        return std::nullopt;
    const auto canonical = clang_getCanonicalType(type);
    switch (canonical.kind) {
        case CXType_Pointer:
        case CXType_LValueReference:
        case CXType_RValueReference:
            return handed_to_library(clang_getPointeeType(canonical), depth + 1, seen);
        case CXType_ConstantArray:
        case CXType_IncompleteArray:
            return handed_to_library(clang_getArrayElementType(canonical), depth + 1, seen);
        case CXType_Record:
            break;
        default:
            return std::nullopt;
    }
    const auto declaration = clang_getTypeDeclaration(canonical);
    const int arguments = clang_Type_getNumTemplateArguments(canonical);
    if (is_null(declaration) || arguments <= 0)
        return std::nullopt;
    if (const auto key = usr(declaration); !key.empty() && !seen.insert(key).second)
        return std::nullopt;
    if (!implementation_entity(declaration)) {
        struct Fields {
            unsigned depth = 0;
            std::set<std::string>& seen;
            std::optional<CXCursor> found;
        } fields{depth, seen, std::nullopt};
        clang_Type_visitFields(
            canonical,
            [](CXCursor field, CXClientData data) {
                auto& state = *static_cast<Fields*>(data);
                state.found = handed_to_library(clang_getCursorType(field), state.depth + 1, state.seen);
                return state.found ? CXVisit_Break : CXVisit_Continue;
            },
            &fields);
        return fields.found;
    }
    const bool modeled = modeled_class(declaration);
    for (int i = 0; i < arguments; ++i) {
        const CXType argument = clang_Type_getTemplateArgumentAsType(canonical, static_cast<unsigned>(i));
        if (argument.kind == CXType_Invalid)
            continue;
        if (auto found = modeled ? handed_to_library(argument, depth + 1, seen) : program_type(argument))
            return found;
    }
    return std::nullopt;
}

// A data member, or a member function that is no template and whose result
// and exception specification are written out, was declared in full where
// its class was instantiated.
bool declared_with_class(CXCursor member) {
    const CXCursorKind kind = kind_of(member);
    if (kind == CXCursor_FieldDecl)
        return true;
    if (kind != CXCursor_CXXMethod)
        return false;
    const CXCursor pattern = clang_getSpecializedCursorTemplate(member);
    if (!is_null(pattern) && (kind_of(pattern) != CXCursor_CXXMethod ||
                              clang_getCanonicalType(clang_getCursorResultType(pattern)).kind == CXType_Auto))
        return false;
    switch (clang_getCursorExceptionSpecificationType(member)) {
        case CXCursor_ExceptionSpecificationKind_None:
        case CXCursor_ExceptionSpecificationKind_DynamicNone:
        case CXCursor_ExceptionSpecificationKind_BasicNoexcept:
        case CXCursor_ExceptionSpecificationKind_NoThrow:
            return true;
        default:
            return false;
    }
}

// Whether a member is selected from an object of a modeled class, whose
// bases were completed with it: the library declares what it models in them.
bool of_modeled_object(CXCursor expression, unsigned depth) {
    for (const CXCursor operand : children_of(expression)) {
        if (clang_isExpression(kind_of(operand)) == 0)
            continue;
        CXType type = clang_getCanonicalType(clang_getNonReferenceType(clang_getCursorType(operand)));
        if (type.kind == CXType_Pointer)
            type = clang_getCanonicalType(clang_getPointeeType(type));
        if (type.kind == CXType_Record && modeled_class(clang_getTypeDeclaration(type)))
            return true;
        if (depth < 3 && of_modeled_object(operand, depth + 1))
            return true;
    }
    return false;
}

} // namespace

bool Checker::looks_up(CXCursor declaration, unsigned depth) {
    if (is_null(declaration))
        return false;
    if (depth > kMaxDepth)
        return true;
    if (implementation_entity(declaration))
        return !modeled_template(declaration);
    const std::string key = usr(declaration);
    if (const auto known = looks_up_.find(key); known != looks_up_.end())
        return known->second;
    // A template that names itself adds nothing to what else it names.
    looks_up_[key] = false;
    struct Search {
        Checker* self = nullptr;
        unsigned depth = 0;
        bool found = false;
    } search{this, depth};
    clang_visitChildren(
        declaration,
        [](CXCursor cursor, CXCursor, CXClientData data) {
            auto& state = *static_cast<Search*>(data);
            if (kind_of(cursor) == CXCursor_TemplateRef &&
                state.self->looks_up(clang_getCursorReferenced(cursor), state.depth + 1)) {
                state.found = true;
                return CXChildVisit_Break;
            }
            return CXChildVisit_Recurse;
        },
        &search);
    return looks_up_[key] = search.found;
}

std::optional<Hazard> Checker::library_lookup_hazard(std::optional<CXCursor> subject, std::size_t use) {
    // A type the unit was told of already is not refused a second time.
    if (!subject || generated(*subject) || reported_.contains(usr(*subject)))
        return std::nullopt;
    inventory();
    for (const auto& [key, found] : found_) {
        if (found.position > use) {
            return Hazard{key, "a template of the standard library for '" + qualified(*subject) +
                                   "' before the declaration of '" + qualified(found.declaration) +
                                   "', which the library may find for it"};
        }
    }
    return std::nullopt;
}

void Checker::check_library_arguments(CXCursor holder, CXCursor name, std::size_t use) {
    // A member of the specialization, such as `type` or an enumeration, is
    // written beside the template's name as its arguments are, and is none.
    const std::string named = usr(clang_getCursorReferenced(name));
    const auto member = [&](CXCursor declaration) {
        CXCursor scope = clang_getCursorSemanticParent(declaration);
        for (unsigned level = 0; level < kMaxDepth && !is_null(scope) && !named.empty(); ++level) {
            const CXCursor pattern = clang_getSpecializedCursorTemplate(scope);
            if (usr(scope) == named || (!is_null(pattern) && usr(pattern) == named))
                return true;
            scope = clang_getCursorSemanticParent(scope);
        }
        return false;
    };
    for (const CXCursor argument : children_of(holder)) {
        const CXCursorKind kind = kind_of(argument);
        if (kind == CXCursor_TypeRef) {
            const CXCursor declaration = clang_getCursorReferenced(argument);
            if (!member(declaration))
                report(argument, library_lookup_hazard(program_type(clang_getCursorType(declaration)), use));
        } else if (clang_isExpression(kind) != 0) {
            report(argument, library_lookup_hazard(program_type(clang_getCursorType(argument)), use));
        }
    }
}

void Checker::check_library_reference(CXCursor expression, CXCursor referenced, std::size_t use) {
    CXCursor scope = clang_getCursorSemanticParent(referenced);
    if (is_record(kind_of(scope)) && declared_with_class(referenced) &&
        (modeled_class(scope) || (implementation_entity(scope) && of_modeled_object(expression, 0))))
        return;
    report(expression, library_lookup_hazard(program_type(clang_getCursorType(referenced)), use));
    const int arguments = clang_Cursor_getNumTemplateArguments(referenced);
    for (int index = 0; index < arguments; ++index) {
        const auto position = static_cast<unsigned>(index);
        if (clang_Cursor_getTemplateArgumentKind(referenced, position) == CXTemplateArgumentKind_Type) {
            report(expression, library_lookup_hazard(
                                   program_type(clang_Cursor_getTemplateArgumentType(referenced, position)), use));
        }
    }
    for (unsigned level = 0; level < kMaxDepth && !is_null(scope) && is_record(kind_of(scope)); ++level) {
        report(expression, library_lookup_hazard(program_type(clang_getCursorType(scope)), use));
        scope = clang_getCursorSemanticParent(scope);
    }
}

void Checker::note_lookup(CXCursor function, const std::string& name, std::optional<std::size_t> at) {
    std::string key = usr(function);
    if (key.empty())
        key = "using " + name + "@" + std::to_string(found_.size());
    // The unit is walked in the order it declares, so the first is the
    // earliest. The analysed text is one preprocessed buffer, which holds what
    // a header declares where it is included; a declaration with no place in
    // it, such as one a module exports, counts as declared after all of it.
    found_.try_emplace(key, Found{at.value_or(std::string::npos), function});
}

void Checker::check(CXCursor cursor, CXCursorKind kind) {
    if (const auto at = main_file_offset(clang_getCursorLocation(cursor))) {
        // A template's name is followed by what it is instantiated at; one of
        // the program's may hold the library's.
        if (kind == CXCursor_TemplateRef && looks_up(clang_getCursorReferenced(cursor), 0))
            check_library_arguments(parent_, cursor, *at);
        // An alias declared in the program's text names a specialization
        // that only its use completes.
        if (kind == CXCursor_TypeRef) {
            std::set<std::string> seen;
            report(cursor,
                   library_lookup_hazard(
                       handed_to_library(clang_getCursorType(clang_getCursorReferenced(cursor)), 0, seen), *at));
        }
        if (clang_isExpression(kind) != 0) {
            const CXCursor named = clang_getCursorReferenced(cursor);
            if (!is_null(named) && clang_equalCursors(named, cursor) == 0 && implementation_entity(named))
                check_library_reference(cursor, named, *at);
        }
    }
    if (kind == CXCursor_TypeRef || kind == CXCursor_ConceptSpecializationExpr) {
        const auto at = main_file_offset(clang_getCursorLocation(cursor));
        std::set<std::string> seen;
        const auto check_type = [&](CXCursor reference) {
            if (at && kind_of(reference) == CXCursor_TypeRef)
                report(reference, lookup_hazard(clang_getCursorType(clang_getCursorReferenced(reference)), *at,
                                                kind == CXCursor_ConceptSpecializationExpr, 0, seen));
        };
        if (kind == CXCursor_TypeRef)
            check_type(cursor);
        else
            std::ranges::for_each(children_of(cursor), check_type);
    }
    if (clang_isExpression(kind) != 0) {
        report(cursor, type_hazard(clang_getCursorType(cursor), 0));
        // Any other expression of class type may make an object of it.
        if (kind != CXCursor_DeclRefExpr && kind != CXCursor_MemberRefExpr && kind != CXCursor_ArraySubscriptExpr &&
            kind != CXCursor_UnaryOperator && kind != CXCursor_ParenExpr && kind != CXCursor_UnexposedExpr &&
            kind != CXCursor_ConditionalOperator) {
            report(cursor, held_value_hazard(clang_getCursorType(cursor)));
        }
        const CXCursor referenced = clang_getCursorReferenced(cursor);
        if (!is_null(referenced) && clang_equalCursors(referenced, cursor) == 0) {
            report(cursor, reference_hazard(referenced, 0));
            // A call of the function makes what it takes and returns by value,
            // a default argument Clang shows no expression of included.
            if (is_function(kind_of(referenced))) {
                const CXType signature = clang_getCanonicalType(clang_getCursorType(referenced));
                report(cursor, held_value_hazard(clang_getResultType(signature)));
                for (int index = 0; index < clang_getNumArgTypes(signature); ++index) {
                    report(cursor, held_value_hazard(clang_getArgType(signature, static_cast<unsigned>(index))));
                }
            }
        }
        if (kind == CXCursor_CallExpr) {
            check_call(cursor, referenced);
        } else if (kind == CXCursor_BinaryOperator || kind == CXCursor_CompoundAssignOperator ||
                   kind == CXCursor_UnaryOperator || kind == CXCursor_ArraySubscriptExpr ||
                   kind == CXCursor_CXXNewExpr || kind == CXCursor_CXXDeleteExpr) {
            check_operator(cursor, kind);
        }
        return;
    }
    switch (kind) {
        case CXCursor_VarDecl:
        case CXCursor_ParmDecl:
        case CXCursor_FieldDecl:
            report(cursor, type_hazard(clang_getCursorType(cursor), 0));
            report(cursor, held_value_hazard(clang_getCursorType(cursor)));
            return;
        case CXCursor_FunctionDecl:
        case CXCursor_CXXMethod:
        case CXCursor_FunctionTemplate:
        case CXCursor_ConversionFunction:
            report(cursor, type_hazard(clang_getCursorResultType(cursor), 0));
            report(cursor, held_value_hazard(clang_getCursorResultType(cursor)));
            return;
        case CXCursor_TypeRef:
        case CXCursor_TemplateRef:
        case CXCursor_MemberRef:
        case CXCursor_VariableRef:
        case CXCursor_OverloadedDeclRef:
            report(cursor, reference_hazard(clang_getCursorReferenced(cursor), 0));
            return;
        default:
            return;
    }
}

void Checker::check_call(CXCursor call, CXCursor referenced) {
    const std::string name = spelling(call);
    if (name.empty()) {
        return; // a dependent call's overload set is a cursor of its own
    }
    const bool member =
        !is_null(referenced) && is_function(kind_of(referenced)) && kind_of(referenced) != CXCursor_FunctionDecl;
    if (member) {
        const CXCursor owner = clang_getCursorSemanticParent(referenced);
        report(call, declaration_hazard(owner, clang_getCursorType(owner), 0));
        report(call, member_candidates(owner, [&name](std::string_view candidate) { return candidate == name; }, 0));
        if (!is_operator_name(name)) {
            return;
        }
    }
    report(call, namespace_candidates([&name](std::string_view candidate) { return candidate == name; }));
}

void Checker::check_operator(CXCursor expression, CXCursorKind kind) {
    bool overloaded = kind == CXCursor_CXXNewExpr || kind == CXCursor_CXXDeleteExpr;
    std::vector<CXCursor> records;
    for (CXCursor operand : children_of(expression)) {
        // An operand is read before the conversions C++ applies to it, which
        // libclang wraps it in: an enumeration promoted to an integer was an
        // enumeration when overload resolution saw it.
        for (unsigned depth = 0; depth < kMaxDepth && clang_isExpression(kind_of(operand)) != 0; ++depth) {
            const CXType type = clang_getCanonicalType(clang_getNonReferenceType(clang_getCursorType(operand)));
            if (type.kind == CXType_Record || type.kind == CXType_Enum || type.kind == CXType_Unexposed) {
                overloaded = true;
            }
            if (type.kind == CXType_Record) {
                records.push_back(clang_getTypeDeclaration(type));
            }
            const CXCursorKind wrapper = kind_of(operand);
            const std::vector<CXCursor> inner = children_of(operand);
            if ((wrapper != CXCursor_UnexposedExpr && wrapper != CXCursor_ParenExpr) || inner.size() != 1) {
                break;
            }
            operand = inner.front();
        }
    }
    if (!overloaded) {
        return;
    }
    report(expression, namespace_candidates(is_operator_name));
    for (const CXCursor record : records) {
        report(expression, member_candidates(record, is_operator_name, 0));
    }
}

std::optional<Hazard> Checker::namespace_candidates(const std::function<bool(std::string_view)>& matches) {
    inventory();
    for (const auto& [name, functions] : functions_) {
        if (!matches(name)) {
            continue;
        }
        for (const CXCursor function : functions) {
            if (kind_of(function) == CXCursor_FunctionTemplate) {
                return Hazard{usr(function), "'" + qualified(function) +
                                                 "', a template declared outside the standard library that "
                                                 "overload resolution for '" +
                                                 name + "' considers"};
            }
            if (auto hazard = type_hazard(clang_getCursorType(function), 1)) {
                return considered(std::move(hazard), function, name);
            }
        }
    }
    return std::nullopt;
}

std::optional<Hazard> Checker::member_candidates(CXCursor owner, const std::function<bool(std::string_view)>& matches,
                                                 unsigned depth) {
    if (depth > kMaxDepth) {
        return Hazard{"depth", "a class hierarchy deeper than this implementation follows"};
    }
    if (is_null(owner) || implementation_entity(owner) || generated(owner)) {
        return std::nullopt;
    }
    const CXCursor definition = clang_getCursorDefinition(owner);
    if (is_null(definition)) {
        return std::nullopt;
    }
    for (const CXCursor member : children_of(definition)) {
        const CXCursorKind kind = kind_of(member);
        if (kind == CXCursor_CXXBaseSpecifier) {
            const CXType base = clang_getCanonicalType(clang_getCursorType(member));
            if (auto hazard = member_candidates(clang_getTypeDeclaration(base), matches, depth + 1)) {
                return hazard;
            }
            continue;
        }
        // The projection declares what a case split's binder is initialized
        // with as a member, which is no part of the program.
        const std::string name = spelling(member);
        if (!matches(name) || generated_name(name)) {
            continue;
        }
        if (kind == CXCursor_FunctionTemplate) {
            return Hazard{usr(member), "'" + qualified(member) + "', a member template"};
        }
        if (is_function(kind)) {
            if (auto hazard = type_hazard(clang_getCursorType(member), depth + 1)) {
                return considered(std::move(hazard), member, name);
            }
        }
    }
    return std::nullopt;
}

void Checker::inventory() {
    if (inventoried_) {
        return;
    }
    inventoried_ = true;
    const bool complete = visit_declarations(
        nullptr, translation_unit_,
        [](CXCursor cursor, CXCursor, CXClientData data) {
            auto& self = *static_cast<Checker*>(data);
            const CXCursorKind kind = kind_of(cursor);
            const std::optional<std::size_t> at = main_file_offset(clang_getCursorLocation(cursor));
            // A namespace of the implementation's may hold specializations the
            // program or a third party's header gives.
            if (kind == CXCursor_Namespace || kind == CXCursor_LinkageSpec || kind == CXCursor_UnexposedDecl) {
                return CXChildVisit_Recurse;
            }
            if (clang_isDeclaration(kind) == 0 || implementation_entity(cursor)) {
                return CXChildVisit_Continue;
            }
            // A using-declaration gives its namespace the name it names.
            if (kind == CXCursor_UsingDeclaration) {
                if (const std::string name = spelling(cursor); library_lookup_name(name))
                    self.note_lookup(cursor, name, at);
                return CXChildVisit_Continue;
            }
            if (kind == CXCursor_ClassTemplatePartialSpecialization) {
                const CXCursor primary = clang_getSpecializedCursorTemplate(cursor);
                if (!is_null(primary)) {
                    self.partially_specialized_.insert(usr(primary));
                }
                return CXChildVisit_Recurse;
            }
            if (is_record(kind) || kind == CXCursor_ClassTemplate || kind == CXCursor_FriendDecl) {
                return CXChildVisit_Recurse;
            }
            if (kind == CXCursor_FunctionDecl || kind == CXCursor_FunctionTemplate) {
                const CXCursor scope = clang_getCursorSemanticParent(cursor);
                const CXCursorKind scope_kind = kind_of(scope);
                const std::string name = spelling(cursor);
                if ((scope_kind == CXCursor_Namespace || scope_kind == CXCursor_TranslationUnit ||
                     scope_kind == CXCursor_LinkageSpec) &&
                    !self.generated_name(name) && !entry_marker(cursor) && !mathematical_namespace(cursor)) {
                    self.functions_[name].push_back(cursor);
                    if (library_lookup_name(name))
                        self.note_lookup(cursor, name, at);
                }
            }
            return CXChildVisit_Continue;
        },
        this);
    if (!complete) {
        findings_.push_back({Severity::Error,
                             Category::Internal,
                             "Clang could not enumerate module exports for specialization lookup (SPEC.md ERASE-019)",
                             {}});
    }
}

} // namespace cppl::clangbridge::detail

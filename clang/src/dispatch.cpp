#include "dispatch.hpp"

#include "call_objects.hpp"
#include "collect.hpp"
#include "constructors.hpp"
#include "defaulted_members.hpp"
#include "implementation_entities.hpp"
#include "places.hpp"
#include "signature.hpp"
#include "symbols.hpp"
#include "types.hpp"
#include "unsafe.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <expected>
#include <optional>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

// Virtual member functions: what each overrides, and which functions a call
// dispatched on the object's dynamic type may run (SPEC.md CONTRACT-014,
// CLASS-006, CLASS-016). Everything here is Clang's resolution: which function
// is virtual, which it overrides, whether a class or a function is `final` and
// which linkage a class has. Nothing is read from how a declaration is spelled.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::take;

// Whether `cursor`, a class or a member function, is declared `final`.
bool declared_final(CXCursor cursor) {
    for (const CXCursor child : children_of(cursor)) {
        if (clang_getCursorKind(child) == CXCursor_CXXFinalAttr) {
            return true;
        }
    }
    return false;
}

namespace {

// More overrides than any class hierarchy a unit verifies holds. A hierarchy
// past it is refused rather than followed without bound.
constexpr std::size_t kMaxOverriders = 4096;

// Deeper than any class hierarchy a unit verifies derives.
constexpr unsigned kMaxDerivation = 64;

// The name of a class or a member function: two of either that Clang names
// alike, as two local classes of one name, are two here (symbols.hpp).
std::string usr_of(CXCursor cursor) {
    return symbol_of(cursor);
}

// The types of the direct bases of `record`.
std::vector<CXType> base_types(CXType record) {
    std::vector<CXType> bases;
    clang_visitCXXBaseClasses(
        clang_getCanonicalType(record),
        [](CXCursor base, CXClientData data) {
            static_cast<std::vector<CXType>*>(data)->push_back(clang_getCanonicalType(clang_getCursorType(base)));
            return CXVisit_Continue;
        },
        &bases);
    return bases;
}

// Whether class `record` is the class `owner` names, or derives from it. A
// hierarchy deeper than any the bridge follows is taken to.
bool derives_from(CXType record, const std::string& owner, unsigned depth) {
    if (depth > kMaxDerivation) {
        return true;
    }
    if (usr_of(clang_getCanonicalCursor(clang_getTypeDeclaration(record))) == owner) {
        return true;
    }
    return std::ranges::any_of(base_types(record), [&](CXType base) { return derives_from(base, owner, depth + 1); });
}

void collect_overridden_destructors(CXType record, unsigned depth, std::vector<CXCursor>& found) {
    if (depth > kMaxDerivation) {
        return;
    }
    for (const CXType base : base_types(record)) {
        if (const std::optional<CXCursor> provided = provided_destructor(clang_getTypeDeclaration(base))) {
            const CXCursor canonical = clang_getCanonicalCursor(*provided);
            if (clang_CXXMethod_isVirtual(canonical) != 0 && std::ranges::none_of(found, [&](CXCursor known) {
                    return clang_equalCursors(known, canonical) != 0;
                })) {
                found.push_back(canonical);
            }
            continue;
        }
        collect_overridden_destructors(base, depth + 1, found);
    }
}

// Whether the destructor C++ generates for class `record` runs more of the
// program's than one base's: a member's, or that of a second base.
bool generated_destructor_widens(CXCursor record) {
    const CXType type = clang_getCanonicalType(clang_getCursorType(record));
    const std::vector<CXType> bases = base_types(type);
    if (std::ranges::count_if(bases, [](CXType base) { return destroys_program_object(base); }) > 1) {
        return true;
    }
    bool widens = false;
    clang_Type_visitFields(
        type,
        [](CXCursor field, CXClientData data) {
            bool& found = *static_cast<bool*>(data);
            found = destroys_program_object(clang_getCursorType(field));
            return found ? CXVisit_Break : CXVisit_Continue;
        },
        &widens);
    return widens;
}

// The class the object of `call`, a call of `callee`, has as its dynamic type
// where the call shows it: the class of a variable, a parameter or a member
// that holds the object, or of the temporary a constructor makes, which is then
// no base subobject of another ([intro.object]), and the class a constructor or
// a destructor belongs to, of the object it runs on ([class.cdtor]).
std::optional<CXType> settled_class(CXCursor call, CXCursor callee, const Signature& signature) {
    const std::expected<CallObject, std::string> object = call_object(call, callee);
    if (!object.has_value()) {
        return std::nullopt;
    }
    if (object->receiver && object->path.empty()) {
        if (!signature.own_dynamic_type || !signature.receiver.has_value() ||
            clang_equalCursors(object->declaration, signature.receiver->record) == 0) {
            return std::nullopt;
        }
        return clang_getCanonicalType(clang_getCursorType(signature.receiver->record));
    }
    std::vector<CXCursor> named;
    if (operator_form(call, callee)) {
        named.push_back(clang_Cursor_getArgument(call, 0));
    } else if (const std::vector<CXCursor> children = children_of(call);
               !children.empty() && clang_getCursorKind(children.front()) == CXCursor_MemberRefExpr) {
        if (const std::optional<CXCursor> written = accessed_object(children.front());
            written.has_value() && clang_Cursor_isNull(*written) == 0) {
            named.push_back(*written);
        }
    }
    if (named.size() != 1) {
        return std::nullopt;
    }
    const CXCursor origin = bridge::beneath_upcasts(designated_object(named.front()));
    if (!bridge::most_derived_object(origin) && !provided_construction(origin).has_value()) {
        return std::nullopt;
    }
    return clang_getCanonicalType(clang_getCursorType(origin));
}

} // namespace

std::vector<CXCursor> overridden_destructors(CXCursor record) {
    std::vector<CXCursor> found;
    collect_overridden_destructors(clang_getCursorType(record), 0, found);
    return found;
}

std::vector<CXCursor> overridden_of(CXCursor method) {
    if (clang_getCursorKind(method) == CXCursor_Destructor) {
        return overridden_destructors(clang_getCursorSemanticParent(method));
    }
    std::vector<CXCursor> found;
    CXCursor* overridden = nullptr;
    unsigned count = 0;
    clang_getOverriddenCursors(method, &overridden, &count);
    found.reserve(count);
    for (unsigned index = 0; index < count; ++index) {
        found.push_back(clang_getCanonicalCursor(overridden[index]));
    }
    clang_disposeOverriddenCursors(overridden);
    return found;
}

// Each virtual member function the unit declares is recorded once, by its
// canonical declaration, under every function it directly overrides. A
// definition outside the class is the same function as its declaration and
// adds nothing. Every cursor of the unit is visited, statements included,
// since a class declared in a function body may override as well as any.
DispatchIndex::DispatchIndex(CXIndex index, CXTranslationUnit unit) {
    struct Visit {
        DispatchIndex* index;
        std::unordered_set<std::string> seen;
    } visit{this, {}};
    complete_ = visit_declarations(
        index, unit,
        [](CXCursor cursor, CXCursor, CXClientData data) {
            auto& state = *static_cast<Visit*>(data);
            const CXCursorKind kind = clang_getCursorKind(cursor);
            const bool templated = kind == CXCursor_ClassTemplate ||
                                   kind == CXCursor_ClassTemplatePartialSpecialization || kind == CXCursor_StructDecl ||
                                   kind == CXCursor_ClassDecl;
            const bool destroys = kind == CXCursor_Destructor && clang_CXXMethod_isVirtual(cursor) != 0;
            const bool program = (templated || destroys) && !implementation_entity(cursor);
            const bool provided =
                destroys && program && !first_defaulted(cursor) && clang_CXXMethod_isDeleted(cursor) == 0;
            if ((kind == CXCursor_CXXMethod || provided) && clang_CXXMethod_isVirtual(cursor) != 0) {
                const CXCursor canonical = clang_getCanonicalCursor(cursor);
                const std::string usr = usr_of(canonical);
                if (!usr.empty() && state.seen.insert(usr).second) {
                    state.index->order_.emplace(usr, state.index->order_.size());
                    state.index->methods_.push_back(canonical);
                    for (const CXCursor overridden : overridden_of(canonical)) {
                        state.index->overriders_[usr_of(overridden)].push_back(canonical);
                    }
                }
            }
            if ((kind == CXCursor_StructDecl || kind == CXCursor_ClassDecl) && program &&
                clang_isCursorDefinition(cursor) != 0 && !provided_destructor(cursor).has_value() &&
                !overridden_destructors(cursor).empty() && generated_destructor_widens(cursor)) {
                state.index->widening_destructors_.push_back(cursor);
            }
            // A class template, or a class declared in one deriving from a
            // base its arguments decide, overrides in its specializations.
            if (templated && program) {
                Template found{qualified_name_of(cursor), {}, {}};
                for (const CXCursor child : children_of(cursor)) {
                    const CXCursorKind member = clang_getCursorKind(child);
                    if (member == CXCursor_CXXBaseSpecifier) {
                        found.bases.push_back(clang_getCanonicalType(clang_getCursorType(child)));
                    }
                    if (member == CXCursor_CXXMethod || member == CXCursor_FunctionTemplate) {
                        found.members.push_back(take(clang_getCursorSpelling(child)));
                    }
                }
                const bool pattern =
                    kind == CXCursor_ClassTemplate || kind == CXCursor_ClassTemplatePartialSpecialization ||
                    std::ranges::any_of(found.bases, [](CXType base) { return base.kind != CXType_Record; });
                if (pattern && !found.bases.empty() && !found.members.empty()) {
                    state.index->templates_.push_back(std::move(found));
                }
            }
            return CXChildVisit_Recurse;
        },
        &visit, &imports_);
}

std::optional<std::string> DispatchIndex::templated_override(CXCursor method) const {
    if (imports_ && !declared_final(method) && !declared_final(clang_getCursorSemanticParent(method))) {
        return "Clang cannot enumerate all module exports that may override '" + qualified_name_of(method) +
               "' (SPEC.md MODULE-002, CLASS-016)";
    }
    const std::string name = take(clang_getCursorSpelling(method));
    const std::string owner = usr_of(clang_getCanonicalCursor(clang_getCursorSemanticParent(method)));
    for (const Template& candidate : templates_) {
        // A base its arguments decide may be any class; one they do not is
        // followed to see whether it derives from the method's class.
        const bool reaches = std::ranges::any_of(candidate.bases, [&owner](CXType base) {
            return base.kind != CXType_Record || derives_from(base, owner, 0);
        });
        if (reaches && std::ranges::find(candidate.members, name) != candidate.members.end()) {
            return "'" + candidate.name + "', a class template or a class of one, derives from a base and declares " +
                   "a member '" + name + "', so a specialization of it may override '" + qualified_name_of(method) +
                   "' in a class no declaration of this unit shows; a call dispatched on the object's dynamic type "
                   "could run that override, which is not checked against the contract (SPEC.md CLASS-016)";
        }
    }
    return std::nullopt;
}

std::optional<std::vector<CXCursor>> DispatchIndex::overriders_of(CXCursor method) const {
    std::vector<CXCursor> found;
    std::unordered_set<std::string> reached{usr_of(clang_getCanonicalCursor(method))};
    std::vector<std::string> pending{*reached.begin()};
    while (!pending.empty()) {
        if (found.size() > kMaxOverriders) {
            return std::nullopt;
        }
        const std::string at = pending.back();
        pending.pop_back();
        const auto direct = overriders_.find(at);
        if (direct == overriders_.end()) {
            continue;
        }
        for (const CXCursor overrider : direct->second) {
            std::string usr = usr_of(overrider);
            if (reached.insert(usr).second) {
                found.push_back(overrider);
                pending.push_back(std::move(usr));
            }
        }
    }
    // The order the unit declares them in, whatever order they were reached.
    std::ranges::sort(found, [this](CXCursor lhs, CXCursor rhs) {
        const auto left = order_.find(usr_of(lhs));
        const auto right = order_.find(usr_of(rhs));
        return (left == order_.end() ? 0 : left->second) < (right == order_.end() ? 0 : right->second);
    });
    return found;
}

// A call dispatched on `method` may run any override of it in any class that
// derives from the method's class. Every such class is declared in this unit
// only when none can be declared elsewhere: the method is `final`, so nothing
// overrides it; its class is `final`, so nothing derives from it; or its class
// has internal linkage, as a class of an unnamed namespace does, so a class of
// another unit cannot name it as a base. Otherwise another unit may override
// it in a class this one never sees, whose substitutability nothing here can
// check (SPEC.md TUBOUND-001, CLASS-016).
std::optional<std::string> open_dispatch(CXCursor method) {
    if (declared_final(method)) {
        return std::nullopt;
    }
    const CXCursor record = clang_getCursorSemanticParent(method);
    if (declared_final(record)) {
        return std::nullopt;
    }
    const CXLinkageKind linkage = clang_getCursorLinkage(record);
    if (linkage == CXLinkage_Internal || linkage == CXLinkage_UniqueExternal) {
        return std::nullopt;
    }
    return "'" + qualified_name_of(method) +
           "' may be overridden in a class another translation unit declares, "
           "since '" +
           qualified_name_of(record) +
           "' has external linkage and neither it nor the function is final; a call dispatched on the object's "
           "dynamic type could run that override, which this unit cannot check against the contract (SPEC.md "
           "TUBOUND-001, CLASS-016)";
}

bool abstract_member(CXCursor method) {
    return clang_getCursorKind(method) == CXCursor_CXXMethod && clang_CXXMethod_isPureVirtual(method) != 0 &&
           clang_Cursor_isNull(clang_getCursorDefinition(method)) != 0;
}

bool dispatched_dynamically(CXCursor call, CXCursor callee) {
    if (clang_CXXMethod_isVirtual(callee) == 0) {
        return false;
    }
    const std::vector<CXCursor> children = children_of(call);
    const CXCursor named = children.empty() ? clang_getNullCursor() : bridge::strip_parens(children.front());
    // Asked of a call, libclang answers no for every form but `b.f()`, an
    // operator's among them, whose function no member access names. Asked of the
    // member access, it answers no only where that names a class.
    const bool names_its_class = clang_getCursorKind(named) == CXCursor_MemberRefExpr &&
                                 clang_equalCursors(clang_getCursorReferenced(named), callee) != 0 &&
                                 clang_Cursor_isDynamicCall(named) == 0;
    return !names_its_class;
}

std::expected<std::vector<std::string>, std::string> dispatch_of(CXCursor call, CXCursor callee,
                                                                 const Signature& signature) {
    // `b.Base::f()` names its target: the body of the function it names runs,
    // and the call is that function's like any statically bound member call
    // (SPEC.md CLASS-008). A function with no body has nothing to run.
    if (!dispatched_dynamically(call, callee)) {
        if (abstract_member(callee)) {
            return std::unexpected("the call names pure virtual function '" + qualified_name_of(callee) +
                                   "' by qualification, and it has no body in this unit to run; its contract "
                                   "describes its overrides (SPEC.md CLASS-014, CLASS-016)");
        }
        return std::vector<std::string>{};
    }
    if (signature.dispatch == nullptr) {
        return std::unexpected("a virtual call is not modeled here: it runs whichever override the object's "
                               "dynamic type selects (SPEC.md CLASS-016)");
    }
    // An object whose dynamic type the call shows runs the override of its
    // class, whatever another unit declares.
    const std::optional<CXType> settled = settled_class(call, callee, signature);
    if (!settled.has_value()) {
        if (auto open = open_dispatch(callee)) {
            return std::unexpected(*open);
        }
    }
    if (auto templated = signature.dispatch->templated_override(callee)) {
        return std::unexpected(*templated);
    }
    std::optional<std::vector<CXCursor>> overriders = signature.dispatch->overriders_of(callee);
    if (!overriders.has_value()) {
        return std::unexpected("'" + qualified_name_of(callee) +
                               "' has more overrides than the proof resource limit allows a call to follow");
    }
    if (settled.has_value()) {
        std::erase_if(*overriders, [&](CXCursor overrider) {
            return !derives_from(*settled, usr_of(clang_getCanonicalCursor(clang_getCursorSemanticParent(overrider))),
                                 0);
        });
        if (overriders->empty()) {
            if (clang_CXXMethod_isPureVirtual(callee) != 0) {
                return std::unexpected("the call runs pure virtual function '" + qualified_name_of(callee) +
                                       "' on an object of its own class, which is undefined behavior (C++ "
                                       "[class.abstract], SPEC.md CLASS-016)");
            }
            return std::vector<std::string>{};
        }
    }
    // A function whose unsafe code may write what it is handed may write the
    // whole object it runs on, and storage of a derived class is no place a
    // caller through the base holds: what such a call leaves would be followed
    // only for the base's places (TRUST.md TCB-UNSAFE-004).
    std::vector<CXCursor> runs = *overriders;
    runs.insert(runs.begin(), callee);
    for (const CXCursor target : runs) {
        if (writes_unsafely(signature.unsafe_effects, target)) {
            return std::unexpected("a call dispatched on the object's dynamic type may run '" +
                                   qualified_name_of(target) +
                                   "', which has unsafe code that may write the object it runs on, storage of a "
                                   "derived class included; such a call is verified only where its target is "
                                   "statically determined (TRUST.md TCB-UNSAFE-004, SPEC.md CLASS-016)");
        }
    }
    std::vector<std::string> targets;
    targets.reserve(overriders->size());
    for (const CXCursor overrider : *overriders) {
        targets.push_back(usr_of(overrider));
    }
    return targets;
}

} // namespace cppl::clangbridge::detail

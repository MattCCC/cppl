#include "access.hpp"
#include "call_objects.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/location.hpp"
#include "dispatch.hpp"
#include "lowering.hpp"
#include "places.hpp"
#include "refinements.hpp"
#include "signature.hpp"
#include "types.hpp"
#include "unsafe.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

// A local whose class's destructor is verified (SPEC.md CLASS-005,
// CONTRACT-012, STMT-008). C++ runs that destructor where the local's lifetime
// ends: at the end of the block that declares it, and at every jump that
// leaves that block, a `return` after its value is computed, a `break`, a
// `continue` and a `goto`. Several locals end together in the reverse of the
// order their declarations ran ([stmt.jump], [class.dtor]). Each run is a
// call: it owes the destructor's precondition at the values its object's
// members hold there, hands it every member, a read each, and supposes its
// postcondition, which reads no member but as `old(...)`. The object is dead
// afterwards, so nothing that follows reads it.
//
// Where a local's lifetime ends is decided by the statement list declaring
// it: a block, or a substatement C++ gives a scope of its own. That list
// stands in the chain of what follows a point until control leaves it, so a
// local is destroyed where control passes to a continuation whose chain no
// longer holds its list. A local declared where its scope runs past the list,
// an init-statement's or a condition's, is refused. An exception leaving the
// list runs the same destructors as it passes to a handler or out of the
// function (unwinding.cpp, handlers.cpp).
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::take;

// The statement lists still open at `to`: those its chain of what follows
// passes through, the innermost first. A local declared in any other is out
// of scope there.
std::vector<const std::vector<CXCursor>*> open_scopes(const Continuation* to) {
    std::vector<const std::vector<CXCursor>*> open;
    const Continuation* level = to;
    for (unsigned steps = 0; level != nullptr && steps < kMaxExpressionDepth * 4; ++steps) {
        if (level->statements != nullptr) {
            open.push_back(level->statements);
        }
        if (level->iteration != nullptr) {
            level = level->iteration->exit;
        } else if (level->header != nullptr) {
            level = level->header->exit;
        } else if (level->dispatch != nullptr) {
            level = level->dispatch->exit;
        } else if (level->left != nullptr) {
            level = level->left->exit;
        } else if (level->branch != nullptr) {
            level = level->branch->exit;
        } else {
            level = level->outer;
        }
    }
    return open;
}

namespace {

// Whether `function` is declared not to throw: `noexcept`, `noexcept(true)`
// or `throw()`. A computed specification is taken to throw.
bool declared_non_throwing(CXCursor function) {
    switch (clang_getCursorExceptionSpecificationType(function)) {
        case CXCursor_ExceptionSpecificationKind_BasicNoexcept:
        case CXCursor_ExceptionSpecificationKind_DynamicNone:
        case CXCursor_ExceptionSpecificationKind_NoThrow:
            return true;
        default:
            return false;
    }
}

// Where the first entry of the live object `declaration` stands in `locals`.
std::optional<std::size_t> live_entry(const Locals& locals, CXCursor declaration) {
    for (std::size_t entry = 0; entry < locals.size(); ++entry) {
        if (!locals[entry].tracks_initialization && !locals[entry].destroyed &&
            clang_equalCursors(locals[entry].declaration, declaration) != 0) {
            return entry;
        }
    }
    return std::nullopt;
}

} // namespace

// The destructor a local of type `declared` runs where its lifetime ends, when
// that is one this implementation models: one the class provides and the unit
// marks verified, run on an object of the class itself rather than through a
// reference.
std::optional<CXCursor> BodyLowering::scheduled_destructor(CXType declared) const {
    const CXType canonical = clang_getCanonicalType(declared);
    if (signature.verified == nullptr || canonical.kind != CXType_Record) {
        return std::nullopt;
    }
    const std::optional<CXCursor> provided = provided_destructor(clang_getTypeDeclaration(canonical));
    if (!provided ||
        !std::ranges::contains(*signature.verified, physical_offset(clang_getCanonicalCursor(*provided)))) {
        return std::nullopt;
    }
    return provided;
}

// Records that `destructor` runs on the local `declaration` where its scope
// ends, or why it cannot be: the local must be declared by a statement of the
// list `next` continues, whose end is where its lifetime ends.
std::optional<std::string> BodyLowering::schedule_destruction(CXCursor declaration, CXCursor destructor,
                                                              const std::string& name, const Continuation& next) {
    const auto refusal = [&] {
        return "local '" + name + "' is declared where its lifetime does not end with a block: the destructor '" +
               qualified_name_of(destructor) +
               "' runs where it ends, which is modeled only for a local a statement of a block declares (SPEC.md "
               "CLASS-005)";
    };
    if (next.statements == nullptr || next.index == 0 || next.index > next.statements->size() ||
        (next.outer != nullptr &&
         (next.outer->header != nullptr || next.outer->branch != nullptr || next.outer->dispatch != nullptr))) {
        return refusal();
    }
    // A label does not open a scope, so a local a labelled declaration declares
    // is the block's ([stmt.label]).
    CXCursor statement = (*next.statements)[next.index - 1];
    for (unsigned depth = 0; depth < kMaxExpressionDepth && clang_getCursorKind(statement) == CXCursor_LabelStmt;
         ++depth) {
        const std::vector<CXCursor> labelled = children_of(statement);
        if (labelled.size() != 1) {
            return refusal();
        }
        statement = labelled.front();
    }
    if (clang_getCursorKind(statement) != CXCursor_DeclStmt ||
        std::ranges::none_of(children_of(statement),
                             [&](CXCursor declared) { return clang_equalCursors(declared, declaration) != 0; })) {
        return refusal();
    }
    const bool known = std::ranges::any_of(destructions, [&](const Destruction& scheduled) {
        return clang_equalCursors(scheduled.declaration, declaration) != 0;
    });
    if (!known) {
        destructions.push_back(Destruction{declaration, destructor, next.statements, name});
    }
    return std::nullopt;
}

// A local whose destructor has yet to run on this path, if there is one: the
// latest declared.
std::optional<std::string> BodyLowering::alive_destroyed(const Locals& locals) const {
    std::optional<std::size_t> latest;
    const Destruction* found = nullptr;
    for (const Destruction& scheduled : destructions) {
        const std::optional<std::size_t> entry = live_entry(locals, scheduled.declaration);
        if (entry.has_value() && (!latest.has_value() || *entry > *latest)) {
            latest = entry;
            found = &scheduled;
        }
    }
    return found == nullptr ? std::nullopt : std::optional<std::string>{found->name};
}

namespace {

// A site at `cursor` itself that may end by an exception: a call of a
// function not declared not to throw, a `new`, which may throw
// std::bad_alloc, a `dynamic_cast` to a reference, which may throw
// std::bad_cast, a `typeid`, which may throw std::bad_typeid, and, where
// `throws` is set, a `throw`. A call of what the projector declared is none.
std::optional<Function::ExposedCall> throwing_site(CXCursor cursor, const std::string& prefix, bool throws) {
    const CXCursorKind kind = clang_getCursorKind(cursor);
    const source::SourceLocation at = presumed_location(clang_getCursorLocation(cursor));
    if (kind == CXCursor_CXXThrowExpr && throws) {
        return Function::ExposedCall{std::string(), std::string(), std::string(), at,
                                     std::string(BodyLowering::kThrowSite)};
    }
    if (kind == CXCursor_CXXNewExpr) {
        return Function::ExposedCall{std::string(), "operator new", std::string(), at};
    }
    if (kind == CXCursor_CXXDynamicCastExpr &&
        (clang_getCursorType(cursor).kind == CXType_LValueReference ||
         clang_getCursorType(cursor).kind == CXType_RValueReference ||
         clang_getCanonicalType(clang_getCursorType(cursor)).kind == CXType_Record)) {
        return Function::ExposedCall{std::string(), "dynamic_cast", std::string(), at};
    }
    if (kind == CXCursor_CXXTypeidExpr) {
        return Function::ExposedCall{std::string(), "typeid", std::string(), at};
    }
    if (kind != CXCursor_CallExpr) {
        return std::nullopt;
    }
    const CXCursor callee = clang_getCursorReferenced(cursor);
    const bool named = clang_Cursor_isNull(callee) == 0;
    const std::string spelling = named ? take(clang_getCursorSpelling(callee)) : std::string();
    if ((named && declared_non_throwing(callee)) || (!prefix.empty() && spelling.starts_with(prefix))) {
        return std::nullopt;
    }
    return Function::ExposedCall{named ? take(clang_getCursorUSR(callee)) : std::string(),
                                 named ? qualified_name_of(callee) : std::string("a function a value designates"),
                                 std::string(), at};
}

// The class type an object of `type` is, through any array.
std::optional<CXType> record_type(CXType type) {
    CXType canonical = clang_getCanonicalType(type);
    for (unsigned depth = 0; canonical.kind == CXType_ConstantArray && depth < kMaxExpressionDepth; ++depth) {
        canonical = clang_getCanonicalType(clang_getArrayElementType(canonical));
    }
    return canonical.kind == CXType_Record ? std::optional<CXType>(canonical) : std::nullopt;
}

// The definition of the class an object of `type` is, through any array.
std::optional<CXCursor> class_of(CXType type) {
    const std::optional<CXType> record = record_type(type);
    if (!record.has_value()) {
        return std::nullopt;
    }
    const CXCursor declaration = clang_getTypeDeclaration(*record);
    const CXCursor definition = clang_getCursorDefinition(declaration);
    return clang_Cursor_isNull(definition) == 0 ? definition : declaration;
}

// The members and bases of class type `record`, as Clang instantiated them: a
// specialization of a class template shows no member cursor of its own.
std::vector<CXCursor> parts_of(CXType record) {
    std::vector<CXCursor> parts;
    const auto collect = [](CXCursor part, CXClientData data) {
        static_cast<std::vector<CXCursor>*>(data)->push_back(part);
        return CXVisit_Continue;
    };
    clang_Type_visitFields(record, collect, &parts);
    clang_visitCXXBaseClasses(record, collect, &parts);
    return parts;
}

// The constructors and the destructor class type `record` has, those C++
// declares for it and those it inherits included, as Clang instantiated them.
std::vector<CXCursor> special_members(CXType record) {
    std::vector<CXCursor> members;
    clang_visitCXXMethods(
        record,
        [](CXCursor method, CXClientData data) {
            const CXCursorKind kind = clang_getCursorKind(method);
            if (kind == CXCursor_Constructor || kind == CXCursor_Destructor) {
                static_cast<std::vector<CXCursor>*>(data)->push_back(method);
            }
            return CXVisit_Continue;
        },
        &members);
    return members;
}

// Whether class `record`, or the template it instantiates, declares a
// constructor template, which no specialization lists among its methods.
bool declares_constructor_template(CXCursor record) {
    const auto templated = [](CXCursor part) {
        return clang_getCursorKind(part) == CXCursor_FunctionTemplate &&
               clang_getTemplateCursorKind(part) == CXCursor_Constructor;
    };
    const CXCursor pattern = clang_getSpecializedCursorTemplate(record);
    return std::ranges::any_of(children_of(record), templated) ||
           (clang_Cursor_isNull(pattern) == 0 && std::ranges::any_of(children_of(pattern), templated));
}

// Whether destroying an object of `type` may end by an exception: its class's
// destructor, as Clang resolved its specification, lets it throw, or one C++
// supplies, whose specification is not yet resolved, or none is declared, and
// a member's or a base's destruction may throw ([except.spec]). A destructor
// the program provides whose specification is not resolved may throw.
bool destruction_may_throw(CXType type, unsigned depth) {
    const std::optional<CXType> record = record_type(type);
    if (!record.has_value()) {
        return false;
    }
    if (depth > kMaxExpressionDepth) {
        return true;
    }
    for (const CXCursor member : special_members(*record)) {
        if (clang_getCursorKind(member) != CXCursor_Destructor) {
            continue;
        }
        const int specification = clang_getCursorExceptionSpecificationType(member);
        if (specification == CXCursor_ExceptionSpecificationKind_BasicNoexcept ||
            specification == CXCursor_ExceptionSpecificationKind_DynamicNone ||
            specification == CXCursor_ExceptionSpecificationKind_NoThrow) {
            return false;
        }
        const bool unresolved = specification == CXCursor_ExceptionSpecificationKind_None ||
                                specification == CXCursor_ExceptionSpecificationKind_Unevaluated;
        if (!unresolved || clang_CXXMethod_isDefaulted(member) == 0) {
            return true;
        }
    }
    return std::ranges::any_of(
        parts_of(*record), [&](CXCursor part) { return destruction_may_throw(clang_getCursorType(part), depth + 1); });
}

// Whether an object of `type` is a scalar, or of a class whose construction,
// copy and destruction run only what C++ supplies for its members: it has no
// constructor or destructor the program provides, inherits none, declares no
// constructor template, and its members and bases are plain, so no code of the
// program's is hidden in an initialization Clang does not show. Its default
// member initializers are read where it is initialized. A closure's captures
// are its members, so a closure is plain only if each capture is.
bool plain_object(CXType type, unsigned depth) {
    const std::optional<CXType> record = record_type(type);
    const std::optional<CXCursor> definition = class_of(type);
    if (!record.has_value() || !definition.has_value()) {
        return true;
    }
    if (depth > kMaxExpressionDepth || declares_constructor_template(*definition)) {
        return false;
    }
    const auto provided = [](CXCursor member) {
        return clang_CXXMethod_isDefaulted(member) == 0;
    };
    return std::ranges::none_of(special_members(*record), provided) &&
           std::ranges::all_of(parts_of(*record),
                               [&](CXCursor part) { return plain_object(clang_getCursorType(part), depth + 1); });
}

// Whether a value of class type `type` converts to another type by a function
// of its class or a base's, or a template of one: a conversion a braced list
// applies to an element stands in no cursor Clang shows ([dcl.init.list]).
bool converts(CXType type, unsigned depth) {
    const CXType canonical = clang_getCanonicalType(type);
    const std::optional<CXCursor> definition = class_of(canonical);
    if (canonical.kind != CXType_Record || !definition.has_value()) {
        return false;
    }
    if (depth > kMaxExpressionDepth) {
        return true;
    }
    bool found = false;
    clang_visitCXXMethods(
        canonical,
        [](CXCursor method, CXClientData data) {
            if (clang_getCursorKind(method) != CXCursor_ConversionFunction) {
                return CXVisit_Continue;
            }
            *static_cast<bool*>(data) = true;
            return CXVisit_Break;
        },
        &found);
    const auto templated = [](CXCursor part) {
        return clang_getCursorKind(part) == CXCursor_FunctionTemplate &&
               clang_getTemplateCursorKind(part) == CXCursor_ConversionFunction;
    };
    const CXCursor pattern = clang_getSpecializedCursorTemplate(*definition);
    found = found || std::ranges::any_of(children_of(*definition), templated) ||
            (clang_Cursor_isNull(pattern) == 0 && std::ranges::any_of(children_of(pattern), templated));
    return found || std::ranges::any_of(parts_of(canonical), [&](CXCursor part) {
               return clang_getCursorKind(part) == CXCursor_CXXBaseSpecifier &&
                      converts(clang_getCursorType(part), depth + 1);
           });
}

// Whether `reference` names a variable of thread storage duration declared
// outside any function, whose initialization runs where a thread first uses
// it and, as Clang compiles it, may end that use by an exception: one whose
// initialization is dynamic, or that this unit does not show, as for a
// specialization of a variable template or a variable another unit defines.
// A scalar initialized by a literal or by nothing is not.
bool initialized_on_use(CXCursor reference) {
    const CXCursor variable = clang_getCursorReferenced(reference);
    if (clang_Cursor_isNull(variable) != 0 || clang_getCursorTLSKind(variable) == CXTLS_None) {
        return false;
    }
    const CXCursorKind scope = clang_getCursorKind(clang_getCursorSemanticParent(variable));
    if (scope == CXCursor_FunctionDecl || scope == CXCursor_CXXMethod || scope == CXCursor_Constructor ||
        scope == CXCursor_Destructor || scope == CXCursor_ConversionFunction || scope == CXCursor_FunctionTemplate) {
        return false;
    }
    if (clang_getCursorKind(variable) != CXCursor_VarDecl || record_type(clang_getCursorType(variable)).has_value()) {
        return true;
    }
    const CXCursor definition = clang_getCursorDefinition(variable);
    if (clang_Cursor_isNull(definition) != 0 || clang_getCursorKind(definition) != CXCursor_VarDecl) {
        return true;
    }
    CXCursor initializer = clang_Cursor_getVarDeclInitializer(definition);
    if (clang_Cursor_isNull(initializer) != 0) {
        return false;
    }
    for (unsigned depth = 0; depth < kMaxExpressionDepth && clang_Cursor_isNull(initializer) == 0 &&
                             clang_getCursorKind(initializer) == CXCursor_UnexposedExpr;
         ++depth) {
        const std::vector<CXCursor> inner = children_of(initializer);
        initializer = inner.size() == 1 ? inner.front() : clang_getNullCursor();
    }
    const CXCursorKind kind = clang_getCursorKind(initializer);
    return clang_Cursor_isNull(initializer) != 0 ||
           (kind != CXCursor_IntegerLiteral && kind != CXCursor_FloatingLiteral && kind != CXCursor_CharacterLiteral &&
            kind != CXCursor_CXXBoolLiteralExpr && kind != CXCursor_CXXNullPtrLiteralExpr);
}

// The default member initializers initializing an object of `type` may run,
// its members' and its bases' included, where Clang supplies them.
void member_initializers(CXType type, std::vector<CXCursor>& found, unsigned depth) {
    const std::optional<CXType> record = record_type(type);
    if (!record.has_value() || depth > kMaxExpressionDepth) {
        return;
    }
    for (const CXCursor part : parts_of(*record)) {
        if (clang_getCursorKind(part) == CXCursor_FieldDecl) {
            for (const CXCursor initializer : children_of(part)) {
                if (clang_isExpression(clang_getCursorKind(initializer)) != 0) {
                    found.push_back(initializer);
                }
            }
        }
        member_initializers(clang_getCursorType(part), found, depth + 1);
    }
}

// The statements and expressions unsafe code may hold that this
// implementation reads: each is either unable to raise an exception of its
// own or a site `throwing_site` names, and what it holds is read in turn.
// Anything else may run what Clang does not show, an iterator's increment, a
// tuple's `get`, a capture's copy, a destruction a `delete` runs, so it is a
// site of its own (SPEC.md EXCEPT-001: exception freedom is never assumed).
bool read_construct(CXCursorKind kind) {
    switch (kind) {
        case CXCursor_CompoundStmt:
        case CXCursor_IfStmt:
        case CXCursor_WhileStmt:
        case CXCursor_DoStmt:
        case CXCursor_ForStmt:
        case CXCursor_NullStmt:
        case CXCursor_DeclStmt:
        case CXCursor_ReturnStmt:
        case CXCursor_BreakStmt:
        case CXCursor_ContinueStmt:
        case CXCursor_GotoStmt:
        case CXCursor_LabelStmt:
        case CXCursor_SwitchStmt:
        case CXCursor_CaseStmt:
        case CXCursor_DefaultStmt:
        case CXCursor_StaticAssert:
        case CXCursor_TypedefDecl:
        case CXCursor_TypeAliasDecl:
        case CXCursor_UsingDeclaration:
        case CXCursor_UsingDirective:
        case CXCursor_NamespaceAlias:
        case CXCursor_IntegerLiteral:
        case CXCursor_FloatingLiteral:
        case CXCursor_CharacterLiteral:
        case CXCursor_StringLiteral:
        case CXCursor_CXXBoolLiteralExpr:
        case CXCursor_CXXNullPtrLiteralExpr:
        case CXCursor_DeclRefExpr:
        case CXCursor_MemberRefExpr:
        case CXCursor_ParenExpr:
        case CXCursor_UnaryOperator:
        case CXCursor_BinaryOperator:
        case CXCursor_CompoundAssignOperator:
        case CXCursor_ConditionalOperator:
        case CXCursor_ArraySubscriptExpr:
        case CXCursor_CStyleCastExpr:
        case CXCursor_CXXStaticCastExpr:
        case CXCursor_CXXConstCastExpr:
        case CXCursor_CXXReinterpretCastExpr:
        case CXCursor_CXXFunctionalCastExpr:
        case CXCursor_UnexposedExpr:
        case CXCursor_UnaryExpr:
        case CXCursor_CXXThisExpr:
        case CXCursor_InitListExpr:
        case CXCursor_CallExpr:
        case CXCursor_VarDecl:
        case CXCursor_CXXThrowExpr:
        case CXCursor_CXXNewExpr:
        case CXCursor_CXXTypeidExpr:
        case CXCursor_CXXDynamicCastExpr:
            return true;
        default:
            return clang_isReference(kind) != 0 || clang_isAttribute(kind) != 0;
    }
}

// Names what the author wrote at a construct `read_construct` does not read.
std::string construct_named(CXCursorKind kind) {
    switch (kind) {
        case CXCursor_CXXForRangeStmt:
            return "a range-based 'for'";
        case CXCursor_LambdaExpr:
            return "a lambda expression";
        case CXCursor_CXXDeleteExpr:
            return "a 'delete'";
        case CXCursor_CXXTryStmt:
            return "a 'try' block";
        case CXCursor_UnexposedDecl:
            return "a structured binding";
        default:
            return "a construct this implementation does not read";
    }
}

// Whether `cursor` is a `delete` of a scalar, which runs only a deallocation
// function, one declared not to throw ([basic.stc.dynamic.deallocation]).
bool deletes_scalar(CXCursor cursor) {
    const std::vector<CXCursor> operand = children_of(cursor);
    return clang_getCursorKind(cursor) == CXCursor_CXXDeleteExpr && operand.size() == 1 &&
           !class_of(clang_getPointeeType(clang_getCursorType(operand.front()))).has_value();
}

struct ThrowScan {
    const BodyLowering* lowering;
    bool throws;
    bool closed;
    std::vector<Function::ExposedCall>* sites;
    unsigned depth;
};

} // namespace

// Every site in `root` that may end it by an exception, and what Clang runs
// there that no cursor of it shows: each override a virtual call may run, a
// default argument of a call, a default member initializer of an object it
// initializes, and the destruction of an object or a temporary it makes
// whose destruction may throw (SPEC.md EXCEPT-001). An unsafe block is read
// `closed`: what it holds that `read_construct` does not read is a site, and
// so is the initialization of an object that is not plain.
void BodyLowering::throwing_sites(CXCursor root, bool throws, bool closed, std::vector<Function::ExposedCall>& sites,
                                  unsigned depth) const {
    if (depth > kMaxExpressionDepth) {
        sites.push_back(Function::ExposedCall{std::string(), std::string(), std::string(),
                                              presumed_location(clang_getCursorLocation(root)),
                                              "code nested too deeply to read"});
        return;
    }
    ThrowScan scan{this, throws, closed, &sites, depth};
    const auto visit = [](CXCursor cursor, CXCursor, CXClientData data) {
        const auto& found = *static_cast<ThrowScan*>(data);
        return found.lowering->throwing_at(cursor, found.throws, found.closed, *found.sites, found.depth);
    };
    if (visit(root, clang_getNullCursor(), &scan) == CXChildVisit_Recurse) {
        clang_visitChildren(root, visit, &scan);
    }
}

CXChildVisitResult BodyLowering::throwing_at(CXCursor cursor, bool throws, bool closed,
                                             std::vector<Function::ExposedCall>& sites, unsigned depth) const {
    const CXCursorKind kind = clang_getCursorKind(cursor);
    const source::SourceLocation at = presumed_location(clang_getCursorLocation(cursor));
    if (!closed && unsafe_marker_of(cursor, invariant_prefix).has_value()) {
        throwing_sites(cursor, throws, true, sites, depth + 1);
        return CXChildVisit_Continue;
    }
    if (closed && !read_construct(kind) && !deletes_scalar(cursor)) {
        sites.push_back(Function::ExposedCall{std::string(), std::string(), std::string(), at, construct_named(kind)});
        return CXChildVisit_Continue;
    }
    if (const std::optional<CXCursor> converting = class_of(clang_getCursorType(cursor));
        closed && clang_isExpression(kind) != 0 && converting.has_value() && converts(clang_getCursorType(cursor), 0)) {
        sites.push_back(Function::ExposedCall{std::string(), std::string(), std::string(), at,
                                              "a conversion a braced list may apply to a value of class '" +
                                                  qualified_name_of(*converting) + "'"});
        return CXChildVisit_Continue;
    }
    if (closed && (kind == CXCursor_DeclRefExpr || kind == CXCursor_MemberRefExpr) && initialized_on_use(cursor)) {
        sites.push_back(Function::ExposedCall{std::string(), std::string(), std::string(), at,
                                              "the initialization of the 'thread_local' '" +
                                                  take(clang_getCursorSpelling(cursor)) + "' on its first use"});
        return CXChildVisit_Continue;
    }
    std::optional<Function::ExposedCall> site = throwing_site(cursor, invariant_prefix, throws);
    const CXCursor callee = kind == CXCursor_CallExpr ? clang_getCursorReferenced(cursor) : clang_getNullCursor();
    // A call dispatched on the object's dynamic type may run any override; one
    // of a function declared not to throw runs only overrides declared so.
    if (site.has_value() && clang_getCursorKind(callee) == CXCursor_CXXMethod &&
        clang_CXXMethod_isVirtual(callee) != 0) {
        const auto targets = dispatch_of(cursor, callee, signature);
        if (!targets.has_value()) {
            sites.push_back(Function::ExposedCall{std::string(), site->callee, std::string(), at});
        } else {
            for (const std::string& target : *targets) {
                sites.push_back(Function::ExposedCall{target, site->callee, std::string(), at});
            }
        }
    }
    if (site.has_value()) {
        sites.push_back(std::move(*site));
    }
    // A default argument is evaluated where the call stands, whatever the
    // callee is declared to throw.
    if (clang_Cursor_isNull(callee) == 0) {
        for (const CXCursor parameter : parameters_of(callee)) {
            for (const CXCursor part : children_of(parameter)) {
                if (clang_isExpression(clang_getCursorKind(part)) != 0) {
                    throwing_sites(part, throws, closed, sites, depth + 1);
                }
            }
        }
    }
    const CXType type = clang_getCursorType(cursor);
    const bool object =
        kind == CXCursor_VarDecl
            ? type.kind != CXType_LValueReference && type.kind != CXType_RValueReference
            : clang_isExpression(kind) != 0 && kind != CXCursor_DeclRefExpr && kind != CXCursor_MemberRefExpr;
    const std::optional<CXCursor> record = object ? class_of(type) : std::nullopt;
    if (!record.has_value()) {
        return CXChildVisit_Recurse;
    }
    const bool initializes = kind == CXCursor_VarDecl || kind == CXCursor_InitListExpr ||
                             clang_getCursorKind(callee) == CXCursor_Constructor;
    if (initializes && closed && !plain_object(type, 0)) {
        sites.push_back(Function::ExposedCall{
            std::string(), std::string(), std::string(), at,
            closure_record(*record) ? std::string("the initialization of a lambda's closure")
                                    : "the initialization of an object of class '" + qualified_name_of(*record) + "'"});
    }
    if (initializes) {
        std::vector<CXCursor> initializers;
        member_initializers(type, initializers, 0);
        for (const CXCursor initializer : initializers) {
            throwing_sites(initializer, throws, closed, sites, depth + 1);
        }
    }
    if (destruction_may_throw(type, 0)) {
        sites.push_back(Function::ExposedCall{
            std::string(), qualified_name_of(*record) + "::~" + take(clang_getCursorSpelling(*record)), std::string(),
            at});
    }
    return CXChildVisit_Recurse;
}

// Records each site `throwing_sites` finds in `statement` but a `throw`, while
// a local whose destructor this body runs is alive or a `try` block is open:
// elaboration refuses any of them not shown not to end by an exception, which
// would run that destructor where nothing is shown of what it is handed, or
// enter a handler from a state nothing lowered (TRUST.md TCB-EXCEPT-003). A
// site lowered with an exceptional continuation is taken back (`uncovered`).
void BodyLowering::expose_calls(CXCursor statement, const Continuation& next, const Locals& locals) {
    const std::optional<std::string> alive = alive_destroyed(locals);
    const TryFrame* tried = catching(&next);
    if (!alive.has_value() && tried == nullptr) {
        return;
    }
    std::vector<Function::ExposedCall> found;
    throwing_sites(statement, false, false, found, 0);
    for (Function::ExposedCall& call : found) {
        call.local = alive.value_or(std::string());
        if (tried != nullptr) {
            call.try_line = presumed_location(clang_getCursorLocation(tried->statement)).line;
        }
        const bool repeated = std::ranges::any_of(exposed_calls, [&](const Function::ExposedCall& known) {
            return known.callee_usr == call.callee_usr && known.callee == call.callee &&
                   known.construct == call.construct && known.location == call.location;
        });
        if (!repeated) {
            exposed_calls.push_back(std::move(call));
        }
    }
}

// What may end one of `blocks`, unsafe blocks of this body, by an exception:
// each site `throwing_sites` finds in them, read closed, a `throw` included
// (SPEC.md EXCEPT-001). Asked what may leave the function, none for one
// declared not to throw, a destructor without a specification that lets it
// throw among them: an exception reaching its end ends the program through
// std::terminate and leaves it to no caller (SPEC.md EXCEPT-002).
std::vector<Function::ExposedCall> BodyLowering::unsafe_throwing(const std::vector<CXCursor>& blocks,
                                                                 bool leaving) const {
    const int specification = clang_getCursorExceptionSpecificationType(function);
    const bool terminates =
        declared_non_throwing(function) || (clang_getCursorKind(function) == CXCursor_Destructor &&
                                            specification != CXCursor_ExceptionSpecificationKind_ComputedNoexcept &&
                                            specification != CXCursor_ExceptionSpecificationKind_Dynamic &&
                                            specification != CXCursor_ExceptionSpecificationKind_MSAny);
    if (leaving && terminates) {
        return {};
    }
    std::vector<Function::ExposedCall> sites;
    for (const CXCursor block : blocks) {
        throwing_sites(block, true, true, sites, 0);
    }
    return sites;
}

// Every site of the definition `root` that may end it by an exception
// (Function::throwing_sites): each one `throwing_sites` finds, a `throw` and a
// standard-library operation included, but none in an unsafe block, which
// `unsafe_throwing` reads, in a declaration the projector made, which never
// runs, in an operand C++ does not evaluate, or in a parameter's default
// argument, which the caller evaluates (SPEC.md EXCEPT-001, EXCEPTCONCUR-002).
std::vector<Function::ExposedCall> BodyLowering::body_throwing_sites(CXCursor root) const {
    struct Scan {
        const BodyLowering* lowering;
        std::vector<Function::ExposedCall> sites;
    };
    Scan scan{this, {}};
    const auto visit = [](CXCursor cursor, CXCursor, CXClientData data) {
        auto& found = *static_cast<Scan*>(data);
        const std::string& prefix = found.lowering->invariant_prefix;
        const CXCursorKind kind = clang_getCursorKind(cursor);
        if (unsafe_marker_of(cursor, prefix).has_value() || kind == CXCursor_UnaryExpr || kind == CXCursor_ParmDecl ||
            (kind == CXCursor_VarDecl && !prefix.empty() &&
             take(clang_getCursorSpelling(cursor)).starts_with(prefix))) {
            return CXChildVisit_Continue;
        }
        return found.lowering->throwing_at(cursor, true, false, found.sites, 0);
    };
    clang_visitChildren(root, visit, &scan);
    return std::move(scan.sites);
}

// What `then` lowers, after the destructor of every local alive here whose
// scope `to` is outside has run, the latest declared first. `to` is null where
// the function returns: every local is then out of scope.
std::optional<Expr> BodyLowering::leave_scopes(const Continuation* to, const Locals& locals, CXCursor at,
                                               const Branch& then) {
    if (destructions.empty()) {
        return then(locals);
    }
    const std::vector<const std::vector<CXCursor>*> open = open_scopes(to);
    std::vector<std::pair<std::size_t, const Destruction*>> ending;
    for (const Destruction& scheduled : destructions) {
        if (std::ranges::contains(open, scheduled.scope)) {
            continue;
        }
        if (const std::optional<std::size_t> entry = live_entry(locals, scheduled.declaration)) {
            ending.emplace_back(*entry, &scheduled);
        }
    }
    if (ending.empty()) {
        return then(locals);
    }
    std::ranges::sort(ending, [](const auto& lhs, const auto& rhs) { return lhs.first > rhs.first; });
    std::vector<const Destruction*> leaving;
    leaving.reserve(ending.size());
    for (const auto& [entry, scheduled] : ending) {
        leaving.push_back(scheduled);
    }
    return destroy_each(leaving, 0, locals, at, then);
}

// The destructor of `leaving[index]` run on its object, then those after it,
// then `then`.
std::optional<Expr> BodyLowering::destroy_each(const std::vector<const Destruction*>& leaving, std::size_t index,
                                               const Locals& locals, CXCursor at, const Branch& then) {
    if (index == leaving.size()) {
        return then(locals);
    }
    const Destruction& ending = *leaving[index];
    const CXCursor where = clang_Cursor_isNull(at) != 0 ? ending.declaration : at;
    const std::expected<Receiver, std::string> receiver = receiver_of(ending.destructor, refinements);
    if (!receiver) {
        return reject("the destructor of local '" + ending.name + "' is run on an object this implementation does " +
                      "not model: " + receiver.error() + " (SPEC.md CLASS-005)");
    }
    Call call;
    call.callee_usr = take(clang_getCursorUSR(ending.destructor));
    call.callee_name = qualified_name_of(ending.destructor);
    for (const ReceiverLeaf& leaf : receiver->leaves) {
        const std::optional<std::size_t> entry = find_local(locals, ending.declaration, leaf.path);
        if (!entry.has_value() || locals[*entry].destroyed) {
            return reject("the destructor of local '" + ending.name + "' is handed '" + leaf.spelling +
                          "', which this body does not track where the local's lifetime ends");
        }
        Expr read = read_place(locals, *entry, where);
        if (auto* checked = std::get_if<InitializedRead>(&read.node)) {
            checked->site = InitializedRead::Site::Destroyed;
        }
        call.arguments.push_back(std::move(read));
    }
    Locals after = locals;
    for (Local& entry : after) {
        if (clang_equalCursors(entry.declaration, ending.declaration) != 0) {
            entry.destroyed = true;
        }
    }
    std::optional<Expr> rest = destroy_each(leaving, index + 1, after, at, then);
    if (!rest) {
        return std::nullopt;
    }
    Expr value;
    value.type = convert_type(clang_getCursorResultType(ending.destructor));
    value.location = presumed_location(clang_getCursorLocation(where));
    value.node = std::move(call);
    return bind(next_version++, anonymous_place("the destruction of '" + ending.name + "'"), std::move(value),
                std::move(*rest), where);
}

// A normal return of `value`: the value is computed first, then every local
// still alive is destroyed, then the function returns (C++ [stmt.return],
// SPEC.md STMT-008).
std::optional<Expr> BodyLowering::returning(Expr value, const Locals& locals, CXCursor at) {
    Paused paused;
    observe(nullptr, locals, paused);
    if (!alive_destroyed(locals).has_value()) {
        return completed(std::move(value), locals, at);
    }
    if (value.type.kind == TypeKind::Void) {
        return leave_scopes(nullptr, locals, at,
                            [&](const Locals& state) -> std::optional<Expr> { return completed(value, state, at); });
    }
    const std::uint32_t version = next_version++;
    Expr read;
    read.type = value.type;
    read.location = value.location;
    read.node = PlaceRef{version, anonymous_place("return value")};
    std::optional<Expr> body = leave_scopes(
        nullptr, locals, at, [&](const Locals& state) -> std::optional<Expr> { return completed(read, state, at); });
    if (!body) {
        return std::nullopt;
    }
    return bind(version, anonymous_place("return value"), std::move(value), std::move(*body), at);
}

} // namespace cppl::clangbridge::detail

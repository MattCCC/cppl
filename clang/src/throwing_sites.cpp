#include "call_objects.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/location.hpp"
#include "dispatch.hpp"
#include "lowering.hpp"
#include "noexcept_bodies.hpp"
#include "places.hpp"
#include "signature.hpp"
#include "types.hpp"
#include "unsafe.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <expected>
#include <iterator>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::take;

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

// Whether an exception leaving `function`, whose body is lowered, is taken to
// end the program: one declared not to throw, a computed specification taken
// to be so.
bool ends_the_program(CXCursor function) {
    return declared_non_throwing(function) || clang_getCursorExceptionSpecificationType(function) ==
                                                  CXCursor_ExceptionSpecificationKind_ComputedNoexcept;
}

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
    return std::ranges::any_of(bridge::class_members(record), templated);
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
// a local whose destructor this body runs is alive, a `try` block is open or
// the object under construction holds parts it destroys:
// elaboration refuses any of them not shown not to end by an exception, which
// would run that destructor where nothing is shown of what it is handed, or
// enter a handler from a state nothing lowered (TRUST.md TCB-EXCEPT-003). A
// site lowered with an exceptional continuation is taken back (`uncovered`).
void BodyLowering::expose_calls(CXCursor statement, const Continuation& next, const Locals& locals) {
    const std::optional<std::string> alive = alive_destroyed(locals);
    const TryFrame* tried = catching(&next);
    const bool object = unwinds_object();
    if (!alive.has_value() && tried == nullptr && !object) {
        return;
    }
    std::vector<Function::ExposedCall> found;
    throwing_sites(statement, false, false, found, 0);
    for (Function::ExposedCall& call : found) {
        call.local = alive.value_or(std::string());
        if (tried != nullptr) {
            call.try_line = presumed_location(clang_getCursorLocation(tried->statement)).line;
        } else if (object && !alive.has_value()) {
            call.initialized = "a base or a member of the object it constructs";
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

// Every site of the initializer of `step`, a `throw` included, that may end it
// by an exception. A constructor call no expression makes is one where the
// subobject is declared, unless the constructor is declared not to throw, and
// its default arguments are evaluated there too; what the constructor itself
// runs is read from its own definition.
std::vector<Function::ExposedCall> BodyLowering::initializer_sites(const ConstructionStep& step) const {
    std::vector<Function::ExposedCall> sites;
    const CXCursor evaluated = step.subobject_call ? step.subobject_call->construction : step.written;
    if (clang_Cursor_isNull(evaluated) == 0) {
        throwing_sites(evaluated, true, false, sites, 0);
        return sites;
    }
    if (!step.subobject_call) {
        return sites;
    }
    const CXCursor constructor = step.subobject_call->constructor;
    if (!declared_non_throwing(constructor)) {
        sites.push_back(Function::ExposedCall{take(clang_getCursorUSR(constructor)), qualified_name_of(constructor),
                                              std::string(), presumed_location(clang_getCursorLocation(step.at))});
    }
    for (const CXCursor parameter : parameters_of(constructor)) {
        for (const CXCursor part : children_of(parameter)) {
            if (clang_isExpression(clang_getCursorKind(part)) != 0) {
                throwing_sites(part, true, false, sites, 1);
            }
        }
    }
    return sites;
}

// The sites of the initializers `plan` runs that the constructor's definition
// does not show: a default member initializer stands in the class, and a
// default constructor C++ calls stands nowhere.
std::vector<Function::ExposedCall> BodyLowering::unwritten_sites(const ConstructionPlan& plan) const {
    std::vector<Function::ExposedCall> sites;
    for (const ConstructionStep& step : plan.steps) {
        if (clang_getCursorKind(step.at) == CXCursor_FieldDecl ||
            (step.subobject_call && clang_Cursor_isNull(step.subobject_call->construction) != 0)) {
            std::ranges::move(initializer_sites(step), std::back_inserter(sites));
        }
    }
    return sites;
}

// The sites of the initializers of `plan` that may end the construction by an
// exception no continuation lowers: one leaving where a base or a member
// already constructed has a destructor of the program's, which C++ then runs
// ([except.ctor]), and, where the constructor is declared not to throw, any,
// which would end the program (SPEC.md CLASS-004, CLASS-005,
// DEFINEDBEHAVIOR-026).
std::vector<Function::ExposedCall> BodyLowering::construction_sites(const ConstructionPlan& plan) const {
    const bool terminates = ends_the_program(function);
    std::vector<Function::ExposedCall> exposed;
    for (const ConstructionStep& step : plan.steps) {
        if (!step.unwinds && !terminates) {
            continue;
        }
        std::vector<Function::ExposedCall> found = initializer_sites(step);
        for (Function::ExposedCall& site : found) {
            if (step.unwinds) {
                site.initialized = "an earlier base or member of the object it constructs";
            }
            exposed.push_back(std::move(site));
        }
    }
    return exposed;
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
// runs, in an operand C++ does not evaluate, in a parameter's default argument,
// which the caller evaluates, or where a `catch (...)` around it catches each
// exception (SPEC.md EXCEPT-001, EXCEPTCONCUR-002).
std::vector<Function::ExposedCall> BodyLowering::body_throwing_sites(CXCursor root) const {
    struct Scan {
        const BodyLowering* lowering;
        std::vector<Function::ExposedCall> sites;

        static CXChildVisitResult visit(CXCursor cursor, CXCursor, CXClientData data) {
            auto& found = *static_cast<Scan*>(data);
            const std::string& prefix = found.lowering->invariant_prefix;
            const CXCursorKind kind = clang_getCursorKind(cursor);
            if (unsafe_marker_of(cursor, prefix).has_value() || kind == CXCursor_UnaryExpr ||
                kind == CXCursor_ParmDecl ||
                (kind == CXCursor_VarDecl && !prefix.empty() &&
                 take(clang_getCursorSpelling(cursor)).starts_with(prefix))) {
                return CXChildVisit_Continue;
            }
            if (scan_caught(cursor, visit, data)) {
                return CXChildVisit_Continue;
            }
            return found.lowering->throwing_at(cursor, true, false, found.sites, 0);
        }
    };
    Scan scan{this, {}};
    clang_visitChildren(root, Scan::visit, &scan);
    return std::move(scan.sites);
}

// The sites of the definition `root` of a function declared not to throw, any
// of which would end the program by an exception reaching the function's end:
// elaboration refuses each not shown not to end by one, so such a function
// calls a verified one only where the callee's own body shows that no
// exception leaves it (SPEC.md DEFINEDBEHAVIOR-026, EXCEPTCONCUR-002).
std::vector<Function::ExposedCall> BodyLowering::terminating_sites(CXCursor root) const {
    return ends_the_program(function) ? body_throwing_sites(root) : std::vector<Function::ExposedCall>{};
}

} // namespace cppl::clangbridge::detail

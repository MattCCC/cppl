#include "cppl/clang/ast.hpp"
#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "places.hpp"
#include "resource_lowering.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

// Dynamic storage of the resource program, and the exits by an exception it
// adds (SPEC.md MEM-056).
//
// An object `new` makes is a region of dynamic storage, released by the
// scalar `delete` form, that no scope of the function ends. Its acquisition
// precedes the initializer's evaluation in every language mode the profile
// reads (C++17 [expr.new]); its exceptional edge, where the allocation
// function throws `std::bad_alloc`, leads through the cleanup of every
// automatic object live there to `Unwind`, or to `Terminate` in a function
// declared not to throw. A non-throwing allocation's resources are guarded by
// the pointer it sets, and its object begins where a test of that pointer
// opens them (resource_null_tests.cpp). A `delete` ends and releases what its
// pointer designates, whatever that is; the certificate checker, not the
// lowering, decides whether that is defined (MEM-011 to MEM-013).
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::take;

namespace {

constexpr unsigned kMaxNesting = 256;

constexpr std::string_view kCorrespondence = "MEM-047";
constexpr std::string_view kDynamic = "MEM-056";

// The semantic identity of `std::nothrow` ([new.syn]).
constexpr std::string_view kNothrow = "c:@N@std@nothrow";

std::vector<CXCursor> operands_of(CXCursor expression) {
    std::vector<CXCursor> found;
    for (const CXCursor child : children_of(expression)) {
        if (clang_isExpression(clang_getCursorKind(child)) != 0) {
            found.push_back(child);
        }
    }
    return found;
}

ResourceRefusal refuse(CXCursor at, std::string message) {
    return resource_refusal(at, std::string(kDynamic), std::move(message));
}

kernel::Term one_leaf() {
    return kernel::Term::literal(kernel::kMathInteger, 1);
}

// The spellings of the tokens of `cursor`'s extent.
std::vector<std::string> tokens_of(CXCursor cursor) {
    CXTranslationUnit unit = clang_Cursor_getTranslationUnit(cursor);
    CXToken* tokens = nullptr;
    unsigned count = 0;
    clang_tokenize(unit, clang_getCursorExtent(cursor), &tokens, &count);
    std::vector<std::string> spelled;
    spelled.reserve(count);
    for (unsigned index = 0; index < count; ++index) {
        spelled.push_back(take(clang_getTokenSpelling(unit, tokens[index])));
    }
    if (tokens != nullptr) {
        clang_disposeTokens(unit, tokens, count);
    }
    return spelled;
}

// The token closing the bracket at `open`, counting every kind of bracket,
// or none where the tokens end first.
std::optional<std::size_t> closing(const std::vector<std::string>& tokens, std::size_t open) {
    std::size_t depth = 0;
    for (std::size_t index = open; index < tokens.size(); ++index) {
        const std::string& token = tokens[index];
        if (token == "(" || token == "[" || token == "{") {
            ++depth;
        } else if (token == ")" || token == "]" || token == "}") {
            if (depth == 0) {
                return std::nullopt;
            }
            if (--depth == 0) {
                return index;
            }
        }
    }
    return std::nullopt;
}

// What a new-expression's tokens say: a placement, how it is initialized,
// and whether it is a form MEM-056 refuses.
enum class Initializer : std::uint8_t { None, Parentheses, Braces };

struct NewSyntax {
    bool placement = false;
    Initializer initializer = Initializer::None;
    bool empty = true; // the initializer holds no token
};

std::expected<NewSyntax, ResourceRefusal> new_syntax(CXCursor expression) {
    const std::vector<std::string> tokens = tokens_of(expression);
    std::size_t at = 0;
    if (at < tokens.size() && tokens[at] == "::") {
        ++at;
    }
    if (at >= tokens.size() || tokens[at] != "new") {
        return std::unexpected(
            resource_refusal(expression, std::string(kCorrespondence), "the tokens of this 'new' could not be read"));
    }
    ++at;
    NewSyntax syntax;
    if (at < tokens.size() && tokens[at] == "(") {
        const std::optional<std::size_t> close = closing(tokens, at);
        if (!close.has_value()) {
            return std::unexpected(resource_refusal(expression, std::string(kCorrespondence),
                                                    "the tokens of this 'new' could not be read"));
        }
        // After a placement comes the type; after a parenthesized type-id,
        // nothing or an initializer.
        const std::size_t next = *close + 1;
        if (next >= tokens.size() || tokens[next] == "(" || tokens[next] == "{") {
            return std::unexpected(
                refuse(expression, "a 'new' of a parenthesized type-id is not modeled by the resource program"));
        }
        syntax.placement = true;
        at = next;
    }
    for (std::size_t index = at; index < tokens.size(); ++index) {
        const std::string& token = tokens[index];
        if (token == "[") {
            return std::unexpected(refuse(expression, "an array 'new[]' is not modeled by the resource program"));
        }
        if (token == "decltype" || token == "typeof" || token == "__typeof__" || token == "__typeof" ||
            token == "_Atomic" || token == "__attribute__" || token == "alignas") {
            return std::unexpected(refuse(expression, "a 'new' whose type is spelled with '" + token +
                                                          "' is not modeled by the resource program"));
        }
        if (token == "(" || token == "{") {
            const std::optional<std::size_t> close = closing(tokens, index);
            if (!close.has_value() || *close + 1 != tokens.size()) {
                return std::unexpected(resource_refusal(expression, std::string(kCorrespondence),
                                                        "the initializer of this 'new' could not be read"));
            }
            syntax.initializer = token == "(" ? Initializer::Parentheses : Initializer::Braces;
            syntax.empty = *close == index + 1;
            break;
        }
    }
    return syntax;
}

bool unqualified_void_pointer(CXType type) {
    const CXType canonical = clang_getCanonicalType(type);
    if (canonical.kind != CXType_Pointer) {
        return false;
    }
    const CXType pointee = clang_getPointeeType(canonical);
    return pointee.kind == CXType_Void && clang_isConstQualifiedType(pointee) == 0 &&
           clang_isVolatileQualifiedType(pointee) == 0 && clang_isRestrictQualifiedType(pointee) == 0;
}

// One of the four non-allocating placement forms, which the library defines
// inline in <new> and a program may not replace ([new.delete.placement]):
// `operator new(std::size_t, void*)`, `operator delete(void*, void*)` and
// their array forms. libstdc++ and libc++ define these and no other
// allocation or deallocation function in a header.
bool library_placement(CXCursor function, std::string_view name) {
    if (clang_getCursorKind(function) != CXCursor_FunctionDecl || clang_Cursor_getNumArguments(function) != 2 ||
        !unqualified_void_pointer(clang_getCursorType(clang_Cursor_getArgument(function, 1)))) {
        return false;
    }
    const CXType first = clang_getCanonicalType(clang_getCursorType(clang_Cursor_getArgument(function, 0)));
    if (name == "operator new" || name == "operator new[]") {
        return first.kind == CXType_ULong || first.kind == CXType_UInt || first.kind == CXType_ULongLong;
    }
    return (name == "operator delete" || name == "operator delete[]") &&
           unqualified_void_pointer(clang_getCursorType(clang_Cursor_getArgument(function, 0)));
}

// Whether the unit declares an allocation or a deallocation function of its
// own, or a definition of one that is not a library placement form stands
// in a header, wherever it is declared: at namespace scope, in a linkage
// specification, or as a friend in a class. The program models the
// library's ([new.delete]); one the unit declares may replace or overload
// it, and libclang does not say which a new-expression resolved to. A
// replacement defined in a system header is a definition the program
// supplies all the same, and an inline one is ill-formed, no diagnostic
// required ([replacement.functions]). A class's own allocation function is
// not one: a new-expression the lowering admits allocates a scalar, and the
// allocation and deallocation functions of a scalar are looked up in the
// global scope only ([expr.new], [expr.delete]).
bool declares_allocation(CXCursor any) {
    bool found = false;
    clang_visitChildren(
        clang_getTranslationUnitCursor(clang_Cursor_getTranslationUnit(any)),
        [](CXCursor item, CXCursor, CXClientData data) {
            const CXCursorKind kind = clang_getCursorKind(item);
            if (kind == CXCursor_LinkageSpec || kind == CXCursor_Namespace || kind == CXCursor_UnexposedDecl ||
                kind == CXCursor_ClassDecl || kind == CXCursor_StructDecl || kind == CXCursor_UnionDecl ||
                kind == CXCursor_ClassTemplate || kind == CXCursor_ClassTemplatePartialSpecialization ||
                kind == CXCursor_FriendDecl) {
                return CXChildVisit_Recurse;
            }
            if (kind != CXCursor_FunctionDecl && kind != CXCursor_FunctionTemplate) {
                return CXChildVisit_Continue;
            }
            const std::string name = take(clang_getCursorSpelling(item));
            if (!name.starts_with("operator new") && !name.starts_with("operator delete")) {
                return CXChildVisit_Continue;
            }
            if (clang_Location_isInSystemHeader(clang_getCursorLocation(item)) == 0 ||
                (clang_isCursorDefinition(item) != 0 && !library_placement(item, name))) {
                *static_cast<bool*>(data) = true;
                return CXChildVisit_Break;
            }
            return CXChildVisit_Continue;
        },
        &found);
    return found;
}

// Whether `definition` terminates where an exception would leave it: a
// function declared `noexcept` or `throw()` ([except.spec]). A computed or
// unknown specification is refused, since which one holds is not read here.
std::expected<bool, ResourceRefusal> terminates_on_exception(CXCursor definition, CXCursor at) {
    switch (clang_getCursorExceptionSpecificationType(definition)) {
        case CXCursor_ExceptionSpecificationKind_None:
            return false;
        case CXCursor_ExceptionSpecificationKind_BasicNoexcept:
        case CXCursor_ExceptionSpecificationKind_DynamicNone:
            return true;
        default:
            return std::unexpected(refuse(at, "an operation that may exit by an exception, in a function whose "
                                              "exception specification is computed or not known, is not modeled "
                                              "by the resource program"));
    }
}

// The parts of an admitted new-expression: whether it is `std::nothrow`'s,
// its initializer's one value, and the state it begins its object in.
struct NewForm {
    bool nothrow = false;
    std::optional<CXCursor> value;
    resource::ObjectState established = resource::ObjectState::Indeterminate;
};

// Whether a new-expression allocates an array, however its type is spelled
// ([expr.new]): a type it names, or the initializer Clang gives it, is of an
// array type, or its type is spelled in a way the lowering does not see
// through -- a template specialization, which may name an array type, or a
// builtin type transformation, a keyword beginning `__`. Clang gives such an
// array `new` the pointer type of a scalar one.
bool allocates_array(CXCursor expression) {
    for (const CXCursor child : children_of(expression)) {
        const CXCursorKind kind = clang_getCursorKind(child);
        if (kind == CXCursor_TemplateRef) {
            return true;
        }
        if (kind == CXCursor_TypeRef || clang_isExpression(kind) != 0) {
            const CXTypeKind type = clang_getCanonicalType(clang_getCursorType(child)).kind;
            if (type == CXType_ConstantArray || type == CXType_IncompleteArray || type == CXType_VariableArray ||
                type == CXType_DependentSizedArray) {
                return true;
            }
        }
    }
    CXTranslationUnit unit = clang_Cursor_getTranslationUnit(expression);
    CXToken* tokens = nullptr;
    unsigned count = 0;
    clang_tokenize(unit, clang_getCursorExtent(expression), &tokens, &count);
    bool transformed = false;
    for (unsigned index = 0; index < count && !transformed; ++index) {
        transformed = clang_getTokenKind(tokens[index]) == CXToken_Keyword &&
                      take(clang_getTokenSpelling(unit, tokens[index])).starts_with("__");
    }
    if (tokens != nullptr) {
        clang_disposeTokens(unit, tokens, count);
    }
    return transformed;
}

std::expected<NewForm, ResourceRefusal> new_form(CXCursor expression) {
    if (allocates_array(expression)) {
        return std::unexpected(refuse(expression, "a 'new' of an array type named with no '[' -- an alias, a "
                                                  "template specialization or a builtin type transformation -- is "
                                                  "not modeled by the resource program"));
    }
    auto syntax = new_syntax(expression);
    if (!syntax) {
        return std::unexpected(std::move(syntax.error()));
    }
    std::vector<CXCursor> parts = operands_of(expression);
    NewForm form;
    if (syntax->placement) {
        const CXCursor named = parts.empty() ? clang_getNullCursor() : parts.front();
        const CXCursor referenced = clang_getCursorReferenced(named);
        form.nothrow = !parts.empty() && clang_getCursorKind(named) == CXCursor_DeclRefExpr &&
                       take(clang_getCursorUSR(referenced)) == kNothrow &&
                       clang_Location_isInSystemHeader(clang_getCursorLocation(referenced)) != 0;
        if (!form.nothrow) {
            return std::unexpected(refuse(expression,
                                          "a placement 'new' other than 'new (std::nothrow)' is not modeled by the "
                                          "resource program"));
        }
        parts.erase(parts.begin());
    }
    const auto unresolved = [&] {
        return resource_refusal(expression, std::string(kCorrespondence),
                                "the initializer of this 'new' could not be resolved");
    };
    switch (syntax->initializer) {
        case Initializer::None:
            form.established = resource::ObjectState::Indeterminate;
            if (!parts.empty()) {
                return std::unexpected(unresolved());
            }
            return form;
        case Initializer::Parentheses:
            form.established = resource::ObjectState::Initialized;
            // `()` value-initializes: Clang states it by an operation of no
            // operand, which evaluates nothing (C++ [dcl.init]).
            if (syntax->empty) {
                if (parts.size() > 1 || (parts.size() == 1 && !operands_of(parts.front()).empty())) {
                    return std::unexpected(unresolved());
                }
                return form;
            }
            if (parts.size() != 1) {
                return std::unexpected(unresolved());
            }
            form.value = parts.front();
            return form;
        case Initializer::Braces: {
            form.established = resource::ObjectState::Initialized;
            if (parts.size() != 1 || clang_getCursorKind(parts.front()) != CXCursor_InitListExpr) {
                return std::unexpected(unresolved());
            }
            const std::vector<CXCursor> elements = operands_of(parts.front());
            if (elements.size() > 1) {
                return std::unexpected(unresolved());
            }
            if (!elements.empty()) {
                form.value = elements.front();
            }
            return form;
        }
    }
    return std::unexpected(unresolved());
}

// The scalar type a new-expression allocates, where MEM-056 admits it.
std::expected<kernel::IntType, ResourceRefusal> allocated_type(CXCursor expression) {
    const CXType type = clang_getCursorType(expression);
    const CXType allocated = clang_getPointeeType(clang_getCanonicalType(type));
    const std::string spelling = take(clang_getTypeSpelling(allocated));
    if (clang_getCanonicalType(type).kind != CXType_Pointer) {
        return std::unexpected(resource_refusal(expression, std::string(kCorrespondence),
                                                "the type this 'new' allocates could not be resolved"));
    }
    if (clang_isConstQualifiedType(allocated) != 0 || clang_isVolatileQualifiedType(allocated) != 0) {
        return std::unexpected(refuse(expression, "a 'new' of the cv-qualified type '" + spelling +
                                                      "' is not modeled by the resource program"));
    }
    const auto scalar = resource_scalar(allocated);
    if (!scalar) {
        return std::unexpected(
            refuse(expression, "a 'new' of " + scalar.error() + " is not modeled by the resource program"));
    }
    // The type as written: an alignment a typedef states is not its
    // canonical type's.
    const CXType written = clang_getPointeeType(type);
    if (clang_Type_getAlignOf(written) != clang_Type_getAlignOf(clang_getCanonicalType(written))) {
        return std::unexpected(refuse(expression, "a 'new' of the over-aligned type '" +
                                                      take(clang_getTypeSpelling(written)) +
                                                      "' is not modeled by the resource program"));
    }
    return *scalar;
}

} // namespace

std::optional<CXCursor> resource_allocation(CXCursor expression) {
    CXCursor inner = expression;
    for (unsigned depth = 0; depth < kMaxNesting; ++depth) {
        const CXCursorKind kind = clang_getCursorKind(inner);
        if (kind == CXCursor_CXXNewExpr) {
            return inner;
        }
        const std::vector<CXCursor> operands = operands_of(inner);
        if (operands.size() != 1) {
            return std::nullopt;
        }
        if (kind == CXCursor_UnexposedExpr) {
            // An implicit conversion of a pointer to a pointer to the same
            // type, qualifiers aside, which only adds them.
            const CXType to = clang_getCanonicalType(clang_getCursorType(inner));
            const CXType from = clang_getCanonicalType(clang_getCursorType(operands.front()));
            if (to.kind != CXType_Pointer || from.kind != CXType_Pointer ||
                clang_equalTypes(clang_getUnqualifiedType(clang_getCanonicalType(clang_getPointeeType(to))),
                                 clang_getUnqualifiedType(clang_getCanonicalType(clang_getPointeeType(from)))) == 0) {
                return std::nullopt;
            }
        } else if (kind != CXCursor_ParenExpr) {
            return std::nullopt;
        }
        inner = operands.front();
    }
    return std::nullopt;
}

ResourceRefusal resource_misplaced_new(CXCursor expression) {
    return refuse(expression, "a 'new' other than the whole initializer of a local pointer, or the whole right "
                              "operand of an assignment to one, is not modeled by the resource program");
}

// ---------------------------------------------------------------------------
// Exits by an exception.

ResourceLowering::Done ResourceLowering::exit_by_exception(std::vector<OpenEnd> ends, CXCursor at) {
    if (ends.empty()) {
        return {};
    }
    const auto terminates = terminates_on_exception(definition_, at);
    if (!terminates) {
        return std::unexpected(terminates.error());
    }
    const PathState kept = state_;
    std::vector<OpenEnd> normal = std::move(open_);
    open_ = std::move(ends);
    if (*terminates) {
        // An exception leaving a function declared not to throw calls
        // std::terminate ([except.spec], [except.terminate]).
        emit(resource::Terminate{}, at);
    } else {
        if (Done left = leave_scopes(0, at); !left) {
            return left;
        }
        leak_dynamic();
        emit(resource::Unwind{}, at);
        program_.contract.exceptional = resource::Outcome{};
    }
    open_ = std::move(normal);
    state_ = kept;
    return {};
}

// ---------------------------------------------------------------------------
// `new`.

// A new-expression into the local pointer `into`, of `type`: the storage is
// acquired, the initializer evaluated and the object begun, and `into` then
// designates it; the region is the result (MEM-056; C++ [expr.new]).
ResourceLowering::Lowered<resource::RegionVar> ResourceLowering::lower_new(CXCursor expression,
                                                                           resource::PointerVar into,
                                                                           const kernel::IntType& type, CXCursor at) {
    auto form = new_form(expression);
    if (!form) {
        return std::unexpected(std::move(form.error()));
    }
    const auto allocated = allocated_type(expression);
    if (!allocated) {
        return std::unexpected(allocated.error());
    }
    if (!(*allocated == type)) {
        return std::unexpected(resource_refusal(at, std::string(kCorrespondence),
                                                "the object 'new' makes here is not of the type the pointer "
                                                "points to"));
    }
    if (declares_allocation(expression)) {
        return std::unexpected(
            refuse(expression, "a 'new' in a unit that declares an allocation or deallocation function of its own "
                               "is not modeled by the resource program"));
    }
    const resource::RegionVar region{program_.regions++};
    Live made;
    made.declaration = expression;
    made.type = *allocated;
    made.storage = resource::StorageKind::Dynamic;
    made.object.name = "new " + take(clang_getTypeSpelling(clang_getPointeeType(clang_getCursorType(expression))));
    made.object.region = region;
    const auto evaluate = [&]() -> Done {
        if (!form->value.has_value()) {
            return {};
        }
        auto value = value_of(*form->value, 0);
        if (!value) {
            return std::unexpected(value.error());
        }
        if (!(value->type == *allocated)) {
            return std::unexpected(resource_refusal(*form->value, std::string(kCorrespondence),
                                                    "the initializer of this 'new' is not of the type it "
                                                    "allocates"));
        }
        return {};
    };

    if (form->nothrow) {
        // The acquisition sets the pointer itself, whose test opens what it
        // guards (MEM-014); what it guarded before is given up.
        forget_guarded(into);
        emit(resource::Acquire{into,
                               region,
                               resource::StorageKind::Dynamic,
                               resource::ReleaseForm::DeleteScalar,
                               {},
                               one_leaf(),
                               1,
                               true},
             expression);
        const std::size_t before = program_.nodes.size();
        if (Done evaluated = evaluate(); !evaluated) {
            return std::unexpected(evaluated.error());
        }
        if (program_.nodes.size() != before) {
            return std::unexpected(refuse(*form->value, "the initializer of a non-throwing 'new' that reads an "
                                                        "object is not modeled by the resource program: whether it "
                                                        "is evaluated where the allocation fails is not pinned "
                                                        "down"));
        }
        made.object.storage = into;
        made.object.pointer = into;
        made.object.version = fresh_version();
        made.guard = into;
        made.begins = form->established;
        state_.unscoped.push_back(std::move(made));
        return region;
    }

    const resource::PointerVar storage{program_.pointers++};
    const std::uint32_t acquired = emit(resource::Acquire{storage,
                                                          region,
                                                          resource::StorageKind::Dynamic,
                                                          resource::ReleaseForm::DeleteScalar,
                                                          {},
                                                          one_leaf(),
                                                          1,
                                                          false},
                                        expression);
    // `std::bad_alloc` from the allocation function: nothing is acquired.
    if (Done exited = exit_by_exception({OpenEnd{acquired, resource::EdgeKind::Exceptional}}, expression); !exited) {
        return std::unexpected(exited.error());
    }
    made.object.storage = storage;
    made.object.pointer = storage;
    made.object.version = fresh_version();
    state_.unscoped.push_back(std::move(made));
    if (Done evaluated = evaluate(); !evaluated) {
        return std::unexpected(evaluated.error());
    }
    const resource::PointerVar begun{program_.pointers++};
    const resource::Version contents = fresh_version();
    emit(resource::Begin{begun, storage, 1, 1, form->established, contents}, expression);
    if (Live* object = find_dynamic(region); object != nullptr) {
        object->object.pointer = begun;
        object->object.state = form->established;
        object->object.version = contents;
    }
    forget_guarded(into);
    emit(resource::Copy{into, storage}, at);
    return region;
}

// `p = new T...` at the top of an expression statement, `p` a local pointer
// (MEM-051, MEM-056).
ResourceLowering::Done ResourceLowering::assign_new(CXCursor declaration, CXCursor expression, CXCursor at) {
    Live* live = find_live(declaration);
    if (live == nullptr || live->naming != Naming::Pointer) {
        return std::unexpected(resource_misplaced_new(expression));
    }
    const resource::PointerVar into = live->alias;
    const kernel::IntType type = live->type;
    auto region = lower_new(expression, into, type, at);
    if (!region) {
        return std::unexpected(std::move(region.error()));
    }
    // The path's state was restored around the exceptional exit: find the
    // pointer again.
    Live* assigned = find_live(declaration);
    if (assigned == nullptr) {
        return std::unexpected(
            resource_refusal(at, std::string(kCorrespondence), "the pointer assigned here could not be found again"));
    }
    assigned->designates = *region;
    assigned->element = std::nullopt;
    return {};
}

// ---------------------------------------------------------------------------
// `delete`.

// `delete p;`: nothing where `p` is known to be null; where `p` guards an
// object no test opened, the test C++ makes first; otherwise the end of the
// lifetime of what `p` designates and the release of its storage by the
// scalar `delete` form through `p` (MEM-056; C++ [expr.delete]).
ResourceLowering::Done ResourceLowering::lower_delete(CXCursor statement) {
    const std::vector<std::string> tokens = tokens_of(statement);
    std::size_t at = 0;
    if (at < tokens.size() && tokens[at] == "::") {
        ++at;
    }
    if (at >= tokens.size() || tokens[at] != "delete") {
        return std::unexpected(
            resource_refusal(statement, std::string(kCorrespondence), "the tokens of this 'delete' could not be read"));
    }
    if (at + 1 < tokens.size() && tokens[at + 1] == "[") {
        return std::unexpected(refuse(statement, "an array 'delete[]' is not modeled by the resource program"));
    }
    const std::vector<CXCursor> operands = operands_of(statement);
    if (operands.size() != 1) {
        return std::unexpected(resource_refusal(statement, std::string(kCorrespondence),
                                                "the operand of this 'delete' could not be resolved"));
    }
    if (declares_allocation(statement)) {
        return std::unexpected(
            refuse(statement, "a 'delete' in a unit that declares an allocation or deallocation function of its "
                              "own is not modeled by the resource program"));
    }
    auto value = pointer_value(operands.front(), 0);
    if (!value) {
        return std::unexpected(std::move(value.error()));
    }
    if (!value->pointer.has_value()) {
        return std::unexpected(
            refuse(statement, "a 'delete' of a null pointer constant is not modeled by the resource program"));
    }
    if (!value->region.has_value()) {
        return {};
    }
    const resource::PointerVar pointer = *value->pointer;
    const resource::RegionVar region = *value->region;
    const auto release = [&] {
        emit(resource::End{pointer, 1, fresh_version()}, statement);
        emit(resource::Release{pointer, resource::ReleaseForm::DeleteScalar, {}}, statement);
        std::erase_if(state_.unscoped, [&](const Live& object) { return object.object.region == region; });
    };
    const Live* object = find_dynamic(region);
    if (object == nullptr || !object->guard.has_value()) {
        release();
        return {};
    }
    auto routes = test_pointer(pointer, statement);
    if (!routes) {
        return std::unexpected(std::move(routes.error()));
    }
    const PathState entry = state_;
    open_ = routes->when_true;
    state_ = route_state(*routes, true, entry);
    release();
    std::vector<Route> met;
    met.push_back(Route{open_, state_});
    met.push_back(Route{routes->when_false, route_state(*routes, false, entry)});
    return join(std::move(met), statement);
}

// ---------------------------------------------------------------------------
// What the path holds of dynamic objects.

ResourceLowering::Live* ResourceLowering::find_dynamic(resource::RegionVar region) {
    for (Live& object : state_.unscoped) {
        if (object.object.region == region) {
            return &object;
        }
    }
    return nullptr;
}

// The objects no scope ends, after the automatic ones, in each node's plan.
void ResourceLowering::plan_dynamic(std::vector<LiveObject>& live) const {
    for (const Live& object : state_.unscoped) {
        LiveObject planned = object.object;
        planned.guarded = object.guard.has_value();
        live.push_back(std::move(planned));
    }
}

// `pointer` gets another value: what it guards is given up, which the
// certificate states by dropping it (MEM-018).
void ResourceLowering::forget_guarded(resource::PointerVar pointer) {
    std::erase_if(state_.unscoped, [&](const Live& object) { return object.guard == pointer; });
}

// The function exits: an object `new` made that still exists is leaked, and
// the certificate drops what it holds of it on the edge into the exit.
void ResourceLowering::leak_dynamic() {
    std::erase_if(state_.unscoped, [](const Live& object) { return object.storage == resource::StorageKind::Dynamic; });
}

} // namespace cppl::clangbridge::detail

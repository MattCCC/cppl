#include "access.hpp"
#include "aggregate_values.hpp"
#include "continuation.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "function_try.hpp"
#include "library_destruction.hpp"
#include "lowering.hpp"
#include "noexcept_bodies.hpp"
#include "places.hpp"
#include "signature.hpp"
#include "types.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <ranges>
#include <string>
#include <utility>
#include <variant>
#include <vector>

// Exception handlers in a verified body (C++ [except.handle], SPEC.md Annex
// K.3). An exception thrown where a `try` block is open -- by a `throw`, or by
// a site of a statement lowered with an exceptional continuation -- leaves
// every block inside the `try` block, the destructor of each local those
// declared running, the latest declared first, and goes to its handlers in the
// order they are written. The first whose type catches the exception object's
// is entered; where the types decide neither way, as for a site whose callee
// states no type it throws, both the handler and the rest are lowered, chosen
// by a value no fact describes. Past the last handler the exception leaves the
// `try` statement as if thrown there. A handler's block runs with what was
// written before the exception, then what follows the `try` statement; a
// rethrow `throw;` in it throws its exception again. A handler that takes a
// class object by reference and names it follows the exception object member
// by member, as it follows a local of that class: what the `throw` gave each
// member where that is stated, what the handler writes to one, and that again
// where it throws the exception again.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::take;

namespace {

// Each route into a handler lowers the handler and what follows the `try`
// statement again, so the routes into the handlers of one `try` are bounded.
constexpr unsigned kMaxHandlerRoutes = 64;

enum class Match : std::uint8_t { Yes, No, Maybe };

// Whether `type` is an arithmetic or an enumeration type, an object of which
// a handler catches only where it names that type: no conversion applies to
// one ([except.handle]/3).
bool scalar_object(CXType type) {
    switch (type.kind) {
        case CXType_Bool:
        case CXType_Char_U:
        case CXType_UChar:
        case CXType_Char16:
        case CXType_Char32:
        case CXType_UShort:
        case CXType_UInt:
        case CXType_ULong:
        case CXType_ULongLong:
        case CXType_UInt128:
        case CXType_Char_S:
        case CXType_SChar:
        case CXType_WChar:
        case CXType_Short:
        case CXType_Int:
        case CXType_Long:
        case CXType_LongLong:
        case CXType_Int128:
        case CXType_Float:
        case CXType_Double:
        case CXType_LongDouble:
        case CXType_Float128:
        case CXType_Half:
        case CXType_Float16:
        case CXType_BFloat16:
        case CXType_Ibm128:
        case CXType_Enum:
            return true;
        default:
            return false;
    }
}

// Whether an object of class type `object` may hold one of class type `base` as
// a base, at any depth; a class whose bases are not known here may.
bool may_derive_from(CXType object, CXType base, unsigned depth = 0) {
    const CXType derived = clang_getUnqualifiedType(clang_getCanonicalType(object));
    if (depth > kMaxPlaceDepth || derived.kind != CXType_Record ||
        clang_Cursor_isNull(clang_getCursorDefinition(clang_getTypeDeclaration(derived))) != 0 ||
        clang_equalTypes(derived, base) != 0) {
        return true;
    }
    std::vector<CXType> bases;
    clang_visitCXXBaseClasses(
        derived,
        [](CXCursor inner, CXClientData data) {
            static_cast<std::vector<CXType>*>(data)->push_back(clang_getCursorType(inner));
            return CXVisit_Continue;
        },
        &bases);
    return std::ranges::any_of(bases, [&](CXType inner) { return may_derive_from(inner, base, depth + 1); });
}

// The ways an object of one class holds one of another as a base: how many
// there are, whether each step of each is a public base that is not virtual,
// and whether every class on the way is defined here.
struct BaseWays {
    unsigned count = 0;
    bool plain = true;
    bool known = true;
};

void base_ways(CXType object, CXType base, bool plain, BaseWays& ways, unsigned depth = 0) {
    const CXType derived = clang_getUnqualifiedType(clang_getCanonicalType(object));
    if (depth > kMaxPlaceDepth || derived.kind != CXType_Record ||
        clang_Cursor_isNull(clang_getCursorDefinition(clang_getTypeDeclaration(derived))) != 0) {
        ways.known = false;
        return;
    }
    struct Step {
        CXType type;
        bool plain;
    };
    std::vector<Step> steps;
    clang_visitCXXBaseClasses(
        derived,
        [](CXCursor inner, CXClientData data) {
            static_cast<std::vector<Step>*>(data)->push_back(
                Step{clang_getCursorType(inner),
                     clang_getCXXAccessSpecifier(inner) == CX_CXXPublic && clang_isVirtualBase(inner) == 0});
            return CXVisit_Continue;
        },
        &steps);
    for (const Step& step : steps) {
        const bool reached = plain && step.plain;
        if (clang_equalTypes(clang_getUnqualifiedType(clang_getCanonicalType(step.type)), base) != 0) {
            ++ways.count;
            ways.plain = ways.plain && reached;
        } else {
            base_ways(step.type, base, reached, ways, depth + 1);
        }
    }
}

// Whether `base` is an unambiguous public base class of `object`, which a
// handler of it then catches ([except.handle]/3): the one way to it passes
// public bases only, none of them virtual.
bool plain_base(CXType object, CXType base) {
    BaseWays ways;
    base_ways(object, base, true, ways);
    return ways.known && ways.plain && ways.count == 1;
}

// Whether the handler whose parameter is `parameter`, null for `catch (...)`,
// catches the exception `thrown` ([except.handle]/3): one that names the
// object's type, a reference to it included, does, and so does one of a class
// that is an unambiguous public base of the object's, reached through no
// virtual base; one of an arithmetic, an enumeration, a class or a pointer
// type does not catch an arithmetic or an enumeration object of another type,
// and only one of a class it derives from may catch a class object; any other
// is not decided here, a virtual base or a pointer conversion among them, nor
// is any where no type is known. Where
// `std::bad_alloc` may be thrown in the object's place, a handler naming the
// object's type may be passed, and one of a standard exception class may catch.
Match matches(CXCursor parameter, const BodyLowering::Thrown& thrown) {
    if (clang_Cursor_isNull(parameter) != 0) {
        return Match::Yes;
    }
    if (!thrown.type.has_value()) {
        return Match::Maybe;
    }
    const CXType handler =
        clang_getUnqualifiedType(clang_getCanonicalType(clang_getNonReferenceType(clang_getCursorType(parameter))));
    const CXType object = clang_getUnqualifiedType(clang_getCanonicalType(*thrown.type));
    if (clang_equalTypes(handler, object) != 0) {
        return thrown.allocates ? Match::Maybe : Match::Yes;
    }
    const bool scalar =
        scalar_object(handler) || handler.kind == CXType_Pointer || handler.kind == CXType_MemberPointer;
    const bool classes = object.kind == CXType_Record && handler.kind == CXType_Record;
    if (classes && plain_base(object, handler)) {
        return !thrown.allocates ? Match::Yes : Match::Maybe;
    }
    if ((scalar_object(object) && (scalar || handler.kind == CXType_Record)) ||
        (object.kind == CXType_Record && scalar) ||
        (classes && !may_derive_from(object, handler) && !(thrown.allocates && library_exception(handler)))) {
        return Match::No;
    }
    return Match::Maybe;
}

// A `catch` clause: its parameter, null for `catch (...)`, and its block.
struct HandlerParts {
    CXCursor parameter = clang_getNullCursor();
    CXCursor block = clang_getNullCursor();
};

std::optional<HandlerParts> handler_parts(CXCursor handler) {
    if (clang_getCursorKind(handler) != CXCursor_CXXCatchStmt) {
        return std::nullopt;
    }
    const std::vector<CXCursor> parts = children_of(handler);
    if (parts.size() == 1 && clang_getCursorKind(parts.front()) == CXCursor_CompoundStmt) {
        return HandlerParts{clang_getNullCursor(), parts.front()};
    }
    if (parts.size() == 2 && clang_getCursorKind(parts.front()) == CXCursor_VarDecl &&
        clang_getCursorKind(parts.back()) == CXCursor_CompoundStmt) {
        return HandlerParts{parts.front(), parts.back()};
    }
    return std::nullopt;
}

struct NameSearch {
    CXCursor declaration = clang_getNullCursor();
    bool found = false;
};

// Whether anything inside `root` names `declaration`.
bool names(CXCursor root, CXCursor declaration) {
    NameSearch search{declaration};
    clang_visitChildren(
        root,
        [](CXCursor cursor, CXCursor /*parent*/, CXClientData data) {
            auto& looking = *static_cast<NameSearch*>(data);
            if (clang_getCursorKind(cursor) == CXCursor_DeclRefExpr &&
                clang_equalCursors(clang_getCursorReferenced(cursor), looking.declaration) != 0) {
                looking.found = true;
                return CXChildVisit_Break;
            }
            return CXChildVisit_Recurse;
        },
        &search);
    return search.found;
}

std::string line_of(CXCursor cursor) {
    return std::to_string(presumed_location(clang_getCursorLocation(cursor)).line);
}

// Whether `handler` takes a class object by reference and its block names it:
// it then follows the exception object member by member.
bool follows_object(CXCursor handler) {
    const std::optional<HandlerParts> parts = handler_parts(handler);
    if (!parts.has_value() || clang_Cursor_isNull(parts->parameter) != 0) {
        return false;
    }
    const CXType written = clang_getCanonicalType(clang_getCursorType(parts->parameter));
    return written.kind == CXType_LValueReference &&
           clang_getCanonicalType(clang_getNonReferenceType(written)).kind == CXType_Record &&
           names(parts->block, parts->parameter);
}

// The value of the class `parameter` refers to that the exception `thrown`
// holds, where the handler catches it for certain and the `throw` stated it:
// the object itself, or its base of that class. Nothing otherwise.
std::optional<Expr> caught_object(CXCursor parameter, const BodyLowering::Thrown& thrown, const Type& type) {
    if (thrown.value.empty() || !thrown.type.has_value() || matches(parameter, thrown) != Match::Yes) {
        return std::nullopt;
    }
    const CXType caught = clang_getNonReferenceType(clang_getCursorType(parameter));
    const Expr& whole = thrown.value.front();
    if (clang_equalTypes(clang_getUnqualifiedType(clang_getCanonicalType(caught)),
                         clang_getUnqualifiedType(clang_getCanonicalType(*thrown.type))) != 0) {
        return bridge::same_modeled_value(type, whole.type) ? std::optional<Expr>{whole} : std::nullopt;
    }
    const std::optional<std::vector<std::size_t>> positions = bridge::base_positions(caught, *thrown.type);
    if (!positions.has_value() || positions->size() != type.projections.size()) {
        return std::nullopt;
    }
    Aggregate base;
    for (std::size_t member = 0; member < positions->size(); ++member) {
        std::optional<Expr> held =
            aggregates::member_at(whole, {aggregates::component_step(whole.type, (*positions)[member])});
        if (!held.has_value() || !bridge::same_modeled_value(type.projections[member], held->type)) {
            return std::nullopt;
        }
        base.operands.push_back(std::move(*held));
    }
    Expr value;
    value.type = type;
    value.location = whole.location;
    value.node = std::move(base);
    return value;
}

// The exception object `whole`, of class `object`, once the handler that
// follows it as a `caught` holds `held` in its places: that value where the
// handler names the object's class, and the object with its base of that class
// replaced where it names a base. Nothing where the two are not related so.
std::optional<Expr> rewritten(const Expr& whole, CXType object, CXType caught, const Expr& held) {
    if (clang_equalTypes(clang_getUnqualifiedType(clang_getCanonicalType(caught)),
                         clang_getUnqualifiedType(clang_getCanonicalType(object))) != 0) {
        return bridge::same_modeled_value(whole.type, held.type) ? std::optional<Expr>{held} : std::nullopt;
    }
    const std::optional<std::vector<std::size_t>> positions = bridge::base_positions(caught, object);
    if (!positions.has_value() || positions->size() != held.type.projections.size()) {
        return std::nullopt;
    }
    Aggregate members;
    for (std::size_t member = 0; member < whole.type.projections.size(); ++member) {
        const auto base = std::ranges::find(*positions, member);
        std::optional<Expr> now =
            base == positions->end()
                ? aggregates::member_at(whole, {aggregates::component_step(whole.type, member)})
                : aggregates::member_at(held, {aggregates::component_step(
                                                  held.type, static_cast<std::size_t>(base - positions->begin()))});
        if (!now.has_value() || !bridge::same_modeled_value(whole.type.projections[member], now->type)) {
            return std::nullopt;
        }
        members.operands.push_back(std::move(*now));
    }
    Expr value;
    value.type = whole.type;
    value.location = held.location;
    value.node = std::move(members);
    return value;
}

// The exception the handler `open` caught, as a rethrow where `at` stands
// throws it again: where the handler follows the object, the members it
// follows hold what its places hold there, and where that cannot be stated no
// fact states the object any longer.
BodyLowering::Thrown thrown_again(const BodyLowering::Handling& open, const BodyLowering& body, const Locals& locals,
                                  CXCursor at) {
    BodyLowering::Thrown again = *open.thrown;
    const std::optional<HandlerParts> parts = handler_parts(open.handler);
    if (again.value.empty() || !parts.has_value() || !follows_object(open.handler)) {
        return again;
    }
    const CXCursor parameter = parts->parameter;
    const CXType caught = clang_getNonReferenceType(clang_getCursorType(parameter));
    const Type type = convert_type(caught, 0, ReferenceModel::Opaque, body.refinements);
    const Expr held = aggregates::object_at(locals, frame_of(body.signature), parameter, {}, type, at);
    std::optional<Expr> whole = again.type.has_value() && !std::holds_alternative<Unsupported>(held.node)
                                    ? rewritten(again.value.front(), *again.type, caught, held)
                                    : std::nullopt;
    if (whole.has_value()) {
        again.value.front() = std::move(*whole);
    } else {
        again.value.clear();
    }
    return again;
}

} // namespace

// SPEC: EXCEPTCONCUR-005, EXCEPTCONCUR-007, EXCEPTCONCUR-008. The body
// analysis can rule out escape of a particular throw without ruling out
// exceptions from its operand. Reuse dispatch's exact type comparison.
// Only the protected block gains handlers. A handler's own throws see the
// outer handlers, and a lambda can be called outside all of them.
std::vector<CXCursor> caught_scalar_throws(CXCursor function, CXCursor body) {
    struct Search {
        CXCursor function;
        std::vector<CXCursor> parameters;
        std::vector<CXCursor> caught;
        unsigned depth = 0;

        static CXChildVisitResult visit(CXCursor cursor, CXCursor, CXClientData data) {
            auto& search = *static_cast<Search*>(data);
            const CXCursorKind kind = clang_getCursorKind(cursor);
            if (kind == CXCursor_LambdaExpr || kind == CXCursor_UnaryExpr || kind == CXCursor_ParmDecl ||
                search.depth >= kMaxExpressionDepth) {
                return CXChildVisit_Continue;
            }
            if (kind == CXCursor_CXXThrowExpr && !search.parameters.empty()) {
                const auto operands = children_of(cursor);
                if (operands.size() == 1) {
                    BodyLowering::Thrown thrown;
                    thrown.type = clang_getCursorType(operands.front());
                    if (scalar_object(clang_getCanonicalType(*thrown.type)) &&
                        std::ranges::any_of(search.parameters, [&](CXCursor parameter) {
                            return matches(parameter, thrown) == Match::Yes;
                        })) {
                        search.caught.push_back(cursor);
                    }
                }
            }
            if (kind != CXCursor_CXXTryStmt || throws_again(search.function, cursor)) {
                return CXChildVisit_Recurse;
            }
            const auto parts = children_of(cursor);
            if (parts.size() < 2 || clang_getCursorKind(parts.front()) != CXCursor_CompoundStmt) {
                return CXChildVisit_Continue;
            }
            const std::size_t outer = search.parameters.size();
            for (std::size_t index = 1; index < parts.size(); ++index) {
                if (const auto clause = handler_parts(parts[index]);
                    clause && !clang_Cursor_isNull(clause->parameter)) {
                    search.parameters.push_back(clause->parameter);
                }
            }
            ++search.depth;
            clang_visitChildren(parts.front(), visit, data);
            search.parameters.resize(outer);
            for (std::size_t index = 1; index < parts.size(); ++index) {
                clang_visitChildren(parts[index], visit, data);
            }
            --search.depth;
            return CXChildVisit_Continue;
        }
    };
    Search search{function, {}, {}};
    if (Search::visit(body, clang_getNullCursor(), &search) == CXChildVisit_Recurse) {
        clang_visitChildren(body, Search::visit, &search);
    }
    return std::move(search.caught);
}

// What the parameter of `handler` is in its block: nothing where it has none
// or nothing in the block names it, a local where it holds an integer or a
// `bool` by value, and the exception object, followed member by member, where
// it is a reference to a class object whose members are all modeled and whose
// destruction runs no code of the program's. Any other is refused: a class
// object caught by value is copied by a constructor, and the object a pointer
// or a reference to anything else designates is storage this body does not
// track.
std::expected<std::optional<Type>, std::string> BodyLowering::caught_parameter(CXCursor handler,
                                                                               CXCursor parameter) const {
    const std::optional<HandlerParts> parts = handler_parts(handler);
    if (!parts.has_value()) {
        return std::unexpected("the handler at line " + line_of(handler) + " could not be resolved");
    }
    if (clang_Cursor_isNull(parameter) != 0) {
        return std::optional<Type>{};
    }
    const CXType written = clang_getCursorType(parameter);
    const std::string spelled = take(clang_getTypeSpelling(written));
    if (clang_getCanonicalType(written).kind == CXType_Record) {
        return std::unexpected("the handler at line " + line_of(handler) + " catches an object of type '" + spelled +
                               "' by value, which copies it by a constructor this implementation does not run; "
                               "catch it by reference (SPEC.md EXCEPTCONCUR-008)");
    }
    if (!names(parts->block, parameter)) {
        return std::optional<Type>{};
    }
    const CXTypeKind kind = clang_getCanonicalType(written).kind;
    const bool reference = kind == CXType_LValueReference || kind == CXType_RValueReference;
    if (const CXType object = clang_getNonReferenceType(written);
        kind == CXType_LValueReference && clang_getCanonicalType(object).kind == CXType_Record &&
        !requires_program_destruction(object)) {
        Type followed = convert_type(object, 0, ReferenceModel::Opaque, refinements);
        std::vector<std::vector<PlaceStep>> leaves;
        if (aggregates::structural(followed) && aggregates::leaf_paths(followed, {}, leaves) && !leaves.empty()) {
            return std::optional<Type>{std::move(followed)};
        }
        return std::unexpected("the handler at line " + line_of(handler) + " reads its parameter '" +
                               take(clang_getCursorSpelling(parameter)) + "' of type '" + spelled +
                               "', a class object this implementation does not follow member by member (SPEC.md "
                               "EXCEPTCONCUR-008)");
    }
    const Type type = reference ? Type{} : convert_type(written, 0, ReferenceModel::Opaque, refinements);
    const bool modeled = !reference && (type.kind == TypeKind::Int || type.kind == TypeKind::Bool) &&
                         type.representation.kind == source::RepresentationKind::None && type.refinements.empty();
    if (!modeled) {
        return std::unexpected("the handler at line " + line_of(handler) + " reads its parameter '" +
                               take(clang_getCursorSpelling(parameter)) + "' of type '" + spelled +
                               "', which is modeled only for an integer or a 'bool' caught by value, of a type "
                               "stating no refinement (SPEC.md EXCEPTCONCUR-008)");
    }
    return std::optional<Type>{type};
}

// The innermost `try` whose block is open at `from`, if one is.
BodyLowering::TryFrame* BodyLowering::catching(const Continuation* from) const {
    if (tries.empty()) {
        return nullptr;
    }
    for (const std::vector<CXCursor>* scope : open_scopes(from)) {
        for (TryFrame* frame : tries) {
            if (frame->block == scope) {
                return frame;
            }
        }
    }
    return nullptr;
}

// The exception the innermost handler whose block is open at `from` caught,
// as a rethrow throws it again in the state `in`, if one is. Where
// that handler follows the object and a `try` block is open inside its block,
// a handler of that block would take the same object while this one still
// follows it, which is refused.
std::expected<BodyLowering::Thrown, std::string> BodyLowering::rethrown(const Continuation* from,
                                                                        const Locals& in) const {
    bool protected_inside = false;
    for (const std::vector<CXCursor>* scope : open_scopes(from)) {
        for (const Handling& open : std::views::reverse(handling)) {
            if (open.body != scope) {
                continue;
            }
            if (protected_inside && follows_object(open.handler)) {
                return std::unexpected("a rethrow 'throw;' inside a 'try' block of the handler at line " +
                                       line_of(open.handler) +
                                       " is not modeled: that handler follows the exception object by reference, and "
                                       "a handler of the 'try' block would take the same object (SPEC.md "
                                       "EXCEPTCONCUR-008)");
            }
            return thrown_again(open, *this, in, open.handler);
        }
        protected_inside = protected_inside ||
                           std::ranges::any_of(tries, [&](const TryFrame* frame) { return frame->block == scope; });
    }
    return std::unexpected("a rethrow 'throw;' is not modeled outside a handler: there it rethrows the exception a "
                           "caller's handler is handling, or ends the program through std::terminate if none is");
}

// Whether an exception ending the statement followed by `next` is one this
// body continues from: a local whose destructor it runs is alive, a `try`
// block is open, or the object it constructs holds parts it destroys. Where
// their destruction is not modeled the sites of the statement stay exposed.
bool BodyLowering::excepting(const Continuation& next, const Locals& locals) const {
    if (unwinds_object()) {
        return !unwinding.refusal.has_value();
    }
    return (!destructions.empty() && alive_destroyed(locals).has_value()) || catching(&next) != nullptr;
}

// The exception `thrown` leaving `at`, in the state `locals`, where what would
// follow is `from`: the destructor of every local declared inside the
// innermost `try` block open there runs, the latest declared first, then, where
// that block is the whole body of a constructor or a destructor, those of its
// object's bases and members, and its handlers are tried; with none open, the
// destructor of every local alive runs, then those of the bases and members a
// constructor constructed, and the exception leaves the function, evaluating
// its value.
std::optional<Expr> BodyLowering::unwind(const Locals& locals, CXCursor at, const Continuation* from,
                                         const Thrown& thrown, unsigned depth) {
    TryFrame* frame = catching(from);
    if (frame != nullptr) {
        const Branch handle = [&](const Locals& state) {
            return dispatch(*frame, 0, state, at, thrown, depth);
        };
        return leave_scopes(frame->next, locals, at, [&](const Locals& state) {
            return frame->whole_function ? unwind_object(state, at, handle) : handle(state);
        });
    }
    // A lambda's body lowered where it is called ends where its call stands,
    // so the `try` blocks of its caller are not open on its chain.
    if (std::ranges::any_of(tries, [&](const TryFrame* open) { return open->lambdas < inlines.size(); })) {
        return reject("an exception leaving the body of a lambda called where it stands, at line " + line_of(at) +
                      ", is not modeled where a handler of its caller may catch it (SPEC.md EXCEPTCONCUR-007)");
    }
    return leave_scopes(nullptr, locals, at, [&](const Locals& state) {
        return unwind_object(state, at, [&](const Locals&) -> std::optional<Expr> {
            Expr ended;
            ended.type = outcome_type();
            ended.location = presumed_location(clang_getCursorLocation(at));
            ended.node = ExceptionalExit{thrown.value};
            return ended;
        });
    });
}

// Each handler is read first, so one this implementation does not model is
// refused whether or not the block may throw.
std::optional<std::string> BodyLowering::open_try(TryFrame& frame, CXCursor statement,
                                                  const std::vector<CXCursor>& block, const Continuation& next) {
    const std::vector<CXCursor> parts = children_of(statement);
    if (parts.size() < 2 || clang_getCursorKind(parts.front()) != CXCursor_CompoundStmt) {
        return "the parts of this 'try' statement could not be resolved";
    }
    for (std::size_t index = 1; index < parts.size(); ++index) {
        const std::optional<HandlerParts> handled = handler_parts(parts[index]);
        if (!handled.has_value()) {
            return "the handlers of this 'try' statement could not be resolved";
        }
        if (const auto parameter = caught_parameter(parts[index], handled->parameter); !parameter.has_value()) {
            return parameter.error();
        }
        frame.handlers.push_back(parts[index]);
    }
    frame.statement = statement;
    frame.next = &next;
    frame.block = &block;
    frame.loops = frames.size();
    frame.switches = switch_frames.size();
    frame.lambdas = inlines.size();
    tries.push_back(&frame);
    return std::nullopt;
}

// A `try` statement (C++ [except.pre]): its block runs, then what follows
// the statement, and an exception thrown inside the block goes to its
// handlers.
std::optional<Expr> BodyLowering::lower_try(CXCursor statement, const Continuation& next, const Locals& locals,
                                            unsigned depth) {
    const std::vector<CXCursor> parts = children_of(statement);
    const std::vector<CXCursor> block = parts.empty() ? std::vector<CXCursor>{} : children_of(parts.front());
    TryFrame frame;
    if (std::optional<std::string> refused = open_try(frame, statement, block, next)) {
        return reject(std::move(*refused));
    }
    std::optional<Expr> lowered = lower_statements(Continuation{&next, &block, 0}, locals, depth + 1);
    std::erase(tries, &frame);
    return lowered;
}

// The end of a handler of a constructor's or a destructor's function-try-block,
// at `from`: the exception it caught is thrown again ([except.handle]), out of
// the function, whose parameters are destroyed as it leaves.
std::optional<Expr> BodyLowering::end_handler(const Continuation& from, const Locals& locals, unsigned depth) {
    const auto ending =
        std::ranges::find_if(handling, [&](const Handling& open) { return open.body == from.rethrows; });
    if (ending == handling.end()) {
        return reject("the handler whose end throws its exception again could not be resolved");
    }
    const CXCursor handler = ending->handler;
    const Thrown again = thrown_again(*ending, *this, locals, handler);
    return unwind(locals, handler, &from, again, depth + 1);
}

// The exception `thrown` at the handlers of `frame` from the one at `index`
// on, every local the `try` block declared destroyed. A handler whose type
// catches it is entered, and one whose type cannot is passed; where the
// types decide neither, both routes are lowered, chosen by a value no fact
// describes. Past the last, the exception leaves the `try` statement.
std::optional<Expr> BodyLowering::dispatch(TryFrame& frame, std::size_t index, const Locals& locals, CXCursor at,
                                           const Thrown& thrown, unsigned depth) {
    if (index == frame.handlers.size()) {
        return unwind(locals, at, frame.next, thrown, depth + 1);
    }
    const CXCursor handler = frame.handlers[index];
    // Every handler a frame holds was read when the frame was built.
    const std::optional<HandlerParts> parts = handler_parts(handler);
    if (!parts.has_value()) {
        return std::nullopt;
    }
    const Match match = matches(parts->parameter, thrown);
    if (match == Match::No) {
        return dispatch(frame, index + 1, locals, at, thrown, depth);
    }
    std::optional<Expr> entered = enter_handler(frame, index, locals, thrown, depth);
    if (match == Match::Yes || !entered.has_value()) {
        return entered;
    }
    std::optional<Expr> passed = dispatch(frame, index + 1, locals, at, thrown, depth);
    if (!passed.has_value()) {
        return std::nullopt;
    }
    const std::uint32_t version = next_version++;
    const source::SourceLocation from = presumed_location(clang_getCursorLocation(at));
    Place taken = anonymous_place("whether the handler at line " + line_of(handler) +
                                  " catches the exception thrown at line " + std::to_string(from.line));
    Expr whether;
    whether.type = boolean_type();
    whether.location = from;
    whether.node = PlaceRef{version, taken};
    Expr branch;
    branch.type = entered->type;
    branch.location = from;
    branch.node = Conditional{{std::move(whether), std::move(*entered), std::move(*passed)}};
    Expr chosen;
    chosen.type = branch.type;
    chosen.location = from;
    chosen.node = UnknownVersion{version, std::move(taken), boolean_type(), {std::move(branch)}};
    return chosen;
}

// The handler at `index` of `frame` entered with the exception `thrown`. Its
// parameter, where its block reads it, holds the thrown value where the
// handler names the type of a `throw` that states one, and otherwise a value
// of its type no fact describes; one that follows a class object holds, member
// by member, what the object or its base of that class holds, and is refused
// inside the block of a handler that follows one too where nothing states what
// was thrown, which may then be that handler's object again. Its block runs, then what follows the `try`
// statement, or where that is the whole body of a constructor or a destructor,
// the exception again: a `break` or a `continue` there belongs to a loop around
// the `try` statement, a rethrow to this handler, and nothing it does is what a
// statement whose exceptional continuation is being lowered wrote before its
// exception.
std::optional<Expr> BodyLowering::enter_handler(TryFrame& frame, std::size_t index, const Locals& locals,
                                                const Thrown& thrown, unsigned depth) {
    const CXCursor handler = frame.handlers[index];
    if (++frame.entered > kMaxHandlerRoutes) {
        return reject("more than " + std::to_string(kMaxHandlerRoutes) +
                      " routes into the handlers of the 'try' statement at line " + line_of(frame.statement) +
                      " are not modeled");
    }
    const std::optional<HandlerParts> parts = handler_parts(handler);
    const std::expected<std::optional<Type>, std::string> parameter =
        caught_parameter(handler, parts.has_value() ? parts->parameter : clang_getNullCursor());
    if (!parts.has_value() || !parameter.has_value()) {
        return reject(parameter.has_value() ? "the handler at line " + line_of(handler) + " could not be resolved"
                                            : parameter.error());
    }
    const std::vector<CXCursor> statements = children_of(parts->block);
    Locals state = locals;
    std::optional<std::size_t> entry;
    std::vector<AggregateLeaf> leaves;
    Type followed;
    if (parameter->has_value() && aggregates::structural(**parameter)) {
        followed = **parameter;
        const std::string name = take(clang_getCursorSpelling(parts->parameter));
        std::optional<std::string> refusal = collect_type_leaves(followed, name, {}, leaves);
        if (!refusal.has_value() &&
            std::ranges::any_of(leaves, [](const AggregateLeaf& leaf) { return !leaf.type.refinements.empty(); })) {
            refusal = "'" + name + "' holds a member of a type stating a refinement";
        }
        if (refusal.has_value()) {
            return reject("the handler at line " + line_of(handler) + " follows the object it catches, and " +
                          *refusal + " (SPEC.md EXCEPTCONCUR-008)");
        }
        if (thrown.value.empty()) {
            for (const std::vector<CXCursor>* scope : open_scopes(frame.next)) {
                for (const Handling& open : handling) {
                    if (open.body == scope && follows_object(open.handler)) {
                        return reject("the handler at line " + line_of(handler) +
                                      " follows the object it catches inside the handler at line " +
                                      line_of(open.handler) +
                                      ", which follows one too, and nothing states what is thrown there: it may be "
                                      "that handler's object again (SPEC.md EXCEPTCONCUR-008)");
                    }
                }
            }
        }
        entry = state.size();
        for (const AggregateLeaf& leaf : leaves) {
            state.push_back(Local{.declaration = parts->parameter,
                                  .version = next_version++,
                                  .type = leaf.type,
                                  .path = leaf.path,
                                  .spelling = leaf.spelling});
        }
    } else if (parameter->has_value()) {
        entry = state.size();
        state.push_back(Local{.declaration = parts->parameter,
                              .version = next_version++,
                              .type = **parameter,
                              .spelling = take(clang_getCursorSpelling(parts->parameter))});
    }
    Paused paused;
    for (Watch* watch : watches) {
        if (watch->active) {
            watch->active = false;
            paused.held.push_back(watch);
        }
    }
    const std::vector<const LoopFrame*> loops = frames;
    const std::vector<const SwitchFrame*> switches = switch_frames;
    frames.resize(std::min(frames.size(), frame.loops));
    switch_frames.resize(std::min(switch_frames.size(), frame.switches));
    handling.push_back(Handling{&statements, &thrown, handler});
    Continuation ended = *frame.next;
    ended.rethrows = &statements;
    std::optional<Expr> body =
        lower_statements(Continuation{frame.whole_function ? &ended : frame.next, &statements, 0}, state, depth + 1);
    std::erase_if(handling, [&](const Handling& open) { return open.body == &statements; });
    frames = loops;
    switch_frames = switches;
    if (!body.has_value() || !entry.has_value()) {
        return body;
    }
    if (!leaves.empty()) {
        const std::optional<Expr> whole = caught_object(parts->parameter, thrown, followed);
        for (std::size_t leaf = leaves.size(); leaf > 0; --leaf) {
            const std::size_t place = *entry + leaf - 1;
            std::optional<Expr> held =
                whole.has_value() ? aggregates::member_at(*whole, leaves[leaf - 1].path) : std::nullopt;
            body = held.has_value() ? bind(state[place].version, place_of(state, place), std::move(*held),
                                           std::move(*body), parts->parameter, state[place].type)
                                    : unknown(state, place, std::move(*body), parts->parameter, true);
        }
        return body;
    }
    if (!thrown.value.empty() && matches(parts->parameter, thrown) == Match::Yes) {
        return bind(state[*entry].version, place_of(state, *entry), thrown.value.front(), std::move(*body),
                    parts->parameter, state[*entry].type);
    }
    return unknown(state, *entry, std::move(*body), parts->parameter, true);
}

} // namespace cppl::clangbridge::detail

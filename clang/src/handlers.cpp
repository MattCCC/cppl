#include "access.hpp"
#include "continuation.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "function_try.hpp"
#include "library_destruction.hpp"
#include "lowering.hpp"
#include "noexcept_bodies.hpp"
#include "places.hpp"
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
// rethrow `throw;` in it throws its exception again.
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

// Whether the handler whose parameter is `parameter`, null for `catch (...)`,
// catches the exception `thrown` ([except.handle]/3): one that names the
// object's type, a reference to it included, does; one of an arithmetic, an
// enumeration, a class or a pointer type does not catch an arithmetic or an
// enumeration object of another type, and only one of a class it derives from
// may catch a class object; any other is not decided here, a base class or a
// pointer conversion among them, nor is any where no type is known. Where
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
// or nothing in the block names it, and a local where it holds an integer or
// a `bool` by value. Any other is refused: a class object caught by value is
// copied by a constructor, and the exception object a reference or a pointer
// designates is storage this body does not track.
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
// which a rethrow there throws again, if one is.
const BodyLowering::Thrown* BodyLowering::rethrown(const Continuation* from) const {
    if (handling.empty()) {
        return nullptr;
    }
    for (const std::vector<CXCursor>* scope : open_scopes(from)) {
        for (const Handling& open : std::views::reverse(handling)) {
            if (open.body == scope) {
                return open.thrown;
            }
        }
    }
    return nullptr;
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
    const Thrown again = *ending->thrown;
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
// of its type no fact describes. Its block runs, then what follows the `try`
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
    if (parameter->has_value()) {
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
    if (!thrown.value.empty() && matches(parts->parameter, thrown) == Match::Yes) {
        return bind(state[*entry].version, place_of(state, *entry), thrown.value.front(), std::move(*body),
                    parts->parameter, state[*entry].type);
    }
    return unknown(state, *entry, std::move(*body), parts->parameter, true);
}

} // namespace cppl::clangbridge::detail

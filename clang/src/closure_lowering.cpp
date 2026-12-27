#include "access.hpp"
#include "aggregate_values.hpp"
#include "call_objects.hpp"
#include "closures.hpp"
#include "constructors.hpp"
#include "continuation.hpp"
#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/source/storage.hpp"
#include "default_arguments.hpp"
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
#include <iterator>
#include <optional>
#include <ranges>
#include <string>
#include <utility>
#include <variant>
#include <vector>

// Lambdas in a verified body (SPEC.md EXPR-029, F.13, CONSTRUCT-078). A call of
// a lambda is an ordinary member call whose callee is the lambda's body, which
// carries no contract of its own: so the body is lowered where the call
// stands, as Clang resolved it for that call -- for a generic lambda, the
// specialization the call runs. Each operation it performs owes there what it
// owes anywhere. What the lambda captured by reference is the caller's own
// storage, named by the body as the caller names it, so its writes and the
// aliasing they reach are the caller's. What it captured by copy is a member of
// the closure, holding the value the variable had where the closure was made:
// a place of its own that the body's names find while
// it runs. `this`, captured, is the caller's implicit object, and the copy
// `*this` makes of that object is such a copy, which the body's `this` finds.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::take;

namespace {

// Lambdas called inside lambdas' bodies nest; a lambda cannot call itself, so
// the nesting is finite, and this bounds it.
constexpr std::size_t kMaxInlinedLambdas = 16;

// A clause and a `pure` function's definition are read as specifications,
// which use a construct only where its formal reading has no effect (SPEC.md
// N.71 COVERAGE-071); a lambda is followed only in a verified body.
constexpr const char* kSpecificationLambda =
    "a lambda's call operator is not modeled in a contract clause or in the definition of a 'pure' function: a "
    "lambda is followed only in a verified body's statements (SPEC.md CONSTRUCT-078)";

bool scalar(const Type& type) {
    return scalar_type(type) && (type.representation.kind == source::RepresentationKind::None ||
                                 type.representation.kind == source::RepresentationKind::ScopedEnum);
}

std::string lambda_at(CXCursor cursor) {
    return "the lambda at line " + std::to_string(presumed_location(clang_getCursorLocation(cursor)).line);
}

// A value of `type` a lambda may hold, take or return: a scalar, or an object
// this body follows member by member.
bool modeled(const Type& type) {
    return scalar(type) || aggregates::structural(type);
}

// A closure can have scalar captures. Its record is still not an object
// whose value can leave the call (CONSTRUCT-078).
bool returns_closure(CXCursor callee) {
    CXType result = clang_getUnqualifiedType(clang_getCanonicalType(clang_getCursorResultType(callee)));
    if (result.kind != CXType_Record)
        return false;
    return clang_visitChildren(
               body_of(callee),
               [](CXCursor child, CXCursor, CXClientData data) {
                   if (clang_getCursorKind(child) != CXCursor_LambdaExpr)
                       return CXChildVisit_Recurse;
                   return clang_equalTypes(clang_getCanonicalType(clang_getCursorType(child)),
                                           *static_cast<const CXType*>(data)) != 0
                              ? CXChildVisit_Break
                              : CXChildVisit_Continue;
               },
               &result) != 0;
}

bool binds_reference(CXType written) {
    const CXTypeKind kind = clang_getCanonicalType(written).kind;
    return kind == CXType_LValueReference || kind == CXType_RValueReference;
}

std::string unmodeled_copy_message(const std::string& lambda, const std::string& name, const std::string& type) {
    return lambda + " captures '" + name + "' by copy, of type '" + type +
           "'; a copy is modeled for an integer, a floating value, 'bool', an enumeration or an object tracked member "
           "by member only (SPEC.md CONSTRUCT-078)";
}

std::string unmodeled_parameter_message(const std::string& lambda, const std::string& name, const std::string& type) {
    return lambda + " has parameter '" + name + "' of type '" + type +
           "'; a lambda's parameter is modeled for an integer, a floating value, 'bool', an enumeration or an object "
           "tracked member by member, or a reference to one, only (SPEC.md CONSTRUCT-078)";
}

std::string untracked_binding_message(const std::string& lambda, const std::string& name) {
    return lambda + " has reference parameter '" + name +
           "', which must bind a tracked local object; this binding is not modeled";
}

std::string untracked_capture_message(const std::string& lambda, const std::string& name) {
    return lambda + " declares init-capture '&" + name +
           "', which must bind a tracked local object, or a member of one that no value selects; this binding is not "
           "modeled (SPEC.md CONSTRUCT-078)";
}

std::string conversion_message(const std::string& from, const std::string& name, const std::string& lambda) {
    return "passing '" + from + "' to parameter '" + name + "' of " + lambda + " is a conversion that is not modeled";
}

// Whether `name`, of what a lambda copies, is the class of the object `this`
// points to, which names that object here, and not a variable.
bool names_object(CXCursor name) {
    const CXCursorKind kind = clang_getCursorKind(name);
    return kind == CXCursor_StructDecl || kind == CXCursor_ClassDecl;
}

std::string spelled_name(CXCursor name) {
    return names_object(name) ? "*this" : take(clang_getCursorSpelling(name));
}

// Whether a local declared by `declaration` has an entry of its own.
bool holds(const Locals& locals, CXCursor declaration) {
    return std::ranges::any_of(
        locals, [&](const Local& entry) { return clang_equalCursors(entry.declaration, declaration) != 0; });
}

// A direct local copy snapshots the current leaves of the source's value
// members. Reference captures continue to name their original places.
std::vector<CapturedCopy> value_members(const Captures& captures, CXCursor closure) {
    std::vector<CapturedCopy> members = captures.copied;
    for (const CXCursor variable : captures.initialized) {
        if (!binds_reference(clang_getCursorType(variable))) {
            members.push_back(CapturedCopy{variable, variable});
        }
    }
    if (local_copy_operand(closure)) {
        std::uint32_t slot = 0;
        for (CapturedCopy& member : members) {
            member.copy = closure;
            member.field = slot++;
        }
    }
    return members;
}

std::vector<PlaceStep> member_path(const CapturedCopy& member, std::vector<PlaceStep> path) {
    if (member.field) {
        path.insert(path.begin(), PlaceStep{PlaceStep::Kind::Field, *member.field});
    }
    return path;
}

bool in_member(const Local& entry, const CapturedCopy& member) {
    return !member.field ||
           (!entry.path.empty() && entry.path.front() == PlaceStep{PlaceStep::Kind::Field, *member.field});
}

// The names of the variables a lambda copies, and of its copies, exchange what
// they mean: done once as its body comes into view, and once as it leaves. What
// unsafe code may hold the address of is known by name, so it is either then.
void exchange_copies(const std::vector<CapturedCopy>& copies, Locals& state) {
    keep_copies(copies, state);
    for (Local& entry : state) {
        const auto held = std::ranges::find_if(copies, [&](const CapturedCopy& captured) {
            const bool copy = clang_equalCursors(entry.declaration, captured.copy) != 0;
            return clang_equalCursors(entry.declaration, captured.name) != 0 || (copy && in_member(entry, captured));
        });
        if (held != copies.end()) {
            const bool hide = clang_equalCursors(entry.declaration, held->name) != 0;
            entry.declaration = hide ? held->copy : held->name;
            if (held->field && hide) {
                entry.path = member_path(*held, std::move(entry.path));
            } else if (held->field) {
                entry.path.erase(entry.path.begin());
            }
        }
    }
}

// Forgets what an earlier closure, created by the same expression, held.
void forget(CXCursor declaration, Locals& state) {
    for (Local& entry : state) {
        if (clang_equalCursors(entry.declaration, declaration) != 0) {
            entry.declaration = clang_getNullCursor();
        }
    }
}

// The objects a lambda's body declares, its parameters among them, end with the
// call. Each call of the lambda declares objects of its own by the same
// declarations, so an entry of one that ended is storage no name finds: an
// element a later call forms is its own object's, never this one's.
void end_body_of(const InlineFrame& frame, Locals& after) {
    for (std::size_t index = frame.locals_outside; index < after.size(); ++index) {
        if (written_inside(after[index].declaration, frame.lambda)) {
            after[index].declaration = clang_getNullCursor();
        }
    }
}

// The local a lambda's body declares whose destructor would run where the body
// ends, if there is one; a lambda written inside the body is its own.
std::optional<CXCursor> destroyed_local(CXCursor cursor, const BodyLowering& lowering, unsigned depth) {
    if (depth > kMaxExpressionDepth || clang_getCursorKind(cursor) == CXCursor_LambdaExpr) {
        return std::nullopt;
    }
    if (clang_getCursorKind(cursor) == CXCursor_VarDecl &&
        lowering.needs_destruction_plan(clang_getCursorType(cursor))) {
        return cursor;
    }
    for (const CXCursor child : children_of(cursor)) {
        if (std::optional<CXCursor> found = destroyed_local(child, lowering, depth + 1)) {
            return found;
        }
    }
    return std::nullopt;
}

} // namespace

CXCursor BodyLowering::returning_from() const {
    return inlines.empty() ? function : inlines.back()->call_operator;
}

const Type& BodyLowering::outcome_type() const {
    return inlines.empty() ? result_type : inlines.front()->caller_type;
}

// A return: from the lambda whose body is being lowered where it was called,
// or from the function.
std::optional<Expr> BodyLowering::give_back(Expr value, const Locals& locals, CXCursor at) {
    if (locals.unordered.has_value()) {
        return once_ordered(locals, [&](const Locals& ended) { return give_back(std::move(value), ended, at); });
    }
    if (inlines.empty()) {
        return returning(std::move(value), locals, at);
    }
    return leave_closure(std::move(value), locals, at);
}

// A closure local, `auto f = [x, &y](int v) { ... };` (C++
// [expr.prim.lambda]). Creating it copies what it captures by copy, here,
// and evaluates each init-capture's initializer, here; what it captures by
// reference it only names. Only calls and direct local copies may name
// the closure, and no unsafe block may name it.
std::optional<Expr> BodyLowering::lower_closure(const std::vector<CXCursor>& declared, std::size_t index,
                                                const Continuation& next, const Locals& locals, unsigned depth) {
    const CXCursor declaration = declared[index];
    const std::optional<CXCursor> lambda = closure_lambda(declaration);
    if (!lambda) {
        return reject("the lambda local '" + take(clang_getCursorSpelling(declaration)) +
                      "' is created from could not be read");
    }
    const CXCursor scope = inlines.empty() ? body_of(function) : body_of(inlines.back()->call_operator);
    if (std::optional<std::string> escape = closure_escape(scope, declaration)) {
        return reject(std::move(*escape));
    }
    for (const CXCursor block : unsafe_blocks_in(scope, invariant_prefix)) {
        if (named_declarations(block).contains(clang_hashCursor(declaration))) {
            return reject("closure '" + take(clang_getCursorSpelling(declaration)) +
                          "' is named inside the unsafe "
                          "block at line " +
                          std::to_string(presumed_location(clang_getCursorLocation(block)).line) +
                          ", which may change what it holds (SPEC.md CONSTRUCT-078, UNSAFE-003)");
        }
    }
    if (!clang_equalCursors(closure_owner(declaration), declaration))
        return lower_declaration(declared, index + 1, next, locals, depth);
    const std::expected<Captures, std::string> captures = captures_of(*lambda);
    if (!captures) {
        return reject(captures.error());
    }
    Locals declaring = locals;
    if (const auto operand = local_copy_operand(declaration)) {
        forget(declaration, declaring);
        const CXCursor source = closure_owner(clang_getCursorReferenced(*operand));
        const auto members = value_members(*captures, source);
        const auto destination = value_members(*captures, declaration);
        for (std::size_t slot = 0; slot < members.size(); ++slot) {
            const CapturedCopy& member = members[slot];
            const CXType written = clang_getCursorType(member.name);
            const CXType value = binds_reference(written) ? reference_value_type(written) : written;
            const Type type = convert_type(value, 0, ReferenceModel::Opaque, refinements);
            std::vector<std::vector<PlaceStep>> paths;
            if (scalar(type)) {
                paths.emplace_back();
            } else if (refines_an_object(type) || needs_destruction_plan(value) || has_mutable_member(value) ||
                       aggregates::user_provided_copy(value) || !aggregates::leaf_paths(type, {}, paths) ||
                       paths.empty()) {
                return reject("copying closure '" + take(clang_getCursorSpelling(source)) +
                              "' requires memberwise copies of tracked values (SPEC.md EXPR-029)");
            }
            for (const auto& path : paths) {
                const auto held = find_local(locals, member.copy, member_path(member, path));
                if (!held || !scalar(locals[*held].type) || !locals[*held].assigned || locals[*held].is_deref() ||
                    locals[*held].borrows || locals[*held].sequence || locals[*held].binder) {
                    return reject("copying closure '" + take(clang_getCursorSpelling(source)) +
                                  "' requires a current value of each scalar leaf (SPEC.md EXPR-029)");
                }
                const Local& original = locals[*held];
                Local copy{.declaration = declaration,
                           .version = original.version,
                           .type = original.type,
                           .path = member_path(destination[slot], path),
                           .spelling = original.spelling};
                copy.captured = true;
                copy.refinement_owed = copy.version;
                declaring.push_back(std::move(copy));
            }
        }
        return lower_declaration(declared, index + 1, next, declaring, depth);
    }
    if (std::optional<std::string> refused = make_copies(*lambda, *captures, declaring)) {
        return reject(std::move(*refused));
    }
    return make_initialized(
        *lambda, captures->initialized, 0, declaring,
        [&](const Locals& made) { return lower_declaration(declared, index + 1, next, made, depth); }, depth);
}

// The copies a lambda makes, as it is evaluated, of the variables it captures
// by copy: each holds what its variable holds here, the version current here,
// which no later write of the variable replaces. A copy of an object C++ copies
// memberwise holds each member so, and `*this` is the object as its class, and
// no class derived from it, holds it. Why one is not made, where it is not.
std::optional<std::string> BodyLowering::make_copies(CXCursor lambda, const Captures& captures, Locals& declaring) {
    for (const CapturedCopy& captured : captures.copied) {
        const std::string spelled = spelled_name(captured.name);
        const CXType written = clang_getCursorType(captured.name);
        const bool receiver = names_object(captured.name);
        if (receiver) {
            if (!signature.receiver.has_value() || initialized_members != nullptr ||
                clang_equalCursors(signature.receiver->record, captured.name) == 0) {
                return lambda_at(lambda) +
                       " captures '*this' where this body does not track that object whole, as in a constructor, "
                       "which is not modeled (SPEC.md CONSTRUCT-078)";
            }
            if (needs_destruction_plan(written)) {
                return lambda_at(lambda) + " captures '*this', of type '" + take(clang_getTypeSpelling(written)) +
                       "', whose destructor would run where the closure ends, which is not modeled (SPEC.md "
                       "CLASS-005, CONSTRUCT-078)";
            }
        }
        const CXType value_type = binds_reference(written) ? reference_value_type(written) : written;
        const Type type = convert_type(value_type, 0, ReferenceModel::Opaque, refinements);
        if (receiver || (type.kind == TypeKind::Value && aggregates::structural(type))) {
            if (const std::optional<std::string> user = aggregates::user_provided_copy(value_type)) {
                return lambda_at(lambda) + " captures '" + spelled + "' by copy, and " + *user +
                       " (SPEC.md CONSTRUCT-078)";
            }
            // A call may write such a member of the copy, and the next call
            // reads what it wrote.
            if (has_mutable_member(value_type)) {
                return lambda_at(lambda) + " captures '" + spelled +
                       "' by copy, which holds a 'mutable' member: what a call writes to it is kept for the next "
                       "call, which is not modeled (SPEC.md CONSTRUCT-078)";
            }
        }
        forget(captured.copy, declaring);
        Locals made;
        bool tracked = false;
        for (std::size_t index = declaring.size(); index > 0; --index) {
            const Local& entry = declaring[index - 1];
            if (clang_equalCursors(entry.declaration, captured.name) == 0 || entry.is_deref() ||
                entry.tracks_initialization || entry.fixes_indices || entry.bound_only) {
                continue;
            }
            tracked = true;
            // An element selected at a term is one of the elements copied.
            if (entry.has_symbolic_step() ||
                std::ranges::any_of(made, [&](const Local& copy) { return copy.path == entry.path; })) {
                continue;
            }
            const std::size_t storage = entry.referent.value_or(index - 1);
            if (storage >= declaring.size()) {
                return unmodeled_copy_message(lambda_at(lambda), spelled, type.spelling);
            }
            const Local& stored = declaring[storage];
            const bool member = !entry.path.empty() && (receiver || aggregates::structural(type)) &&
                                stored.type.kind != TypeKind::Unsupported;
            if (stored.is_deref() || stored.sequence.has_value() || stored.binder.has_value() ||
                entry.binder.has_value() || entry.borrows.has_value() ||
                (!member && !(entry.path.empty() && modeled(stored.type)))) {
                return unmodeled_copy_message(lambda_at(lambda), spelled, type.spelling);
            }
            if (std::optional<std::string> stale = bridge::stale_borrow(declaring, index - 1)) {
                return stale;
            }
            if (!stored.assigned) {
                return lambda_at(lambda) + " captures '" + spelled +
                       "' by copy where it may not hold a value yet, which is not modeled (SPEC.md "
                       "DEFINEDBEHAVIOR-010)";
            }
            Local copy{.declaration = captured.copy,
                       .version = stored.version,
                       .type = stored.type,
                       .path = entry.path,
                       .spelling = entry.spelling};
            copy.read_only = stored.read_only;
            copy.refinement_owed = copy.version;
            copy.captured = true;
            made.push_back(std::move(copy));
        }
        if (!tracked) {
            // A parameter this body never writes holds what it was passed
            // throughout, so the copy holds that, and the body reads it as the
            // parameter it is.
            if (clang_getCursorKind(captured.name) == CXCursor_ParmDecl &&
                signature.position_of(captured.name).has_value()) {
                continue;
            }
            if (!scalar(type)) {
                return unmodeled_copy_message(lambda_at(lambda), spelled, take(clang_getTypeSpelling(written)));
            }
            return lambda_at(lambda) + " captures '" + spelled +
                   "' by copy, which this body does not track (SPEC.md CONSTRUCT-078)";
        }
        declaring.insert(declaring.end(), std::make_move_iterator(made.rbegin()), std::make_move_iterator(made.rend()));
        // While the body runs, the variable goes by the copy's declaration, and
        // what may reach it, and what it owes, is what it was.
        const unsigned name = clang_hashCursor(captured.name);
        const unsigned copy = clang_hashCursor(captured.copy);
        if (receiver) {
            // The caller may reach the object itself by any name it has for it.
            escaped.insert({name, copy});
            unconfined.insert({name, copy});
        }
        if (escaped.contains(name)) {
            escaped.insert(copy);
        }
        if (unconfined.contains(name)) {
            unconfined.insert(copy);
        }
        const auto refined = std::ranges::find_if(refined_objects, [&](const RefinedObject& object) {
            return clang_equalCursors(object.declaration, captured.name) != 0;
        });
        if (refined != refined_objects.end()) {
            register_refined_object(captured.copy, Type(refined->type));
        }
    }
    return std::nullopt;
}

// The variables a lambda's init-captures declare from `index` on, each
// initialized here, where the closure is created, as a local of its type is,
// then `rest`. Only the lambda's body names one.
std::optional<Expr> BodyLowering::make_initialized(CXCursor lambda, const std::vector<CXCursor>& variables,
                                                   std::size_t index, const Locals& locals, const Branch& rest,
                                                   unsigned depth) {
    if (index == variables.size()) {
        return rest(locals);
    }
    const CXCursor variable = variables[index];
    if (binds_reference(clang_getCursorType(variable))) {
        return make_reference(
            lambda, variable, locals,
            [&](const Locals& made) { return make_initialized(lambda, variables, index + 1, made, rest, depth); },
            depth);
    }
    const std::string spelled = take(clang_getCursorSpelling(variable));
    const Type type = convert_type(clang_getCursorType(variable), 0, ReferenceModel::Opaque, refinements);
    if (!modeled(type)) {
        return reject(lambda_at(lambda) + " declares init-capture '" + spelled + "' of type '" + type.spelling +
                      "'; an init-capture is modeled for an integer, a floating value, 'bool', an enumeration or an "
                      "object tracked member by member only (SPEC.md CONSTRUCT-078)");
    }
    Locals declaring = locals;
    forget(variable, declaring);
    const Branch following = [&](const Locals& made) {
        return make_initialized(lambda, variables, index + 1, made, rest, depth);
    };
    if (!scalar(type)) {
        return lower_object(variable, spelled, type, declaring, following, depth);
    }
    const auto capture = [&](Locals state, Expr value) -> std::optional<Expr> {
        if (!std::holds_alternative<Unsupported>(value.node) && !same_modeled_value(type, value.type)) {
            return reject(lambda_at(lambda) + " initializes init-capture '" + spelled +
                          "' in a way that is not modeled (SPEC.md CONSTRUCT-078)");
        }
        const std::uint32_t version = next_version++;
        const std::size_t entry = state.size();
        Local member{.declaration = variable, .version = version, .type = type, .spelling = spelled};
        member.captured = true;
        member.refinement_owed = version;
        valid_versions.insert(version);
        state.push_back(std::move(member));
        std::optional<Expr> body = following(state);
        if (!body)
            return std::nullopt;
        return bind(version, place_of(state, entry), std::move(value), std::move(*body), variable, type);
    };
    const auto initializer = clang_Cursor_getVarDeclInitializer(variable);
    // EXPR-029. The update runs once at construction. The same update
    // path as in a statement yields the value before or after its write.
    if (const auto step = capture_update(initializer))
        return update_then(*step, declaring, capture);
    std::vector<std::size_t> invalidated;
    std::optional<Expr> value = evaluate(initializer, declaring, invalidated);
    if (!value)
        return std::nullopt;
    if (!invalidated.empty())
        return reject(lambda_at(lambda) + " initializes init-capture '" + spelled +
                      "' in a way that is not modeled (SPEC.md CONSTRUCT-078)");
    return capture(std::move(declaring), std::move(*value));
}

// The reference an init-capture `&r = e` declares, bound here to the storage
// `e` names, as a reference local is, then `rest`: whatever a call writes
// through it is written there, for its caller as for the body (C++
// [expr.prim.lambda.capture], SPEC.md 12.9).
std::optional<Expr> BodyLowering::make_reference(CXCursor lambda, CXCursor variable, const Locals& locals,
                                                 const Branch& rest, unsigned depth) {
    const std::string spelled = take(clang_getCursorSpelling(variable));
    const CXType referred = reference_value_type(clang_getCursorType(variable));
    Type type = convert_type(referred, 0, ReferenceModel::Opaque, refinements);
    if (!modeled(type)) {
        return reject(lambda_at(lambda) + " declares init-capture '&" + spelled + "', a reference to '" +
                      type.spelling +
                      "'; one is modeled to an integer, a floating value, 'bool', an enumeration or an object tracked "
                      "member by member only (SPEC.md CONSTRUCT-078)");
    }
    Locals declaring = locals;
    forget(variable, declaring);
    if (!scalar(type)) {
        const std::optional<BoundObject> bound = bound_object(variable);
        if (!bound || bound->selected()) {
            return reject(untracked_capture_message(lambda_at(lambda), spelled));
        }
        return lower_object_reference(variable, spelled, type, declaring, rest, depth);
    }
    if (refinements != nullptr) {
        auto refined = value_refinements(variable, *refinements);
        if (!refined) {
            return reject(std::move(refined.error().message));
        }
        type.refinements = std::move(*refined);
    }
    const std::optional<std::size_t> referent =
        tracked_place(clang_Cursor_getVarDeclInitializer(variable), declaring, signature);
    const auto followed = [](const Local& storage) {
        return !storage.is_deref() && !storage.has_symbolic_step() && !storage.sequence.has_value() &&
               !storage.formed_at.has_value() && !storage.borrows.has_value() && !storage.binder.has_value();
    };
    if (!referent || !followed(declaring[*referent])) {
        return reject(untracked_capture_message(lambda_at(lambda), spelled));
    }
    if (!same_modeled_value(type, declaring[*referent].type)) {
        return reject("reference binding changes the modeled value type");
    }
    declaring.push_back(Local{
        .declaration = variable, .version = next_version++, .type = type, .referent = referent, .spelling = spelled});
    return rest(declaring);
}

// A call of a lambda, its body lowered where the call stands (SPEC.md
// EXPR-029). Its arguments are evaluated where the caller stands; then its
// parameters are bound, its copies come into view, and its body runs, each
// return resuming the caller with the value it returns.
std::optional<Expr> BodyLowering::lower_closure_call(CXCursor cursor, const Locals& locals, unsigned depth,
                                                     const Resume& resume) {
    if (!executable_state) {
        return reject(kSpecificationLambda);
    }
    const std::optional<ClosureCall> call = closure_call(cursor);
    if (!call) {
        return reject("the lambda this call runs could not be resolved");
    }
    const CXCursor callee = call->call_operator;
    const std::string called = lambda_at(call->lambda);
    if (inlines.size() >= kMaxInlinedLambdas) {
        return reject("calls of lambdas nested more than " + std::to_string(kMaxInlinedLambdas) +
                      " deep are not modeled");
    }
    if (const std::optional<std::string> alive = alive_destroyed(locals)) {
        return reject(called + " is called while local '" + *alive +
                      "', whose destructor this body runs, is alive, which is not modeled (SPEC.md CLASS-005, "
                      "CONSTRUCT-078)");
    }
    const std::expected<Captures, std::string> captures = captures_of(call->lambda);
    if (!captures) {
        return reject(captures.error());
    }
    if (std::optional<std::string> refused = unmodeled_lambda(callee, *captures, invariant_prefix)) {
        return reject(std::move(*refused));
    }
    if (const std::optional<CXCursor> destroyed = destroyed_local(body_of(callee), *this, 0)) {
        return reject(called + " declares local '" + take(clang_getCursorSpelling(*destroyed)) +
                      "', whose destructor would run where its body ends, which is not modeled where a lambda is "
                      "called (SPEC.md CLASS-005, CONSTRUCT-078)");
    }
    Type result = convert_type(clang_getCursorResultType(callee), 0, ReferenceModel::Opaque, refinements);
    if (binds_reference(clang_getCursorResultType(callee)) || returns_closure(callee) ||
        (result.kind != TypeKind::Void && !modeled(result))) {
        return reject(called + " returns '" + result.spelling +
                      "'; a lambda is modeled where it returns an integer, 'bool', an enumeration, an object tracked "
                      "member by member or nothing (SPEC.md CONSTRUCT-078)");
    }
    if (refinements != nullptr && result.kind != TypeKind::Void) {
        auto refined = refinements_of(callee, clang_getCursorResultType(callee), *refinements);
        if (!refined) {
            return reject(std::move(refined.error().message));
        }
        result.refinements = std::move(*refined);
    }
    if (static_cast<std::size_t>(clang_Cursor_getNumArguments(callee)) != call->arguments.size()) {
        return reject("the arguments of the call of " + called + " could not be matched to its parameters");
    }
    // A lambda called where it is written is created here, so its copies are
    // the values here.
    Locals created = locals;
    const bool immediate = clang_Cursor_isNull(call->closure) != 0;
    if (immediate) {
        if (std::optional<std::string> refused = make_copies(call->lambda, *captures, created)) {
            return reject(std::move(*refused));
        }
    }
    if (const std::optional<CXCursor> aliased = copied_by_another_name(*call, *captures)) {
        return reject(called + " captures '" + spelled_name(*aliased) + "' by copy and names the " +
                      (names_object(*aliased) ? "object" : "variable") +
                      " itself through a reference or a structured binding, which is not modeled (SPEC.md "
                      "CONSTRUCT-078)");
    }
    // The body runs with its parameters bound and its copies in view.
    const Branch run = [&](const Locals& bound) -> std::optional<Expr> {
        Locals inner = bound;
        InlineFrame frame;
        frame.call = cursor;
        frame.lambda = call->lambda;
        frame.call_operator = callee;
        frame.result = result;
        frame.caller_type = result_type;
        frame.resume = &resume;
        frame.locals_outside = locals.size();
        frame.loops_outside = frames.size();
        frame.switches_outside = switch_frames.size();
        // A mutable closure keeps its members between calls. Give their
        // writes, including writes through an alias, ordinary local storage
        // semantics. Leaving the call exchanges names, never versions.
        const bool writable = captures->may_write_copies(callee);
        if (local_copy_operand(call->closure)) {
            frame.copies = value_members(*captures, call->closure);
            for (const CapturedCopy& member : frame.copies) {
                bool found = false;
                for (Local& entry : inner) {
                    if (clang_equalCursors(entry.declaration, member.copy) != 0 && in_member(entry, member)) {
                        entry.captured = !writable;
                        found = true;
                    }
                }
                if (!found) {
                    return reject(called + " has no live copy of '" + spelled_name(member.name) + "'");
                }
            }
        } else {
            if (writable) {
                for (Local& entry : inner) {
                    const auto names = [&](CXCursor name) {
                        return clang_equalCursors(entry.declaration, name) != 0;
                    };
                    if (std::ranges::any_of(captures->initialized, names) ||
                        std::ranges::any_of(captures->copied,
                                            [&](const CapturedCopy& copy) { return names(copy.copy); })) {
                        entry.captured = false;
                    }
                }
            }
            for (const CapturedCopy& captured : captures->copied) {
                if (holds(inner, captured.copy)) {
                    frame.copies.push_back(captured);
                } else if (writable || clang_getCursorKind(captured.name) != CXCursor_ParmDecl ||
                           !signature.position_of(captured.name).has_value() || holds(inner, captured.name)) {
                    return reject(called + " captures '" + spelled_name(captured.name) +
                                  "' by copy, and its copy is not modeled here (SPEC.md CONSTRUCT-078)");
                }
            }
        }
        // A name in the body means what it meant where the lambda is written: a
        // copy of a lambda around it there, and otherwise the variable itself,
        // never the copy of a lambda this call merely stands in.
        for (InlineFrame* around : std::views::reverse(inlines)) {
            if (around->in_view && !written_inside(call->lambda, around->lambda)) {
                exchange_copies(around->copies, inner);
                around->in_view = false;
                frame.set_aside.push_back(around);
            }
        }
        exchange_copies(frame.copies, inner);
        frame.in_view = true;
        const std::vector<CXCursor> statements = children_of(body_of(callee));
        Continuation end;
        end.inlined = &frame;
        const Continuation start{&end, &statements, 0};
        std::swap(chosen_arms, frame.arms);
        result_type = result;
        inlines.push_back(&frame);
        std::optional<Expr> lowered = lower_statements(start, inner, depth + 1);
        inlines.pop_back();
        result_type = frame.caller_type;
        std::swap(chosen_arms, frame.arms);
        for (InlineFrame* around : frame.set_aside) {
            around->in_view = true;
        }
        return lowered;
    };
    // A named closure already holds its initializers. An immediate one
    // introduces them once, in the scope of this call (EXPR-029). C++ does not
    // order the arguments among themselves; the body runs after all of them.
    const Branch invoke = [&](const Locals& made) -> std::optional<Expr> {
        Locals state = made;
        if (!begin_unordered(cursor, cursor, state, Parts::Operands)) {
            return std::nullopt;
        }
        return bind_arguments(*call, 0, state, run, depth);
    };
    if (immediate && !captures->initialized.empty()) {
        return make_initialized(call->lambda, captures->initialized, 0, created, invoke, depth);
    }
    return invoke(created);
}

// The parameters of the lambda `call` runs from `position` on, each bound to
// its argument, evaluated where the caller stands before the body runs, then
// `rest`: one by value is a new object holding it, and one by reference binds
// the storage it names (C++ [expr.call], SPEC.md 12.9).
std::optional<Expr> BodyLowering::bind_arguments(const ClosureCall& call, unsigned position, const Locals& locals,
                                                 const Branch& rest, unsigned depth) {
    if (position == call.arguments.size()) {
        return rest(locals);
    }
    const CXCursor callee = call.call_operator;
    const std::string called = lambda_at(call.lambda);
    const CXCursor parameter = clang_Cursor_getArgument(callee, position);
    const CXCursor argument = call.arguments[position];
    const std::string spelled = take(clang_getCursorSpelling(parameter));
    const CXType written = clang_getCursorType(parameter);
    const bool reference = binds_reference(written);
    const CXType value_type = reference ? reference_value_type(written) : written;
    Type type = convert_type(value_type, 0, ReferenceModel::Opaque, refinements);
    if (!modeled(type)) {
        return reject(unmodeled_parameter_message(called, spelled, take(clang_getTypeSpelling(written))));
    }
    const bool defaulted = is_default_argument(argument);
    if (reference && defaulted) {
        return reject("the default argument of reference " + default_owner(callee, position) +
                      " binds storage this call does not name, which is not modeled (SPEC.md R.16)");
    }
    const Branch following = [&](const Locals& bound) {
        return bind_arguments(call, position + 1, bound, rest, depth);
    };
    if (!scalar(type)) {
        if (defaulted) {
            return reject("the default argument of " + default_owner(callee, position) +
                          " is an object, which is not modeled (SPEC.md R.16)");
        }
        return bind_object(parameter, argument, type, called, locals, following, depth);
    }
    if (refinements != nullptr) {
        auto refined = value_refinements(parameter, *refinements);
        if (!refined) {
            return reject(std::move(refined.error().message));
        }
        type.refinements = std::move(*refined);
    }
    Locals inner = locals;
    if (reference && !is_prvalue(argument)) {
        const std::optional<std::size_t> referent = tracked_place(argument, inner, signature);
        if (!referent) {
            return reject(untracked_binding_message(called, spelled));
        }
        if (!same_modeled_value(type, inner[*referent].type)) {
            return reject("reference binding changes the modeled value type");
        }
        inner.push_back(Local{.declaration = parameter,
                              .version = next_version++,
                              .type = type,
                              .referent = referent,
                              .spelling = spelled});
        return following(inner);
    }
    // A default argument is evaluated where the call stands, as if the caller
    // had written it, with none of the caller's names in scope (SPEC.md R.16;
    // C++ [dcl.fct.default]).
    std::vector<std::size_t> invalidated;
    std::optional<Expr> value = defaulted ? std::optional<Expr>(lower_default_argument(
                                                call.call, callee, position, argument, signature, inner, depth))
                                          : evaluate(argument, inner, invalidated);
    if (!value) {
        return std::nullopt;
    }
    if (!invalidated.empty()) {
        return reject("an argument of the call of " + called +
                      " calls a function that writes storage, which is not modeled inside a lambda's call; call "
                      "it in a statement of its own");
    }
    if (!std::holds_alternative<Unsupported>(value->node) && !same_modeled_value(type, value->type)) {
        return reject(conversion_message(value->type.spelling, spelled, called));
    }
    const std::uint32_t version = next_version++;
    const std::size_t entry = inner.size();
    // The parameter holds the argument where its type admits it, which the
    // binding owes (SPEC.md REFINEOBL-002).
    valid_versions.insert(version);
    inner.push_back(Local{.declaration = parameter, .version = version, .type = type, .spelling = spelled});
    std::optional<Expr> body = following(inner);
    if (!body) {
        return std::nullopt;
    }
    return bind(version, place_of(inner, entry), std::move(*value), std::move(*body), call.call, type);
}

// A parameter of class or array type. By value it is an object of its own,
// initialized from the argument as a local is from its initializer, and so is
// one by reference that binds a temporary (C++ [class.temporary]). Otherwise a
// reference is one name more for each leaf of the object it binds, so a write
// through it is a write of that object, which owes what its own declaration
// states.
std::optional<Expr> BodyLowering::bind_object(CXCursor parameter, CXCursor argument, const Type& type,
                                              const std::string& called, const Locals& locals, const Branch& rest,
                                              unsigned depth) {
    const std::string spelled = take(clang_getCursorSpelling(parameter));
    const CXType written = clang_getCursorType(parameter);
    if (provided_construction(argument).has_value()) {
        return reject("parameter '" + spelled + "' of " + called +
                      " is initialized by a constructor the program provides, which is not modeled in a lambda's "
                      "call; declare the object as a local and pass it (SPEC.md CONSTRUCT-078)");
    }
    if (!binds_reference(written) || binds_temporary(argument)) {
        const Branch bound = [&](const Locals& declaring) {
            Locals state = declaring;
            if (held_where_made(parameter, argument, state)) {
                keep_object(parameter, state);
            }
            return rest(state);
        };
        return lower_object(parameter, spelled, type, locals, bound, depth, argument);
    }
    const CXType referred = reference_value_type(written);
    if (refinements != nullptr) {
        auto refined = value_refinements(parameter, *refinements);
        if (!refined) {
            return reject(std::move(refined.error().message));
        }
        if (!refined->empty()) {
            return reject("reference parameter '" + spelled + "' of " + called +
                          " states a refinement of the object it binds, which is not modeled; take the object by "
                          "value (SPEC.md Annex I.6)");
        }
    }
    Locals inner = locals;
    if (const auto group = aggregates::argument_group(argument, referred, locals, frame_of(signature))) {
        const std::size_t within = group->prefix.size();
        // An element of an array is also named by an index that is a term, as a
        // place of the parameter this body could not tell from the object's.
        const bool followed = !group->base.has_value() && group->others.empty() && group->terms.empty() &&
                              std::ranges::all_of(group->leaves, [&](std::size_t leaf) {
                                  return std::all_of(locals[leaf].path.begin() + static_cast<std::ptrdiff_t>(within),
                                                     locals[leaf].path.end(), [](const PlaceStep& step) {
                                                         return step.kind == PlaceStep::Kind::Field;
                                                     });
                              });
        if (!followed) {
            return reject("reference parameter '" + spelled + "' of " + called +
                          " binds a base of an object, or an object that is or holds an array, which is not modeled; "
                          "capture the object by reference instead (SPEC.md CONSTRUCT-078)");
        }
        for (const std::size_t leaf : group->leaves) {
            std::vector<PlaceStep> path(locals[leaf].path.begin() + static_cast<std::ptrdiff_t>(within),
                                        locals[leaf].path.end());
            std::string name = aggregates::spelled_access(parameter, path);
            inner.push_back(Local{.declaration = parameter,
                                  .version = next_version++,
                                  .type = locals[leaf].type,
                                  .referent = leaf,
                                  .path = std::move(path),
                                  .spelling = std::move(name)});
        }
        return rest(inner);
    }
    // An object this body reads as one whole value, which nothing here writes.
    if (const std::optional<std::size_t> whole = tracked_place(argument, locals, signature);
        whole.has_value() && same_modeled_value(type, locals[*whole].type)) {
        inner.push_back(Local{.declaration = parameter,
                              .version = next_version++,
                              .type = locals[*whole].type,
                              .referent = whole,
                              .spelling = spelled});
        return rest(inner);
    }
    // A parameter no place of which this body tracks is one nothing in it
    // writes, so an object holding its value is what the reference reads.
    const std::optional<ResolvedAccess> access = resolve_access(bridge::handed_object(argument));
    if (access && !access->dereferenced && !access->receiver && !source::may_write(passing_of(written)) &&
        signature.position_of(access->declaration).has_value() && !holds(locals, access->declaration)) {
        return lower_object(parameter, spelled, type, locals, rest, depth, argument);
    }
    return reject(untracked_binding_message(called, spelled));
}

// The lambda's body left by a return, or by reaching its end: its copies leave
// view, its parameters and locals end with it, and the caller resumes with the
// value it returned, which the call's result type admits (SPEC.md
// REFINEOBL-002). A return inside a loop or a `switch` of the body leaves it:
// the caller resumes in the loops and the switches the call stands in.
std::optional<Expr> BodyLowering::leave_closure(Expr value, const Locals& locals, CXCursor at) {
    InlineFrame& frame = *inlines.back();
    // What an object of the body was left holding is owed of it before the
    // object ends.
    const auto pending = unowed_objects(locals);
    if (!pending) {
        return reject(pending.error());
    }
    if (std::ranges::any_of(
            *pending, [&](const ObjectLevel& level) { return written_inside(level.declaration, frame.lambda); })) {
        return owing_objects(locals, at,
                             [&](const Locals& settled) { return leave_closure(std::move(value), settled, at); });
    }
    Locals after = locals;
    exchange_copies(frame.copies, after);
    end_body_of(frame, after);
    for (InlineFrame* around : std::views::reverse(frame.set_aside)) {
        exchange_copies(around->copies, after);
        around->in_view = true;
    }
    const bool valued = frame.result.kind != TypeKind::Void;
    const std::uint32_t version = next_version++;
    const std::string spelling = "the value " + lambda_at(frame.call_operator) + " returns";
    Expr returned = value;
    if (valued) {
        // The caller reads the value where it called the lambda.
        returned.type = frame.result;
        returned.location = presumed_location(clang_getCursorLocation(frame.call));
        returned.node = PlaceRef{version, anonymous_place(spelling)};
        valid_versions.insert(version);
    }
    const std::vector<const LoopFrame*> loops = frames;
    const std::vector<const SwitchFrame*> switches = switch_frames;
    frames.resize(std::min(frames.size(), frame.loops_outside));
    switch_frames.resize(std::min(switch_frames.size(), frame.switches_outside));
    inlines.pop_back();
    std::swap(chosen_arms, frame.arms);
    result_type = frame.caller_type;
    std::optional<Expr> rest = (*frame.resume)(after, std::move(returned));
    result_type = frame.result;
    std::swap(chosen_arms, frame.arms);
    inlines.push_back(&frame);
    for (InlineFrame* around : frame.set_aside) {
        around->in_view = false;
    }
    frames = loops;
    switch_frames = switches;
    if (!rest || !valued) {
        return rest;
    }
    return bind(version, anonymous_place(spelling), std::move(value), std::move(*rest), at, frame.result);
}

} // namespace cppl::clangbridge::detail

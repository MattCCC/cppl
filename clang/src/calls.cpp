#include "access.hpp"
#include "aggregate_values.hpp"
#include "call_objects.hpp"
#include "continuation.hpp"
#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/source/storage.hpp"
#include "default_arguments.hpp"
#include "distinct_objects.hpp"
#include "expressions.hpp"
#include "library_functions.hpp"
#include "lowering.hpp"
#include "out_parameters.hpp"
#include "places.hpp"
#include "pointee_values.hpp"
#include "receiver_steps.hpp"
#include "sequences.hpp"
#include "signature.hpp"
#include "smart_pointers.hpp"
#include "statements.hpp"
#include "sum_types.hpp"
#include "types.hpp"
#include "unsafe.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <set>
#include <string>
#include <utility>
#include <variant>
#include <vector>

// A call in a verified body (SPEC.md CLASS-011, VERIFIED-030 to VERIFIED-041,
// RFC 0020 §7): a full expression evaluated once, the storage it hands its
// callee by reference, by pointer, as a view or as a data pointer, and the
// post-call versions it leaves to that storage and to whatever may alias it.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::strip_parens;
using bridge::take;

namespace {

// The base class an argument hands a derived object on as, for a diagnostic.
std::string handed_base(CXCursor argument) {
    return take(clang_getTypeSpelling(clang_getUnqualifiedType(clang_getCanonicalType(clang_getCursorType(argument)))));
}

} // namespace

std::optional<BodyLowering::HandedStorage> BodyLowering::handed_storage(CXCursor argument, const Locals& state) const {
    CXCursor stripped = strip_parens(argument);
    if (clang_getCursorKind(stripped) == CXCursor_CXXFunctionalCastExpr) {
        stripped = strip_parens(bridge::cast_operand(stripped).value_or(stripped));
    }
    if (const std::optional<SequenceCall> call = sequence_call(stripped)) {
        if (call->constructor && source::is_sequence_view(call->family) && call->arguments.size() == 1) {
            if (const std::optional<std::size_t> root = owning_root(call->arguments.front(), state)) {
                return HandedStorage{root, std::nullopt, call->family};
            }
            // A span passed by value is a copy of a span local or
            // parameter, and hands on the storage that one designates.
            return handed_storage(call->arguments.front(), state);
        }
        if (!call->constructor && call->name == "data" && source::is_sequence(call->family)) {
            stripped = strip_parens(call->object);
        } else {
            return std::nullopt;
        }
    }
    if (clang_getCursorKind(stripped) != CXCursor_DeclRefExpr) {
        return std::nullopt;
    }
    const CXCursor declaration = clang_getCursorReferenced(stripped);
    if (const auto binding = find_binding(state, declaration)) {
        const std::size_t storage = state[*binding].referent.value_or(*binding);
        const std::optional<Local::Sequence>& held = state[storage].sequence;
        if (!held.has_value()) {
            return std::nullopt;
        }
        return HandedStorage{held->views.value_or(storage), std::nullopt, held->kind};
    }
    const Type type = convert_type(clang_getCursorType(declaration));
    if (source::is_sequence_view(type.representation.kind) && std::ranges::any_of(parameters, [&](CXCursor candidate) {
            return clang_equalCursors(candidate, declaration);
        })) {
        return HandedStorage{std::nullopt, declaration, type.representation.kind};
    }
    return std::nullopt;
}

// What a verified call owes for the container storage it hands its callee
// as a span or a data pointer (RFC 0020 §7, SPEC.md STDMODEL-016,
// STDMODEL-017).
//
// The storage a capability designates must not be element storage of a
// container the callee may reallocate: a callee may keep reading a span
// while it appends to a vector it holds by reference only because the two
// are proved apart here. A callee that may write through what it is handed
// leaves the elements unknown afterwards, and could store an unrefined value
// in a refined container, so that is refused.
std::optional<std::string> BodyLowering::view_arguments(CXCursor call, const std::vector<CXCursor>& formals,
                                                        Locals& state, std::vector<std::size_t>& invalidated,
                                                        std::vector<std::size_t>& written_roots, bool unsafe_callee) {
    const CXCursor callee = clang_getCursorReferenced(call);
    // The containers the callee receives by mutable reference, or by any
    // reference when its unsafe code may write through one, and so may
    // reallocate (TRUST.md TCB-UNSAFE-004).
    std::vector<std::size_t> reallocatable;
    for (std::size_t index = 0; index < formals.size(); ++index) {
        const source::ParameterPassing passing = passing_of(clang_getCursorType(formals[index]));
        if (!source::may_write(passing) && !(unsafe_callee && source::aliases_storage(passing))) {
            continue;
        }
        if (const auto root = owning_root(call_argument(call, callee, static_cast<unsigned>(index)), state)) {
            reallocatable.push_back(*root);
        }
    }
    std::vector<CXCursor> written_span_parameters;
    for (std::size_t index = 0; index < formals.size(); ++index) {
        const CXCursor argument = call_argument(call, callee, static_cast<unsigned>(index));
        const CXType written = clang_getCanonicalType(clang_getCursorType(formals[index]));
        const Type formal = convert_type(written);
        const bool span = source::is_sequence_view(formal.representation.kind);
        const bool pointer = written.kind == CXType_Pointer;
        if (!span && !pointer) {
            continue;
        }
        const std::optional<HandedStorage> handed = handed_storage(argument, state);
        if (!handed) {
            continue;
        }
        library_models.insert(handed->family);
        // Whether the callee may write the elements through it: a span of
        // non-const elements, or a pointer to non-const, or to elements with
        // a `mutable` member.
        const CXType element = span ? clang_Type_getTemplateArgumentAsType(written, 0) : clang_getPointeeType(written);
        const bool writes =
            formal.representation.kind != source::RepresentationKind::StringView && grants_write(element);
        if (handed->root.has_value()) {
            const std::size_t root = *handed->root;
            for (const std::size_t other : reallocatable) {
                if (other == root || may_alias(state[other], state[root])) {
                    return "'" + state[root].spelling + "' is handed to '" +
                           qualified_name_of(clang_getCursorReferenced(call)) +
                           "' as a view or data pointer and, in the same call, by a reference through which the "
                           "callee may reallocate it; the storage a capability designates must not be storage "
                           "the callee can replace (SPEC.md STDMODEL-016)";
                }
            }
            if (!writes && unsafe_callee) {
                // A view of `const` elements whose callee's unsafe code may
                // write through it: every element place of the container is
                // unknown after the call, as one a written view reaches, and
                // a content invariant could not be kept.
                if (const auto& held = *state[root].sequence; !held.element.refinements.empty()) {
                    return "the elements of '" + state[root].spelling + "' are handed to '" +
                           qualified_name_of(clang_getCursorReferenced(call)) +
                           "', whose unsafe code may write them, and nothing obliges it to write values "
                           "satisfying '" +
                           state[root].sequence->element.refinements.front().name + "' (TRUST.md TCB-UNSAFE-004)";
                }
                for (std::size_t other = 0; other < state.size(); ++other) {
                    if (state[other].referent.has_value() || !state[other].formed_at.has_value() ||
                        state[other].formed_at->root != root) {
                        continue;
                    }
                    state[other].version = next_version++;
                    invalidated.push_back(other);
                    for (const std::size_t aliased : invalidate_aliases(other, state)) {
                        invalidated.push_back(aliased);
                    }
                }
                continue;
            }
            if (!writes) {
                continue;
            }
            if (!state[root].sequence->element.refinements.empty()) {
                return "the elements of '" + state[root].spelling +
                       "' are handed to a callee that may write them, and nothing obliges it to write values "
                       "satisfying '" +
                       state[root].sequence->element.refinements.front().name + "'";
            }
            for (const std::size_t other : written_roots) {
                if (root == other || may_alias(state[root], state[other])) {
                    return "'" + state[root].spelling + "' is handed to '" +
                           qualified_name_of(clang_getCursorReferenced(call)) +
                           "' through two views or data pointers the callee may write; one storage written "
                           "through two arguments of one call has no single post-state (SPEC.md STDMODEL-017)";
                }
            }
            written_roots.push_back(root);
            // Every element place of the container is unknown after the
            // call; the container's length is not, since no element write
            // changes it.
            for (std::size_t other = 0; other < state.size(); ++other) {
                if (state[other].referent.has_value() || !state[other].formed_at.has_value() ||
                    state[other].formed_at->root != root) {
                    continue;
                }
                state[other].version = next_version++;
                invalidated.push_back(other);
                for (const std::size_t aliased : invalidate_aliases(other, state)) {
                    invalidated.push_back(aliased);
                }
            }
        } else if (handed->span_parameter.has_value() && (writes || unsafe_callee)) {
            if (writes && std::ranges::any_of(written_span_parameters, [&](CXCursor written_parameter) {
                    return clang_equalCursors(written_parameter, *handed->span_parameter) != 0;
                })) {
                return "span parameter '" + take(clang_getCursorSpelling(*handed->span_parameter)) +
                       "' is handed to '" + qualified_name_of(clang_getCursorReferenced(call)) +
                       "' twice as a view the callee may write; one storage written through two arguments of "
                       "one call has no single post-state (SPEC.md STDMODEL-017)";
            }
            if (writes) {
                written_span_parameters.push_back(*handed->span_parameter);
            }
            for (std::size_t other = 0; other < state.size(); ++other) {
                if (state[other].referent.has_value() ||
                    clang_equalCursors(state[other].declaration, *handed->span_parameter) == 0 ||
                    state[other].path.empty()) {
                    continue;
                }
                state[other].version = next_version++;
                invalidated.push_back(other);
                for (const std::size_t aliased : invalidate_aliases(other, state)) {
                    invalidated.push_back(aliased);
                }
            }
        }
    }
    return std::nullopt;
}

// Evaluate a full expression once, then advance the storage touched by its
// call. The continuation sees only these post-call versions.
std::optional<Expr> BodyLowering::evaluate(CXCursor cursor, Locals& state, std::vector<std::size_t>& invalidated,
                                           const CallObject* retained) {
    // A value an earlier step yielded for this operand, recorded on it as it
    // is written, conversions included, is that value.
    if (const ChosenArm* chosen = chosen_for(chosen_arms, cursor); chosen != nullptr && !chosen->arm) {
        chosen->read = true;
        return chosen->constant;
    }
    const auto read_through = [](CXCursor read) {
        while (const std::optional<CXCursor> inner = bridge::enclosed_operand(read)) {
            if (!same_modeled_value(convert_type(clang_getCursorType(read)), convert_type(clang_getCursorType(*inner))))
                break;
            read = *inner;
        }
        // A copy or a move C++ defines memberwise is the value it copies, so
        // what is evaluated is that value: the call whose effects follow, when
        // it is one (TRUST.md TCB-AGGREGATE-001).
        return aggregates::copied_value(read);
    };
    cursor = read_through(cursor);
    // The arm this route takes of a selection is read as it is written there,
    // through its own copy, and may be a selection the route took an arm of.
    for (const ChosenArm* chosen = chosen_for(chosen_arms, cursor); chosen != nullptr;
         chosen = chosen_for(chosen_arms, cursor)) {
        chosen->read = true;
        if (!chosen->arm)
            return chosen->constant;
        cursor = read_through(*chosen->arm);
    }
    // EXPR-022. A direct field selection on a record returned by value
    // has just one operand. Evaluate the call as a full step, including
    // its writes, then project from that result without replaying it.
    // Do not lift an operand past a sibling or through a conversion.
    if (clang_getCursorKind(cursor) == CXCursor_MemberRefExpr &&
        clang_getCursorKind(clang_getCursorReferenced(cursor)) == CXCursor_FieldDecl) {
        const auto parts = children_of(cursor);
        if (parts.size() == 1 && !chosen_for(chosen_arms, parts.front())) {
            const CXCursor subject = read_through(parts.front());
            if (clang_getCursorKind(subject) == CXCursor_CallExpr &&
                clang_getCanonicalType(clang_getCursorResultType(resolved_callee(subject))).kind == CXType_Record) {
                auto result = evaluate(subject, state, invalidated);
                if (!result)
                    return std::nullopt;
                chosen_arms.push_back(ChosenArm{parts.front(), std::nullopt, std::move(*result), true, false, true});
                Expr member = build_expression(cursor, signature, state, 0);
                const bool projected = chosen_arms.back().read;
                chosen_arms.pop_back();
                if (!projected)
                    return reject("the member selection did not read the value returned by the call");
                return runtime_value(std::move(member), signature.clause);
            }
        }
    }
    // Calls running unsafe code that the operands make run before the call this
    // expression is, in no order against what else the operands evaluate
    // (unsafe_calls.cpp).
    const bool last = !state.evaluates_more();
    if (!begin_unordered(cursor, cursor, state) || !form_places(cursor, state)) {
        return std::nullopt;
    }
    auto transfer = scalar_transfer(cursor, signature, state);
    Expr value =
        runtime_value(transfer ? std::move(*transfer) : build_expression(cursor, signature, state, 0, true, retained),
                      signature.clause);
    if (last && !end_unordered(state)) {
        return std::nullopt;
    }
    const auto* call = std::get_if<Call>(&value.node);
    if (!call)
        return value;
    // A payload read, a value constructed by a case-analysis summary and a
    // library function of values have no effect on any storage: what each is
    // handed is read as a value (SPEC.md STDMODEL-003 to STDMODEL-005,
    // STDOBL-043).
    if (call->library.has_value() &&
        (source::is_sum(call->library->container) || source::is_value_function(call->library->container)))
        return value;
    const bool modeled = call->library.has_value();
    const std::vector<std::uint32_t> made_at = state.versions();
    std::optional<Expr> called = call_effects(cursor, std::move(value), state, invalidated, retained);
    if (!called) {
        return std::nullopt;
    }
    // Unsafe code the callee runs reaches what a block of this body would here,
    // beside what the call hands it, whose storage it may reach again from now on
    // (TRUST.md TCB-UNSAFE-004). Among calls C++ leaves unordered, another may
    // run after this one and change what it left.
    keep_handed(cursor, state);
    if (!last) {
        return stay_unordered(state) ? std::move(called) : std::nullopt;
    }
    // A call whose value a cast hands on unchanged is one of the operands, whose
    // unsafe code ran above.
    const bool own = !modeled && clang_getCursorKind(cursor) == CXCursor_CallExpr;
    if (own && !run_unsafely(cursor, resolved_callee(cursor), state, made_at)) {
        return std::nullopt;
    }
    return called;
}

// What a call `value` is leaves in the storage it hands its callee, and in
// whatever may be that storage.
std::optional<Expr> BodyLowering::call_effects(CXCursor cursor, Expr value, Locals& state,
                                               std::vector<std::size_t>& invalidated, const CallObject* retained) {
    auto* call = std::get_if<Call>(&value.node);
    if (!call)
        return value;
    const auto callee = resolved_callee(cursor);
    const auto params = parameters_of(callee);
    // A callee whose unsafe code may write what it is handed through a
    // `const` access path writes, as far as this body can tell, every
    // reference, pointer and view it is handed, and its contract describes
    // each at the value it leaves there (TRUST.md TCB-UNSAFE-004).
    const bool unsafe_callee = !call->library.has_value() && unsafe_effects != nullptr && unsafe_effects->of(callee);
    // The containers whose elements the callee may write through a view or
    // a data pointer it is handed.
    std::vector<std::size_t> written_roots;
    if (!call->library.has_value()) {
        if (std::optional<std::string> refused =
                view_arguments(cursor, params, state, invalidated, written_roots, unsafe_callee)) {
            return reject(std::move(*refused));
        }
    }
    // What the callee may write through those views, which no longer holds the
    // value the call was made with.
    const std::vector<std::size_t> viewed = invalidated;
    // A callee that takes a pointer to non-const may write through it, and
    // the caller's facts about the pointee do not survive that. This is
    // separate from the reference case below: a pointer is passed by value,
    // so the parameter keeps its own version and it is the storage it
    // designates that goes stale (SPEC.md 12.10 VERIFIED-040).
    //
    // Which storage that is does not depend on which places this body has
    // formed through the pointer: every place that may alias an arbitrary
    // pointee -- this pointer's or another's pointee, storage a reference
    // parameter designates, an escaped local, a container reached through
    // one -- is unknown after the call, exactly as after a write through
    // `*p` in this body (VERIFIED-039). Places this call hands the callee by
    // reference take its effects instead, so they are left to that.
    const bool writes_through_pointer = std::ranges::any_of(params, [&](CXCursor parameter) {
        const CXType declared = clang_getCursorType(parameter);
        return !source::aliases_storage(passing_of(declared)) &&
               (may_write_through(declared) || (unsafe_callee && designates_storage(declared)));
    });
    const auto havoc_pointees = [&](const std::vector<std::size_t>& handed) {
        if (!writes_through_pointer) {
            return;
        }
        for (const std::size_t reached : invalidate_pointee_aliases(state, handed, invalidated)) {
            invalidated.push_back(reached);
        }
    };
    // A member function called on an object takes the object's leaves as
    // the arguments of its implicit object (SPEC.md CLASS-011). The build
    // above resolved both already, or the value would not be a call.
    std::optional<Receiver> callee_receiver;
    std::optional<CallObject> object;
    if (has_implicit_object(callee)) {
        auto receiver = receiver_of(callee, nullptr);
        auto resolved = retained ? std::expected<CallObject, std::string>(*retained) : call_object(cursor, callee);
        if (!receiver || !resolved) {
            return reject("the object of a member call was not resolved");
        }
        callee_receiver = std::move(*receiver);
        object = std::move(*resolved);
        // A lambda's reference parameter names the object it is bound to.
        if (std::optional<aggregates::BoundStorage> storage =
                aggregates::bound_storage(state, object->declaration, object->path)) {
            object->declaration = storage->declaration;
            object->path = std::move(storage->path);
        }
    }
    const std::uint32_t offset =
        callee_receiver.has_value() ? static_cast<std::uint32_t>(callee_receiver->leaves.size()) : 0;
    const bool writes = (callee_receiver.has_value() && callee_receiver->writes() && !reads_receiver_only(callee)) ||
                        std::ranges::any_of(params, [&](CXCursor parameter) {
                            return source::may_write(passing_at(callee, parameter));
                        });
    // A callee that writes only through a pointer or a view it is handed may
    // write what it reads by reference, its object or an argument, and its
    // contract describes each at the value the call leaves there (SPEC.md
    // VERIFIED-031, VERIFIED-039).
    const bool reads_storage = (callee_receiver.has_value() && !callee_receiver->leaves.empty()) ||
                               std::ranges::any_of(params, [&](CXCursor parameter) {
                                   return source::aliases_storage(passing_of(clang_getCursorType(parameter)));
                               });
    // The objects the callee's contract speaks of through its pointer
    // parameters, each a place of this body the call hands as it hands one by
    // reference (SPEC.md STORAGE-013).
    const std::optional<std::vector<HandedPointee>> spoken = handed_pointees(*this, state, cursor, callee, *call);
    if (!spoken) {
        return reject("an object the contract of '" + qualified_name_of(callee) +
                      "' speaks of through a pointer parameter is no place of this body where it is called "
                      "(SPEC.md STORAGE-013)");
    }
    if (!writes && !unsafe_callee && spoken->empty() &&
        (!writes_through_pointer || !reads_storage || call->library.has_value())) {
        havoc_pointees({});
        return value;
    }
    // The caller's storage at each position the callee reads or writes by
    // reference: its implicit object's places first, then its reference
    // parameters (SPEC.md CLASS-011). A position is writable where the
    // callee binds it writable; one bound `const` it only reads.
    struct Position {
        std::uint32_t argument = 0;
        std::size_t storage = 0;
        bool writable = false;
    };
    std::vector<Position> positions;
    // The struct arguments this body tracks member by member, each a group
    // of places one reference parameter designates (TRUST.md
    // TCB-AGGREGATE-001).
    std::vector<aggregates::ArgumentGroup> groups;
    // The arguments handing the callee to read, as one of its bases, a derived
    // object this body does not track member by member, each with that object.
    std::vector<std::pair<CXCursor, CXCursor>> upcasts;
    // The locals declared without an initializer the call is handed by
    // mutable reference while they hold no value yet, each with its position
    // and its parameter.
    struct Unassigned {
        std::uint32_t argument = 0;
        std::size_t storage = 0;
        std::size_t parameter = 0;
    };
    std::vector<Unassigned> unassigned;
    // The receiver and the object are resolved together, or neither is.
    if (callee_receiver.has_value() && object.has_value()) {
        if (object->base_fields && unsafe_callee)
            return reject("unsafe effects on a derived receiver cannot be confined to its base");
        for (std::size_t leaf = 0; leaf < callee_receiver->leaves.size(); ++leaf) {
            const auto path = receiver_path(*object, callee_receiver->leaves[leaf].path);
            if (!path)
                return reject("the callee's receiver leaf has no exact storage path");
            const auto target = object_place(state, signature, *object, *path);
            if (!target) {
                // An object a parameter designates by reference is read as
                // one value, never written member by member.
                const std::optional<std::size_t> whole = find_local(state, object->declaration);
                if (whole.has_value() && state[*whole].read_only) {
                    return reject("'" + qualified_name_of(callee) + "' may write the object it is called on, " +
                                  "which a parameter designates by reference; such an object is read here as " +
                                  "one value and is not written member by member");
                }
                return reject("the object of a member call has storage this body does not track where '" +
                              callee_receiver->leaves[leaf].spelling + "' stands");
            }
            positions.push_back(Position{static_cast<std::uint32_t>(leaf), *target,
                                         source::may_write(callee_receiver->passing(callee_receiver->leaves[leaf]))});
        }
    }
    for (std::size_t index = 0; index < params.size(); ++index) {
        // For scalar std::exchange, the forwarding reference supplies a
        // value. Its referent is not a second destination of the call.
        if (index == 1 && call->library && call->library->container == source::RepresentationKind::Exchange)
            continue;
        const source::ParameterPassing passing = passing_at(callee, params[index]);
        if (!source::aliases_storage(passing))
            continue;
        // A reference parameter's default binds storage the call does not
        // name -- a global, or a temporary -- so there is no place of this
        // body to hand the callee, as for a written argument that is not
        // one (SPEC.md R.16).
        const CXCursor argument = call_argument(cursor, callee, static_cast<unsigned>(index));
        if (is_default_argument(argument)) {
            return reject("the default argument of reference " + default_owner(callee, static_cast<unsigned>(index)) +
                          " binds storage this call does not name, which is not modeled (SPEC.md R.16)");
        }
        // A derived object handed on as a base of its class is the base's
        // value assembled from its members the base's are, which the callee may
        // write and no others (CLASS-021, TRUST.md TCB-OBJ-013); unsafe code
        // may write the rest of the object too.
        const CXType bound = clang_getPointeeType(clang_getCanonicalType(clang_getCursorType(params[index])));
        const std::optional<CXCursor> derived = bridge::handed_upcast(argument);
        if (derived.has_value() && unsafe_callee) {
            return reject("'" + qualified_name_of(callee) + "' has unsafe code that may write the derived object " +
                          "handed to it as its base '" + handed_base(argument) +
                          "' beyond that base, which is not modeled (SPEC.md CLASS-015)");
        }
        // A base with no member holds nothing a call could change.
        if (derived.has_value() && bridge::record_fields(bound).empty() &&
            bridge::base_upcast(bound, clang_getCursorType(bridge::handed_object(argument)))) {
            continue;
        }
        if (std::optional<aggregates::ArgumentGroup> group =
                aggregates::argument_group(argument, bound, state, frame_of(signature))) {
            group->argument = offset + static_cast<std::uint32_t>(index);
            group->writable = source::may_write(passing);
            group->constant = constant_storage(state[group->leaves.front()]);
            groups.push_back(std::move(*group));
            continue;
        }
        if (derived.has_value()) {
            if (source::may_write(passing)) {
                return reject("'" + qualified_name_of(callee) + "' may write the derived object handed to it as " +
                              "its base '" + handed_base(argument) +
                              "', which this body does not track member by member (SPEC.md CLASS-015)");
            }
            upcasts.emplace_back(argument, *derived);
            continue;
        }
        std::optional<std::size_t> target;
        // A braced list an rvalue reference binds initializes a temporary the
        // callee may write, whose post-state no place of this body states.
        if (source::may_write(passing) &&
            clang_getCursorKind(strip_parens(aggregates::copied_value(argument))) == CXCursor_InitListExpr) {
            return reject("a braced list passed for rvalue reference parameter '" +
                          take(clang_getCursorSpelling(params[index])) + "' of '" + qualified_name_of(callee) +
                          "' initializes a temporary the callee may write, which is not modeled; pass it a local");
        }
        if (source::may_write(passing)) {
            target = written_local(argument, state);
            if (!target)
                return std::nullopt;
            if (const std::size_t storage = state[*target].referent.value_or(*target); !state[storage].assigned) {
                unassigned.push_back(Unassigned{offset + static_cast<std::uint32_t>(index), storage, index});
            }
        } else {
            // A reference the callee only reads: the caller storage it
            // designates, or none for a temporary, which no one names after
            // the call.
            const std::optional<std::optional<std::size_t>> read =
                read_reference(argument, state, callee, unsafe_callee);
            if (!read)
                return std::nullopt;
            if (!read->has_value()) {
                if (unsafe_callee) {
                    // The callee's contract describes the temporary at the
                    // value its unsafe code leaves there, which nothing
                    // states.
                    const CXType referee =
                        clang_getPointeeType(clang_getCanonicalType(clang_getCursorType(params[index])));
                    Type declared = convert_type(clang_getCanonicalType(clang_getUnqualifiedType(referee)));
                    call->effects.push_back(
                        CallEffect{offset + static_cast<std::uint32_t>(index), next_version++, std::move(declared)});
                }
                continue;
            }
            target = *read;
        }
        const auto storage = state[*target].referent.value_or(*target);
        // A span local handed on by mutable reference could be made to view
        // other storage than the one its generation is followed for.
        if (const std::optional<Local::Sequence>& handed = state[storage].sequence;
            handed.has_value() && handed->views.has_value()) {
            return reject("span '" + state[storage].spelling +
                          "' is passed by mutable reference; a view is modeled only as a value");
        }
        positions.push_back(Position{offset + static_cast<std::uint32_t>(index), storage, source::may_write(passing)});
    }
    for (const HandedPointee& handed : *spoken) {
        positions.push_back(Position{offset + handed.argument, handed.storage, handed.written});
    }
    // What the callee's precondition states to be different objects is so
    // where this body's alias model keeps the two places handed apart; of
    // anything else nothing is shown (SPEC.md STORAGE-012).
    if (const DistinctObjects::Contract* stated =
            signature.distinct != nullptr ? signature.distinct->of(call->callee_usr) : nullptr) {
        const auto handed = [&](std::uint32_t parameter) {
            return std::ranges::find(positions, offset + parameter, &Position::argument);
        };
        const auto apart = [&](std::size_t one, std::size_t other) {
            return one != other && !may_alias(state[one], state[other]) && !may_alias(state[other], state[one]);
        };
        for (std::size_t premise = 0; premise < stated->premises.size(); ++premise) {
            const auto left = handed(stated->premises[premise].left);
            const auto right = handed(stated->premises[premise].right);
            const std::size_t slot = offset + stated->parameters + premise;
            if (left != positions.end() && right != positions.end() && slot < call->arguments.size() &&
                apart(left->storage, right->storage)) {
                call->arguments[slot] = boolean_literal(true, cursor);
            }
        }
    }
    for (const Position& position : positions) {
        if (!position.writable && !unsafe_callee) {
            continue;
        }
        const Local& handed = state[position.storage];
        // A refined element type is a content invariant of the local's
        // storage, and a callee holding the container by mutable reference,
        // or by any reference with unsafe code that may write through it,
        // may leave any value in any element (SPEC.md STDMODEL-020).
        if (handed.sequence.has_value() && !handed.sequence->element.refinements.empty()) {
            return reject("'" + handed.spelling + "' is passed to '" + qualified_name_of(callee) +
                          "' by mutable reference, and its elements must satisfy '" +
                          handed.sequence->element.refinements.front().name +
                          "'; nothing obliges the callee to leave only such values in it, so a container "
                          "whose element type is refined is not handed to a call that may write it (SPEC.md "
                          "STDMODEL-020)");
        }
        // The same element reached through a reference and through a view
        // or data pointer of its container would have two post-states.
        if (position.writable && handed.formed_at.has_value()) {
            const std::size_t owner = handed.formed_at->root;
            for (const std::size_t root : written_roots) {
                if (root == owner || may_alias(state[root], state[owner])) {
                    return reject("'" + handed.spelling + "', an element of '" + state[owner].spelling +
                                  "', is passed to '" + qualified_name_of(callee) +
                                  "' by mutable reference, and the same call hands it a view or data pointer "
                                  "through which it may write the elements of '" +
                                  state[root].spelling +
                                  "'; the callee could write that element through either argument, and one "
                                  "storage written through two arguments of a call has no single post-state "
                                  "(SPEC.md STDMODEL-017)");
                }
            }
        }
    }
    // An element handed by reference beside its container handed by mutable
    // reference: the callee may reallocate the container and end the
    // element's lifetime while it still holds the reference.
    for (const Position& element : positions) {
        const Local& handed = state[element.storage];
        if (!handed.formed_at.has_value()) {
            continue;
        }
        const std::size_t owner = handed.formed_at->root;
        for (const Position& container : positions) {
            const Local& holder = state[container.storage];
            if (!(container.writable || unsafe_callee) || holder.formed_at.has_value() ||
                (container.storage != owner && !may_alias(holder, state[owner]))) {
                continue;
            }
            return reject("'" + handed.spelling + "', an element of '" + state[owner].spelling + "', is passed to '" +
                          qualified_name_of(callee) +
                          "' by reference, and the same call "
                          "passes '" +
                          holder.spelling +
                          "' by a reference through which the callee may reallocate it and end that element's "
                          "lifetime; the storage a reference designates must not be storage the callee can "
                          "replace (SPEC.md STDMODEL-016)");
        }
    }
    // A pointer to non-const lets the callee write storage this call does
    // not name, so nothing it reads by reference is known to be preserved.
    const bool through_pointer = writes_through_pointer;
    std::vector<std::size_t> targets;
    std::vector<std::size_t> written_storage;
    for (const Position& position : positions) {
        if (position.writable || (unsafe_callee && !constant_storage(state[position.storage]))) {
            written_storage.push_back(position.storage);
        }
    }
    // A struct the callee may write may have any of its places written, which
    // reaches whatever may be one of them.
    aggregates::reach_written(groups, unsafe_callee, written_storage);
    // Whether storage the callee only reads may be storage it writes: the
    // same place, or one the common alias model does not keep apart from a
    // written one (SPEC.md CLASS-011, VERIFIED-031). What a pointer handed to
    // it designates is whatever `havoc_pointees` leaves unknown, and what a
    // view does is whatever `view_arguments` did.
    const auto reached_by_a_write = [&](std::size_t storage) {
        return std::ranges::contains(viewed, storage) || (through_pointer && may_be_pointee(state[storage])) ||
               std::ranges::any_of(written_storage, [&](std::size_t written) {
                   return written == storage || may_alias(state[written], state[storage]);
               });
    };
    // The callee's contract describes a base handed to it at the value the
    // call was made with, which is its value after the call only where no
    // write of the call may reach any place of the derived object.
    for (const auto& [argument, derived] : upcasts) {
        const std::optional<ResolvedAccess> access = bridge::resolve_access(bridge::designated_object(derived));
        bool reached = !access || access->dereferenced;
        bool tracked = false;
        for (std::size_t index = 0; !reached && index < state.size(); ++index) {
            if (clang_equalCursors(state[index].declaration, access->declaration) != 0) {
                tracked = true;
                reached = reached_by_a_write(state[index].referent.value_or(index));
            }
        }
        if (reached || !tracked) {
            return reject("'" + qualified_name_of(callee) + "' reads " +
                          (access ? "'" + aggregates::spelled_access(access->declaration, access->path) + "'"
                                  : std::string("a derived object")) +
                          " as its base '" + handed_base(argument) +
                          "', and a write the call makes may reach it; the post-state of a base subobject is not "
                          "modeled (SPEC.md CLASS-015)");
        }
    }
    // Shared actual arguments must share one post-state value.
    const auto target_version = [&](std::size_t storage) {
        if (std::ranges::find(targets, storage) == targets.end()) {
            targets.push_back(storage);
            state[storage].version = next_version++;
            // The call states this version, so nothing else may introduce it.
            std::erase(invalidated, storage);
            // The call's effect is a write to this storage: the caller owes
            // the place's refinement of the value the callee leaves there,
            // so the new version holds it (SPEC.md REFINE-060, CLASS-011).
            valid_versions.insert(state[storage].version);
            // A container the callee holds by mutable reference may be
            // reallocated there: it has a new storage generation
            // (STDMODEL-015).
            if (std::optional<Local::Sequence>& held = state[storage].sequence; held.has_value()) {
                held->invalidated = "passing it by mutable reference to '" + qualified_name_of(callee) + "' at " +
                                    describe_location(cursor);
                library_models.insert(held->kind);
            }
        }
        return state[storage].version;
    };
    // Storage the callee writes takes a post-call version, and so does
    // storage it only reads that may be storage it writes: one storage has
    // one post-call version, however many positions name it. Storage it
    // only reads that no write can reach keeps its version, and the
    // callee's contract describes it at the value it had.
    for (const Position& position : positions) {
        if (!position.writable && !reached_by_a_write(position.storage)) {
            continue;
        }
        const std::uint32_t version = target_version(position.storage);
        call->effects.push_back(CallEffect{position.argument, version, state[position.storage].type});
    }
    // A local declared without an initializer, handed to a parameter the
    // callee assigns for its caller on every path by which it returns and
    // reads only after, holds the value the call leaves there: the call reads
    // nothing of it, and afterwards it is assigned (out_parameters.cpp;
    // SPEC.md VERIFIED-041, VERIFIED-033). Handed to any other call, its
    // value is read where the call is made, and owed assigned there.
    for (const Unassigned& handed : unassigned) {
        Local& local = state[handed.storage];
        auto* checked = std::get_if<InitializedRead>(&call->arguments[handed.argument].node);
        const bool assigns =
            checked != nullptr && !unsafe_callee && !callee_receiver.has_value() && local.path.empty() &&
            local.initialization.has_value() && !local.external &&
            clang_getCursorKind(local.declaration) == CXCursor_VarDecl &&
            !escaped.contains(clang_hashCursor(local.declaration)) &&
            assigns_handed(cursor, callee, handed.parameter, local.declaration, signature.verified, invariant_prefix);
        if (!assigns) {
            if (checked != nullptr) {
                checked->site = InitializedRead::Site::Handed;
            }
            continue;
        }
        Expr carried = std::move(checked->operands[1]);
        call->arguments[handed.argument] = std::move(carried);
        local.assigned = true;
        const std::size_t flag = *local.initialization;
        state[flag].version = next_version++;
        rebound_leaves.insert_or_assign(state[flag].version, boolean_literal(true, cursor));
        invalidated.push_back(flag);
    }
    // A struct handed by reference leaves one post-state value, of which only
    // the callee's postcondition is supposed (TRUST.md TCB-AGGREGATE-001).
    const aggregates::GroupCall struct_call{cursor, callee, unsafe_callee, &groups, &targets, reached_by_a_write};
    const std::vector<std::uint32_t> entered = state.versions();
    if (StructHooks hooks(*this); !aggregates::post_states(hooks, struct_call, state, invalidated, call->effects)) {
        return std::nullopt;
    }
    // What `reached` owes after the call (refined_objects.cpp), where the
    // places at `written` are the ones of it the callee writes. One that may
    // write through a pointer, or through unsafe code, may reach it otherwise.
    const auto settle = [&](const std::vector<std::size_t>& written, std::size_t reached, std::uint32_t before) {
        std::vector<const Local*> writers;
        for (const std::size_t place : written) {
            if (!through_pointer && !unsafe_callee && may_alias(state[place], state[reached])) {
                writers.push_back(&state[place]);
            }
        }
        settle_reached(writers, state[reached], before);
    };
    // An element formed at a term inside a struct the callee may write is one
    // of the struct's own.
    for (const aggregates::ArgumentGroup& group : groups) {
        for (const std::size_t other : group.others) {
            if (state[other].version != entered[other]) {
                settle(group.leaves, other, entered[other]);
            }
        }
    }
    // Every other place of the object may have been written as well: the
    // callee's leaves are the storage its contract speaks of, and whatever
    // else the object holds -- an element formed at a term, a member the
    // callee does not track -- is unknown after the call rather than kept
    // (SPEC.md CLASS-011).
    if (object.has_value() && callee_receiver.has_value() && (callee_receiver->writes() || unsafe_callee)) {
        for (std::size_t other = 0; other < state.size(); ++other) {
            const Local& entry = state[other];
            // CLASS-027, CLASS-036. The call has already accounted for
            // each exact receiver position. A const member may write a
            // mutable sibling without touching this leaf. Never apply
            // this to an untracked subobject or to a possible alias.
            if (!unsafe_callee && callee_receiver->constant &&
                std::ranges::any_of(positions,
                                    [&](const Position& position) {
                                        return position.argument < offset && position.storage == other &&
                                               !position.writable;
                                    }) &&
                !reached_by_a_write(other))
                continue;
            if (entry.referent || entry.is_deref() != object->through_pointer || constant_storage(entry) ||
                std::ranges::find(targets, other) != targets.end() ||
                clang_equalCursors(entry.declaration, object->declaration) == 0 ||
                entry.path.size() < object->path.size() ||
                !std::equal(object->path.begin(), object->path.end(), entry.path.begin())) {
                continue;
            }
            const std::uint32_t before = state[other].version;
            state[other].version = next_version++;
            settle(written_storage, other, before);
            invalidated.push_back(other);
        }
    }
    // Whatever the common alias model does not keep apart from storage the
    // callee writes is unknown after the call (SPEC.md CLASS-010,
    // VERIFIED-030). No argument about types is used: two places are kept
    // apart only where Clang resolves them to distinct storage.
    for (std::size_t other = 0; other < state.size(); ++other) {
        if (state[other].referent || std::ranges::find(targets, other) != targets.end() ||
            std::ranges::find(invalidated, other) != invalidated.end())
            continue;
        if (std::ranges::any_of(written_storage,
                                [&](std::size_t written) { return may_alias(state[written], state[other]); })) {
            const std::uint32_t before = state[other].version;
            state[other].version = next_version++;
            settle(written_storage, other, before);
            invalidated.push_back(other);
        }
    }
    // A callee holding a container by mutable reference may write any of
    // its elements, and may reallocate it: whatever may be that container or
    // one of its elements is unknown after the call (RFC 0020 §3, §4). A
    // container that may be it has a new storage generation for the same
    // reason, which a stale view of it names, whether or not the loop above
    // already gave it its post-call version (STDMODEL-015).
    for (const std::size_t target : targets) {
        const auto& held = state[target].sequence;
        if (!held.has_value()) {
            continue;
        }
        const auto invalidated_by = held->invalidated;
        for (std::size_t other = 0; other < state.size(); ++other) {
            if (other == target || state[other].referent.has_value() ||
                std::ranges::find(targets, other) != targets.end() || !may_alias(state[target], state[other])) {
                continue;
            }
            if (auto& sequence = state[other].sequence; sequence.has_value()) {
                sequence->invalidated = invalidated_by;
            }
            if (std::ranges::find(invalidated, other) == invalidated.end()) {
                state[other].version = next_version++;
                invalidated.push_back(other);
            }
        }
    }
    havoc_pointees(targets);
    return value;
}

std::optional<Expr> BodyLowering::lower_call(CXCursor statement, const Continuation& next, const Locals& locals,
                                             unsigned depth) {
    if (const auto chain = receiver_steps(statement, *this))
        return chain->run(*this, locals, [&](const Locals& after) { return lower_statements(next, after, depth + 1); });
    if (std::ranges::any_of(locals, [](const Local& local) { return local.owner.has_value(); })) {
        Locals updated = locals;
        std::string refusal;
        if (owner_statement(statement, updated, refusal)) {
            if (!refusal.empty())
                return reject(std::move(refusal));
            return lower_statements(next, updated, depth + 1);
        }
    }
    if (const std::optional<SequenceCall> call = sequence_call(statement)) {
        return lower_sequence_statement(*call, statement, next, locals, depth);
    }
    if (const std::optional<SumCall> call = sum_call(statement); call && is_sum_write(*call)) {
        return lower_sum_statement(*call, statement, next, locals, depth);
    }
    if (aggregates::assigns_whole(statement)) {
        // A struct payload assigned whole is a write of the value holding it
        // (payload_writes.cpp).
        if (const std::optional<PayloadAccess> payload = payload_access(clang_Cursor_getArgument(statement, 0))) {
            const AfterWrite after = [&](const Locals& assigned, const Expr&) {
                return lower_statements(next, assigned, depth + 1);
            };
            const CXCursor given = clang_Cursor_getArgument(statement, 1);
            const CXCursor value =
                bridge::handed_upcast(given).has_value() ? given : given_object(designated_object(given), chosen_arms);
            const CXCursor list = aggregates::braced_list(value);
            if (clang_Cursor_isNull(list) != 0) {
                return assign_payload(*payload, statement, value, locals, after);
            }
            return lower_braced(list, "assigned value", locals, statement, [&](Expr whole, const Locals& state) {
                return write_payload(*payload, statement, std::move(whole), state, after);
            });
        }
        StructHooks hooks(*this);
        const aggregates::Rest rest = [&](const Locals& assigned) {
            return lower_statements(next, assigned, depth + 1);
        };
        // `a = {x, y}` and `a = T{x, y}` form the value the list initializes,
        // every member of it, before the assignment reads any (C++
        // [expr.assign]).
        const CXCursor given = clang_Cursor_getArgument(statement, 1);
        const CXCursor list = aggregates::braced_list(
            bridge::handed_upcast(given).has_value() ? given : given_object(designated_object(given), chosen_arms));
        if (clang_Cursor_isNull(list) == 0) {
            return lower_braced(list, "assigned value", locals, statement,
                                [&](const Expr& whole, const Locals& state) -> std::optional<Expr> {
                                    return aggregates::lower_whole_assignment(hooks, statement, state,
                                                                              frame_of(signature), rest, &whole);
                                });
        }
        return aggregates::lower_whole_assignment(hooks, statement, locals, frame_of(signature), rest);
    }
    Locals state = locals;
    std::vector<std::size_t> invalidated;
    auto value = evaluate(statement, state, invalidated);
    if (!value)
        return std::nullopt;
    const auto version = next_version++;
    auto body = lower_statements(next, state, depth + 1);
    if (!body)
        return std::nullopt;
    for (auto index : invalidated)
        *body = unknown(state, index, std::move(*body), statement);
    return bind(version, anonymous_place("discarded call"), std::move(*value), std::move(*body), statement);
}

} // namespace cppl::clangbridge::detail

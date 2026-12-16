#include "lowering.hpp"

#include "access.hpp"
#include "aggregate_values.hpp"
#include "bit_fields.hpp"
#include "closures.hpp"
#include "constructors.hpp"
#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/source/storage.hpp"
#include "decompositions.hpp"
#include "function_try.hpp"
#include "ghost.hpp"
#include "noexcept_bodies.hpp"
#include "out_parameters.hpp"
#include "passed_objects.hpp"
#include "places.hpp"
#include "refinements.hpp"
#include "refused_casts.hpp"
#include "refused_constructs.hpp"
#include "signature.hpp"
#include "specification_effects.hpp"
#include "static_storage.hpp"
#include "sum_types.hpp"
#include "types.hpp"
#include "unmodeled_library.hpp"
#include "unsafe.hpp"
#include "write_scan.hpp"

#include <algorithm>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <iterator>
#include <limits>
#include <optional>
#include <ranges>
#include <string>
#include <utility>
#include <variant>
#include <vector>

// The lowering of a verified body (SPEC.md 12.8): the places it tracks from
// entry and how they enter, the capabilities its contract states, the one
// write, a version nothing describes, and the post-state a normal return hands
// back to the caller.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::take;

std::size_t return_paths(const Expr& expression) {
    if (const auto* branch = std::get_if<Conditional>(&expression.node)) {
        return return_paths(branch->operands[1]) + return_paths(branch->operands[2]);
    }
    if (const auto* bound = std::get_if<PlaceVersion>(&expression.node)) {
        return return_paths(bound->operands[1]);
    }
    if (const auto* loop = std::get_if<Loop>(&expression.node)) {
        return return_paths(loop->operands.back());
    }
    if (const auto* unknown = std::get_if<UnknownVersion>(&expression.node); unknown && unknown->operands.size() == 1)
        return return_paths(unknown->operands.front());
    if (const auto* region = std::get_if<UnsafeRegion>(&expression.node); region && region->operands.size() == 1)
        return return_paths(region->operands.front());
    if (const auto* edge = std::get_if<ExceptionalEdge>(&expression.node); edge && edge->operands.size() == 2)
        return return_paths(edge->operands[0]) + return_paths(edge->operands[1]);
    return 1;
}

// Whether the value bound for a newly formed place is known to inhabit the
// place's declared type, so the walk may state that type's refinement of it
// (SPEC.md REFINE-060).
//
// The rule needs closed accounting for every write that may reach the
// place: validity for the version it entered the modeled state with, and
// the same predicate charged at every write since. Where that holds, the
// element's current version holds a value of its type even though which
// element it is stays undecided.
//
// What follows is where *this* implementation has that accounting, not the
// limit of where it could be had. Indirection does not disqualify a place
// in principle; it disqualifies it here because nothing closes the
// accounting behind a pointer, whose declared pointee type is erased and so
// is no evidence at all about what the pointee holds. The same goes for
// storage a reference parameter designates, which the caller may write
// through another reference, and for a local whose address escaped, which a
// write this body never modeled can reach. Widening any of these means
// establishing the accounting first, never relaxing the test.
bool BodyLowering::confined_element(const Local& entry) const {
    return entry.symbolic && !entry.is_deref() && !entry.external &&
           !unconfined.contains(clang_hashCursor(entry.declaration));
}

// Wrap `body` in an opaque binding for each dereference place formed while
// the statement was lowered, outermost first so each version is bound
// before anything reads it.
Expr BodyLowering::bind_formed_derefs(Expr body, CXCursor at) {
    // A bound owed of an earlier place may read what this statement binds.
    std::ranges::stable_partition(formed_derefs, [](const Local& entry) { return !entry.bound_only; });
    for (const Local& entry : std::ranges::reverse_view(formed_derefs)) {
        if (!entry.bound_only) {
            Locals one{entry};
            body = unknown(one, 0, std::move(body), at, confined_element(entry));
            // The value an element's places hold the members of stands before
            // the first of them (refined_objects.cpp).
            if (const auto whole = held_elements.find(entry.version); whole != held_elements.end()) {
                one.front() = whole->second;
                body = unknown(one, 0, std::move(body), at, confined_element(whole->second));
            }
        }
        // A symbolic element owes `index < extent` of each of its indices where
        // it was formed. The bounds wrap the binding, so the obligations stand
        // whether or not the element's value is ever used.
        if (!entry.symbolic && !entry.bound_only) {
            continue;
        }
        for (std::size_t step = std::min(entry.index_value.size(), entry.extent.size()); step > 0; --step) {
            const Expr& index = entry.index_value[step - 1];
            Expr bound;
            bound.type = body.type;
            bound.location =
                index.location.is_valid() ? index.location : presumed_location(clang_getCursorLocation(at));
            bound.node = ElementBound{{entry.extent[step - 1]}, {index, std::move(body)}};
            body = std::move(bound);
        }
    }
    formed_derefs.clear();
    return body;
}

void BodyLowering::owe_extent(const StatedCapability& stated, std::optional<Expr> index) {
    if (stated.extent.empty()) {
        return;
    }
    if (!index) {
        index.emplace();
        index->type = stated.extent.front().type;
        index->location = stated.extent.front().location;
        index->node = IntLiteral{0};
    }
    owe_bound(std::move(*index), stated.extent.front());
}

void BodyLowering::owe_bound(Expr index, Expr extent) {
    if (std::ranges::any_of(formed_derefs, [&](const Local& owed) {
            return owed.bound_only && same_term(owed.index_value.front(), index) &&
                   same_term(owed.extent.front(), extent);
        })) {
        return;
    }
    Local bound;
    bound.bound_only = true;
    bound.index_value.push_back(std::move(index));
    bound.extent.push_back(std::move(extent));
    formed_derefs.push_back(std::move(bound));
}

// Whether the contract grants `kind` on the pointee of the pointer held in
// `parameter`. `writable` does not entail `readable` and `readable` does
// not entail `writable`: an output buffer may be written and not read
// (RFC 0014 §3).
const StatedCapability* BodyLowering::granted_capability(std::uint32_t parameter, Capability::Kind kind) const {
    if (capabilities == nullptr || revoked_by.has_value()) {
        return nullptr;
    }
    // A capability stated under `p == nullptr ||` is held only on a route that
    // tested `p` not null (SPEC.md VERIFIED-046).
    const auto at = std::ranges::find_if(*capabilities, [&](const StatedCapability& stated) {
        return stated.parameter == parameter && stated.kind == kind &&
               (!stated.nullable || std::ranges::contains(tested_not_null, parameter));
    });
    return at == capabilities->end() ? nullptr : &*at;
}

bool BodyLowering::granted(std::uint32_t parameter, Capability::Kind kind) const {
    return granted_capability(parameter, kind) != nullptr;
}

// Why dereferencing pointer parameter `spelling` is refused for want of the
// capability `required`.
std::string BodyLowering::capability_refusal(const std::string& spelling, Capability::Kind required) const {
    const bool writing = required == Capability::Kind::Writable;
    const bool nullable = capabilities != nullptr && std::ranges::any_of(*capabilities, [&](const auto& stated) {
                              return stated.nullable && stated.kind == required && stated.spelling == spelling;
                          });
    return std::string(writing ? "writing through '" : "reading '") + spelling + "' requires '" +
           (writing ? "writable(" : "readable(") + spelling + ")', " +
           (revoked_by.has_value()
                ? "which no longer holds after the unsafe block at " + revoked_by->file + ":" +
                      std::to_string(revoked_by->line) + ": what that block did to the storage was not checked"
            : nullable ? "which the contract states only where '" + spelling + "' is not null, and no test of '" +
                             spelling + " != nullptr' leads here"
                       : "which was not established; 'p != nullptr' does not imply it");
}

// Whether a normal return states the storage the caller can see afterwards:
// a void function's, and one taking a parameter by reference. A member
// function's implicit object is such storage whenever it has a leaf, since
// each leaf is a reference parameter (SPEC.md CLASS-008).
bool BodyLowering::has_post_state() const {
    return executable_state && (result_type.kind == TypeKind::Void || signature.leaves() != 0 ||
                                std::ranges::any_of(parameters, [](CXCursor parameter) {
                                    return source::aliases_storage(passing_of(clang_getCursorType(parameter)));
                                }));
}

Expr BodyLowering::completed(Expr value, const Locals& locals, CXCursor at) {
    if (!has_post_state())
        return value;
    ReturnState state;
    state.operands.push_back(std::move(value));
    // The places the caller sees again whose current version's refinement
    // validity was never established: those a normal return is charged
    // (SPEC.md CLASS-010, REFINE-061). Every other version was charged
    // where it was established, and is not charged again here (REFINE-062).
    std::vector<std::size_t> unestablished;
    // The members a constructor initializes that this path does not know are
    // assigned: each is owed assigned here, where the constructor returns
    // (SPEC.md CONTRACT-011, DEFINEDBEHAVIOR-010).
    std::vector<std::size_t> uninitialized;
    const auto owed_read = [&](std::size_t local) {
        Expr read = read_place(locals, local, at);
        if (auto* checked = std::get_if<InitializedRead>(&read.node);
            checked != nullptr && initialized_members != nullptr) {
            checked->site = InitializedRead::Site::Return;
        }
        return read;
    };
    // The parameters this function assigns for its caller that this path
    // does not know are assigned: each is owed assigned here, where the
    // function returns, as a constructor's members are (out_parameters.cpp).
    std::vector<std::size_t> handed_out;
    const auto returned = [&](std::size_t local) {
        if (!valid_versions.contains(locals[local].version) && carries_refinement(locals[local].type)) {
            unestablished.push_back(local);
        }
        if (const Local& storage = locals[locals[local].referent.value_or(local)];
            !storage.assigned && storage.initialization.has_value() &&
            clang_getCursorKind(storage.declaration) == CXCursor_ParmDecl) {
            handed_out.push_back(local);
        }
        state.operands.push_back(read_place(locals, local, at));
    };
    // The implicit object's leaves first, each at the version current where
    // the function returns: the post-state its postcondition describes
    // (SPEC.md CONTRACT-009). Every leaf is tracked from entry.
    if (signature.receiver.has_value()) {
        for (std::size_t position = 0; position < signature.receiver->leaves.size(); ++position) {
            const ReceiverLeaf& leaf = signature.receiver->leaves[position];
            const auto local = find_local(locals, signature.receiver->record, leaf.path);
            if (!local) {
                return unsupported_expression(at, "the implicit object's '" + leaf.spelling +
                                                      "' is not tracked where the function returns");
            }
            // A place a constructor's construction does not initialize is
            // never written, and is handed back indeterminate, as its caller
            // takes it; its refinement, if it has one, is still charged, and
            // so owes it assigned (SPEC.md REFINEOBL-007).
            if (initialized_members != nullptr && !(*initialized_members)[position]) {
                if (!valid_versions.contains(locals[*local].version) && carries_refinement(locals[*local].type)) {
                    unestablished.push_back(*local);
                }
                state.operands.push_back(carried_value(locals, *local, at));
                continue;
            }
            if (initialized_members != nullptr && !locals[*local].assigned) {
                uninitialized.push_back(*local);
            }
            returned(*local);
        }
    }
    // The object a reference parameter designates, followed member by member,
    // is handed back as the value its leaves assemble: bound where the return
    // stands, of which its members' values are all that is supposed, as of any
    // value a body assembles (TRUST.md TCB-AGGREGATE-001, TCB-AGGREGATE-003).
    struct AssembledState {
        std::uint32_t version = 0;
        Expr value;
        std::string spelling;
        Type declared = {};
    };
    std::vector<AssembledState> assembled_states;
    for (std::size_t index = 0; index < parameters.size(); ++index) {
        const auto local = find_local(locals, parameters[index]);
        const bool aliases = source::aliases_storage(passing_of(clang_getCursorType(parameters[index])));
        std::optional<Expr> designated =
            aliases && !local ? aggregates::designated_value(parameters[index], locals, frame_of(signature), at)
                              : std::nullopt;
        if (local && aliases) {
            returned(*local);
        } else if (designated.has_value()) {
            if (std::holds_alternative<Unsupported>(designated->node)) {
                return std::move(*designated);
            }
            // Each leaf is charged its refinement where its version was not
            // established, exactly as a scalar the caller sees again is.
            for (std::size_t leaf = 0; leaf < locals.size(); ++leaf) {
                if (clang_equalCursors(locals[leaf].declaration, parameters[index]) != 0 &&
                    !locals[leaf].referent.has_value() && !locals[leaf].has_symbolic_step() &&
                    !valid_versions.contains(locals[leaf].version) && carries_refinement(locals[leaf].type)) {
                    unestablished.push_back(leaf);
                }
            }
            AssembledState assembled{next_version++, std::move(*designated),
                                     "the post-state of '" + take(clang_getCursorSpelling(parameters[index])) + "'"};
            Expr post;
            post.type = assembled.value.type;
            post.location = presumed_location(clang_getCursorLocation(at));
            post.node = PlaceRef{assembled.version, anonymous_place(assembled.spelling)};
            state.operands.push_back(std::move(post));
            assembled_states.push_back(std::move(assembled));
        } else {
            Expr input;
            input.type = convert_type(clang_getCursorType(parameters[index]), 0, ReferenceModel::Referent, nullptr,
                                      destroyed_as_passed(parameters[index]) ? DestructorModel::Scoped
                                                                             : DestructorModel::Refused);
            input.location = presumed_location(clang_getCursorLocation(at));
            input.node = ParameterRef{signature.position(index), bridge::parameter_spelling(parameters[index])};
            state.operands.push_back(std::move(input));
        }
    }
    // A caller supposes of the object a reference parameter designates the
    // refinement its type states of it whole, which each write owed. One no
    // route owed by here is owed where the function returns (SPEC.md
    // REFINE-062, REFINEOBL-002).
    const auto pending = unowed_objects(locals);
    if (!pending) {
        return unsupported_expression(at, pending.error());
    }
    for (const ObjectLevel& level : *pending) {
        if (!level.pointee.has_value() &&
            (clang_getCursorKind(level.declaration) != CXCursor_ParmDecl ||
             !source::aliases_storage(passing_of(clang_getCursorType(level.declaration))))) {
            continue;
        }
        Expr whole = level.pointee.has_value()
                         ? pointee_at(locals, level, at)
                         : aggregates::object_at(locals, frame_of(signature), level.declaration, level.path, level.type,
                                                 at, level.terms);
        if (std::holds_alternative<Unsupported>(whole.node)) {
            return whole;
        }
        assembled_states.push_back(AssembledState{
            next_version++, std::move(whole),
            "the post-state of '" + take(clang_getCursorSpelling(level.declaration)) + "'", level.type});
    }
    Expr result;
    result.type = result_type;
    result.location = clang_Cursor_isNull(at) ? completion_location : presumed_location(clang_getCursorLocation(at));
    result.node = std::move(state);
    // Each such version enters its place's refinement here, where it is
    // handed back to the caller, as a value a write puts in the place does.
    // A function that runs off its end has no return statement to stand
    // at; the charge stands where the function completes.
    const auto where = result.location;
    for (AssembledState& assembled : std::ranges::reverse_view(assembled_states)) {
        result = bind(assembled.version, anonymous_place(assembled.spelling), std::move(assembled.value),
                      std::move(result), at, std::move(assembled.declared));
        result.location = where;
    }
    for (const std::size_t local : std::ranges::reverse_view(unestablished)) {
        Expr handed_back = owed_read(local);
        handed_back.location = where;
        result = bind(next_version++, anonymous_place("the post-state of '" + locals[local].spelling + "'"),
                      std::move(handed_back), std::move(result), at, locals[local].type);
        result.location = where;
    }
    for (const std::size_t local : std::ranges::reverse_view(handed_out)) {
        Expr owed = read_place(locals, local, at);
        if (auto* checked = std::get_if<InitializedRead>(&owed.node)) {
            checked->site = InitializedRead::Site::Assigned;
        }
        owed.location = where;
        result = bind(next_version++, anonymous_place("the assignment of '" + locals[local].spelling + "'"),
                      std::move(owed), std::move(result), at);
        result.location = where;
    }
    for (const std::size_t local : std::ranges::reverse_view(uninitialized)) {
        // A refined one's charge above owes it already.
        if (std::ranges::find(unestablished, local) != unestablished.end()) {
            continue;
        }
        Expr initialized = owed_read(local);
        initialized.location = where;
        result = bind(next_version++, anonymous_place("the initialization of '" + locals[local].spelling + "'"),
                      std::move(initialized), std::move(result), at);
        result.location = where;
    }
    return result;
}

Expr BodyLowering::void_value(CXCursor at) const {
    Expr value;
    value.type = result_type;
    value.location = clang_Cursor_isNull(at) ? completion_location : presumed_location(clang_getCursorLocation(at));
    value.node = IntLiteral{0};
    return value;
}

// Havoc uses the same version namespace as exact writes. No premise is
// inherited for the new value; old facts still name only old versions.
Expr BodyLowering::unknown(const Locals& state, std::size_t entry, Expr body, CXCursor at, bool confined) {
    // A leaf of a struct a call handed by reference and may have written
    // holds its member of the struct's post-state value, so it is bound to
    // that value rather than left unknown. Its declared type is charged where
    // the binding stands, as any write's is (TRUST.md TCB-AGGREGATE-001).
    if (const auto rebound = rebound_leaves.find(state[entry].version); rebound != rebound_leaves.end()) {
        return bind(state[entry].version, place_of(state, entry), rebound->second, std::move(body), at,
                    state[entry].type);
    }
    Expr result;
    result.type = body.type;
    result.location = presumed_location(clang_getCursorLocation(at));
    result.node =
        UnknownVersion{state[entry].version, place_of(state, entry), state[entry].type, {std::move(body)}, confined};
    return result;
}

std::nullopt_t BodyLowering::reject(std::string reason) {
    if (rejection.empty()) {
        rejection = std::move(reason);
    }
    return std::nullopt;
}

// The one write of tracked storage (SPEC.md 12.10, RFC 0014 §5).
//
// Establishing a version is what a write is, whatever syntax performed it:
// a declaration, an assignment, a compound update, a member
// initialization, a call's effect on an argument. `declared` is the type
// the place was written with, and it is what the refinement crossing is
// generated from downstream, at one site rather than per form. A value
// written to a bit-field is converted into its storage here, owing that the
// bit-field holds it (bit_fields.cpp).
Expr BodyLowering::bind(std::uint32_t version, Place place, Expr value, Expr body, CXCursor at, Type declared) {
    value = stored_in_bit_field(std::move(value), declared, at);
    Expr expr;
    expr.type = body.type;
    expr.location = presumed_location(clang_getCursorLocation(at));
    expr.node = PlaceVersion{version, std::move(place), {std::move(value), std::move(body)}, std::move(declared)};
    return expr;
}

// A place that is not tracked storage: a call result or another value the
// body binds without naming storage. It has a version so the value is
// stated once, and a spelling so diagnostics can name it.
Place BodyLowering::anonymous_place(std::string spelling) {
    Place place;
    place.root.kind = PlaceRoot::Kind::Local;
    place.root.id = std::numeric_limits<std::uint32_t>::max();
    place.spelling = std::move(spelling);
    return place;
}

void extract_body(Function& function, CXCursor cursor, const Signature& signature, const std::string& invariant_prefix,
                  const std::vector<Selection::Refinement>& refinements, bool executable_state,
                  const std::vector<StatedCapability>* capabilities, UnsafeEffects& unsafe_effects,
                  const std::vector<Selection::InvariantForm>& invariant_forms) {
    const std::vector<CXCursor>& parameters = signature.parameters;
    const std::vector<CXCursor> members = children_of(cursor);

    // A constructor's or a destructor's body may be a function-try-block: the
    // block it tries is then what runs, and its handlers what an exception
    // leaving that block or an initialization enters (function_try.cpp).
    const std::optional<CXCursor> tried = function_try_block(cursor);
    std::size_t body_index = members.size();
    for (std::size_t index = 0; index < members.size(); ++index) {
        if (clang_getCursorKind(members[index]) == CXCursor_CompoundStmt ||
            (tried.has_value() && clang_equalCursors(members[index], *tried) != 0)) {
            body_index = index;
        }
    }
    if (body_index == members.size()) {
        // A coroutine's body is no block to Clang, and is refused as the body
        // it is rather than taken for a declaration (SPEC.md EXPR-030).
        function.body_rejection = coroutine_body(members);
        function.has_body = function.body_rejection.has_value();
        return;
    }

    function.has_body = true;
    if (!executable_state) {
        function.written_effect = specification_effect(members[body_index]);
    }
    function.hidden_state = thread_local_in(members[body_index]);
    const std::vector<CXCursor> tried_parts = tried.has_value() ? children_of(*tried) : std::vector<CXCursor>{};
    if (tried.has_value()) {
        if (!executable_state || !signature.receiver.has_value() || tried_parts.empty()) {
            function.body_rejection = "its body is a function-try-block this implementation could not resolve";
            return;
        }
        if (std::optional<std::string> named = names_destroyed_object(*tried)) {
            function.body_rejection = std::move(*named);
            return;
        }
    }

    const CXCursor entered = tried.has_value() ? tried_parts.front() : members[body_index];
    const std::vector<CXCursor> statements =
        !invariant_prefix.empty() && !executable_state && function.name.starts_with(invariant_prefix)
            ? stated_statements(entered)
            : children_of(entered);
    // A parameter outlives the handlers of a function-try-block ([except.handle]),
    // so the scope it ends with is one around the block and them, which no
    // statement stands in.
    const std::vector<CXCursor> outermost{};
    const std::vector<CXCursor>& parameter_scope = tried.has_value() ? outermost : statements;
    // The body reads a selection as the arm the route being lowered chose.
    Signature routed = signature;
    BodyLowering lowering{.signature = routed,
                          .parameters = parameters,
                          .result_type = function.result,
                          .invariant_prefix = invariant_prefix,
                          .refinements = &refinements,
                          .unsafe_effects = &unsafe_effects,
                          .executable_state = executable_state,
                          .capabilities = capabilities};
    routed.chosen = &lowering.chosen_arms;
    lowering.function = cursor;
    lowering.invariant_forms = &invariant_forms;
    lowering.completion_location = presumed_location(clang_getRangeEnd(clang_getCursorExtent(entered)));
    // A constructor runs its mem-initializers before its body, so what either
    // does to its parameters is read from the whole definition, and what it
    // initializes is planned in the order C++ runs it (SPEC.md CONTRACT-011).
    const bool constructing =
        executable_state && signature.receiver.has_value() && clang_getCursorKind(cursor) == CXCursor_Constructor;
    ConstructionPlan construction;
    if (constructing) {
        std::expected<ConstructionPlan, std::string> planned = lowering.plan_construction(cursor, *signature.receiver);
        if (!planned) {
            function.body_rejection = std::move(planned.error());
            return;
        }
        construction = std::move(*planned);
        function.initialized_members = construction.initialized;
        lowering.initialized_members = &construction.initialized;
        lowering.plan_unwinding(construction.delegation.has_value());
        const CXType constructed = clang_getCursorType(signature.receiver->record);
        for (const CXCursor parameter : parameters) {
            if (source::aliases_storage(passing_of(clang_getCursorType(parameter))) &&
                designates_apart(parameter, constructed)) {
                lowering.apart_parameters.insert(clang_hashCursor(parameter));
            }
        }
    }
    // A handler of a destructor runs once the bases and members it had yet to
    // destroy are destroyed, as they are where it returns.
    const bool destroying = tried.has_value() && clang_getCursorKind(cursor) == CXCursor_Destructor;
    if (destroying) {
        lowering.plan_unwinding(false);
        if (lowering.body_unwinding.refusal.has_value()) {
            function.body_rejection = std::move(*lowering.body_unwinding.refusal);
            return;
        }
    }
    const CXCursor scanned = constructing || destroying ? cursor : members[body_index];
    lowering.escaped = escaped_locals(scanned);
    lowering.unconfined = unconfined_locals(scanned);
    // A generic lambda's body is instantiated apart from the body calling it,
    // and each instantiation the body runs is scanned as the body is (SPEC.md
    // CONSTRUCT-078).
    const std::vector<CXCursor> instantiated = instantiated_lambda_bodies(scanned);
    for (const CXCursor lambda_body : instantiated) {
        lowering.escaped.merge(escaped_locals(lambda_body));
        lowering.unconfined.merge(unconfined_locals(lambda_body));
        std::optional<std::string> refused = unmodeled_library_use(lambda_body, invariant_prefix);
        if (!refused) {
            refused = refused_cast(lambda_body, invariant_prefix);
        }
        if (refused) {
            function.body_rejection = std::move(*refused);
            return;
        }
    }
    // A lambda's reference parameter names the storage its argument lies in, so
    // what may reach the parameter's may reach that one. An argument may itself
    // be such a parameter.
    std::vector<std::pair<unsigned, unsigned>> bound = bound_parameters(scanned);
    for (const CXCursor lambda_body : instantiated) {
        const std::vector<std::pair<unsigned, unsigned>> inner = bound_parameters(lambda_body);
        bound.insert(bound.end(), inner.begin(), inner.end());
    }
    for (bool grown = true; grown;) {
        grown = false;
        for (const auto& [parameter, storage] : bound) {
            grown = (lowering.escaped.contains(parameter) && lowering.escaped.insert(storage).second) || grown;
            grown = (lowering.unconfined.contains(parameter) && lowering.unconfined.insert(storage).second) || grown;
        }
    }
    // Whatever an unsafe block names, it may write, and it may keep the address
    // and write through it later, from another unsafe block that never names it.
    // So every such name is treated as escaped, which is what makes each unsafe
    // block reach it, and as unconfined, since the writes there owed no
    // refinement (SPEC.md UNSAFE-003, TRUST.md TCB-UNSAFE-002).
    const std::vector<CXCursor> unsafe_blocks = unsafe_blocks_in(members[body_index], invariant_prefix);
    for (const CXCursor block : unsafe_blocks) {
        for (const unsigned named : named_declarations(block)) {
            lowering.escaped.insert(named);
            lowering.unconfined.insert(named);
        }
    }
    function.unsafe_throwing =
        lowering.unsafe_throwing(uncaught_unsafe_blocks(cursor, members[body_index], invariant_prefix), true);
    function.throwing_sites = lowering.body_throwing_sites(scanned);
    std::ranges::move(lowering.unwritten_sites(construction), std::back_inserter(function.throwing_sites));
    // Ghost state is decided for the whole body before any path is lowered: a
    // use by code that runs is an error wherever it stands, reached or not.
    if (!invariant_prefix.empty()) {
        GhostScan ghosts(invariant_prefix);
        ghosts.run(members[body_index]);
        function.ghost_calls = std::move(ghosts.calls);
        if (!ghosts.errors.empty()) {
            function.ghost_errors = std::move(ghosts.errors);
            function.body_rejection = "it declares or uses ghost state in a way the language does not allow";
            return;
        }
    }
    // A standard library facility with no model, concurrency above all, is
    // refused by name wherever the body uses it, reached or not (SPEC.md
    // CONCUR-003, FAILCLOSED-004). What a constructor's initializers use is read
    // with its definition, there and for the casts below.
    if (std::optional<std::string> library = unmodeled_library_use(scanned, invariant_prefix)) {
        function.body_rejection = std::move(*library);
        return;
    }
    // So are a cast that forms a pointer to another type, removes `const` or
    // assumes a dynamic type, and a read or write of an object's bytes
    // (SPEC.md DEFINEDBEHAVIOR-012, DEFINEDBEHAVIOR-017, DEFINEDBEHAVIOR-024).
    if (std::optional<std::string> cast = refused_cast(scanned, invariant_prefix)) {
        function.body_rejection = std::move(*cast);
        return;
    }
    // A function declared not to throw neither throws nor calls what may; a
    // verified callee is shown not to once every body is known
    // (`terminating_sites`; SPEC.md DEFINEDBEHAVIOR-026, EXCEPTCONCUR-002). The
    // handlers of a destructor's own `try` may catch each exception, which the
    // scan of its definition reads as it reads any other `try` statement.
    if (std::optional<std::string> escape = noexcept_escape(cursor, destroying ? cursor : members[body_index],
                                                            invariant_prefix, signature.verified)) {
        function.body_rejection = std::move(*escape);
        return;
    }
    // A specification expression the projector stated as a function body is
    // evaluated for its value alone (SPEC.md DOMAIN-004).
    if (!invariant_prefix.empty() && function.name.starts_with(invariant_prefix)) {
        if (std::optional<std::string> effect = specification_effect(members[body_index])) {
            function.body_rejection = std::move(*effect);
            return;
        }
    }
    if (std::optional<std::string> effect = clause_effect(members[body_index], invariant_prefix)) {
        function.body_rejection = std::move(*effect);
        return;
    }
    // A view cannot be returned: it would outlive every storage this body could
    // have formed it over, or designate caller storage no contract says stays
    // valid (SPEC.md STDMODEL-015, RFC 0020 §5).
    if (executable_state && function.result.representation.kind == source::RepresentationKind::Span) {
        function.body_rejection = "it returns a span, and a view is not returned: it could outlive the storage it "
                                  "views (SPEC.md STDMODEL-015)";
        return;
    }
    if (executable_state && source::is_sequence(function.result.representation.kind)) {
        // A refinement written as the element type states a content invariant
        // of a local's storage and nothing of the C++ type, which is the base
        // type's specialization, so a result spelling one promises what no
        // caller receives (SPEC.md STDMODEL-020).
        auto element = sequence_element(cursor, clang_getCursorResultType(cursor), &refinements);
        if (!element) {
            function.body_rejection = "its result: " + element.error();
            return;
        }
        if (const bool refined_result = !element->refinements.empty(); refined_result) {
            function.body_rejection = "its result is a container whose element type is written as the refinement '" +
                                      element->refinements.front().name +
                                      "'; a refined element type states a content invariant of a local and is "
                                      "modeled only there (SPEC.md STDMODEL-020)";
            return;
        }
        lowering.library_models.insert(function.result.representation.kind);
    }
    Locals candidates;
    // A member function's implicit object is caller storage, one place per
    // leaf, rooted in the object's class: distinct members of it are distinct
    // storage, and any of them may be what a reference parameter designates
    // (SPEC.md CLASS-008, CLASS-010).
    if (executable_state && signature.receiver.has_value()) {
        for (const ReceiverLeaf& leaf : signature.receiver->leaves) {
            candidates.push_back(Local{.declaration = signature.receiver->record,
                                       .type = leaf.type,
                                       .external = true,
                                       .path = leaf.path,
                                       .spelling = leaf.spelling});
        }
        // A member whose type states a refinement of the whole relates the
        // object's leaves as a local's refined member does, so a write to one
        // owes it (refined_objects.cpp).
        std::expected<Type, std::string> object = receiver_object(signature.receiver->record, &refinements);
        if (!object) {
            function.body_rejection = std::move(object.error());
            return;
        }
        lowering.register_refined_object(signature.receiver->record, std::move(*object));
    }
    for (std::size_t index = 0; index < parameters.size(); ++index) {
        if (!executable_state) {
            continue;
        }
        const auto& parameter = function.parameters[signature.position(index)];
        // A parameter's lifetime ends where the function returns or where the
        // caller's full-expression does, which C++ leaves to the implementation
        // ([expr.call]). Its destructor runs whether or not the body names it,
        // and is owed its precondition where the body ends (passed_objects.cpp,
        // SPEC.md CLASS-015, CLASS-020). One written as an array is a pointer
        // ([dcl.fct]).
        const CXType passed = clang_getCursorType(parameters[index]);
        if (clang_getArrayElementType(passed).kind == CXType_Invalid && destroys_program_object(passed)) {
            const std::string name = take(clang_getCursorSpelling(parameters[index]));
            if (std::optional<std::string> unmodeled = lowering.schedule_parameter(
                    parameters[index], parameter.type, name.empty() ? "parameter " + std::to_string(index + 1) : name,
                    parameter_scope)) {
                function.body_rejection =
                    (name.empty() ? "unnamed parameter " + std::to_string(index + 1) : "parameter '" + name + "'") +
                    " is passed by value, and destroying its type '" + take(clang_getTypeSpelling(passed)) +
                    "' may run a destructor the program provides, which is not modeled for it: " + *unmodeled +
                    "; pass the object by reference (SPEC.md CLASS-015, CLASS-020)";
                return;
            }
        }
        // A vector or string parameter is the root of a modeled sequence: its
        // versions carry its length, and its element places are formed on
        // access. A span parameter is not tracked: it is a value the call
        // fixed, whose elements are caller storage reached under a capability
        // (RFC 0020 §3, §7).
        if (source::is_sequence(parameter.type.representation.kind)) {
            const std::string name = take(clang_getCursorSpelling(parameters[index]));
            if (!parameter.type.representation.rejection.empty()) {
                function.body_rejection = "parameter '" + name + "' has type '" + parameter.type.spelling +
                                          "', which is not modeled: " + parameter.type.representation.rejection;
                return;
            }
            auto element = sequence_element(parameters[index], clang_getCursorType(parameters[index]), &refinements);
            if (!element) {
                function.body_rejection = "parameter '" + name + "': " + element.error();
                return;
            }
            // No caller proof could establish that every element of a
            // container it passes satisfies a refinement, and an unverified
            // caller passes the same C++ type (SPEC.md STDMODEL-020).
            if (!element->refinements.empty()) {
                function.body_rejection = "parameter '" + name +
                                          "' is a container of refined elements, whose element validity no call can "
                                          "establish; a refined element type is modeled only for a local "
                                          "(SPEC.md STDMODEL-020)";
                return;
            }
            lowering.library_models.insert(parameter.type.representation.kind);
            if (parameter.type.representation.kind == source::RepresentationKind::Span) {
                if (parameter.passing != source::ParameterPassing::Value) {
                    function.body_rejection = "span parameter '" + name + "' is modeled only by value";
                    return;
                }
                continue;
            }
            Local root{.declaration = parameters[index],
                       .type = parameter.type,
                       .external = source::aliases_storage(parameter.passing),
                       .spelling = name};
            root.sequence = Local::Sequence{};
            root.sequence->kind = parameter.type.representation.kind;
            root.sequence->element = std::move(*element);
            root.sequence->external_elements = source::aliases_storage(parameter.passing);
            candidates.push_back(std::move(root));
            continue;
        }
        // A std::optional, std::variant or std::expected is one modeled value,
        // followed whole as a scalar is: a write replaces it whole (SPEC.md
        // STDMODEL-003 to STDMODEL-005).
        const bool whole_sum =
            source::is_sum(parameter.type.representation.kind) && parameter.type.representation.rejection.empty();
        if (parameter.type.kind == TypeKind::Int || parameter.type.kind == TypeKind::Bool ||
            parameter.type.kind == TypeKind::Float || whole_sum) {
            candidates.push_back(Local{.declaration = parameters[index],
                                       .type = parameter.type,
                                       .external = source::aliases_storage(parameter.passing),
                                       .spelling = take(clang_getCursorSpelling(parameters[index]))});
            continue;
        }
        // A by-value aggregate parameter is the callee's own copy of the
        // caller's value, so its members are ordinary storage of this body and
        // writing one has the same modeled effect as writing a local's member.
        // A parameter that aliases caller storage is not: another reference may
        // designate the same object, so what a write there reaches is not
        // decided here (RFC 0014 §4).
        //
        // A type whose members cannot all be enumerated is left untracked, and
        // a write to it is refused where it is written, as before.
        if (parameter.type.kind == TypeKind::Value && !source::aliases_storage(parameter.passing)) {
            lowering.register_refined_object(parameters[index], parameter.type);
            std::vector<BodyLowering::AggregateLeaf> leaves;
            const std::string name = take(clang_getCursorSpelling(parameters[index]));
            if (!lowering.collect_type_leaves(parameter.type, name, {}, leaves)) {
                for (BodyLowering::AggregateLeaf& leaf : leaves) {
                    candidates.push_back(Local{.declaration = parameters[index],
                                               .type = leaf.type,
                                               .path = std::move(leaf.path),
                                               .spelling = std::move(leaf.spelling)});
                }
            }
            continue;
        }
        // An object a parameter designates by reference is caller storage
        // another reference may reach, so it is tracked as one whole place
        // whose version any write that may alias it replaces: a member read
        // after such a write projects a value nothing states, never the one
        // the parameter arrived with (SPEC.md 12.9, CLASS-010). A pointer is
        // left as it was: what it designates is a dereference place of its own.
        //
        // A record or an array whose every member is modeled is followed member
        // by member instead, as the implicit object is: one place per scalar
        // leaf, each caller storage the common alias model relates to every
        // other reference, so a write to one member leaves the others, and a
        // member call or a call handed the object takes each leaf's effect. A
        // normal return hands back the value its leaves assemble (TRUST.md
        // TCB-AGGREGATE-003). A refinement its own type, or a nested member's,
        // states of a whole object holds where the function is entered, and is
        // owed of what each write that may reach the object leaves
        // (refined_objects.cpp).
        if (source::aliases_storage(parameter.passing) && parameter.type.kind == TypeKind::Value &&
            aggregates::structural(parameter.type)) {
            std::vector<BodyLowering::AggregateLeaf> leaves;
            const std::string name = take(clang_getCursorSpelling(parameters[index]));
            if (!lowering.collect_type_leaves(parameter.type, name, {}, leaves)) {
                for (BodyLowering::AggregateLeaf& leaf : leaves) {
                    Local member{.declaration = parameters[index],
                                 .type = leaf.type,
                                 .path = std::move(leaf.path),
                                 .spelling = std::move(leaf.spelling)};
                    member.external = true;
                    candidates.push_back(std::move(member));
                }
                lowering.register_refined_object(parameters[index], parameter.type);
                continue;
            }
        }
        if (parameter.type.kind == TypeKind::Value && source::aliases_storage(parameter.passing) &&
            parameter.type.representation.kind != source::RepresentationKind::Pointer) {
            candidates.push_back(Local{.declaration = parameters[index],
                                       .type = parameter.type,
                                       .external = true,
                                       .spelling = take(clang_getCursorSpelling(parameters[index])),
                                       .read_only = true});
        }
    }
    // A parameter this body does not track has one value throughout it, which
    // an unsafe block could change without the change being seen. Such a block
    // is refused rather than followed by a stale value (SPEC.md UNSAFE-005).
    for (const CXCursor parameter : parameters) {
        const bool tracked = std::ranges::any_of(candidates, [&](const Local& candidate) {
            return clang_equalCursors(candidate.declaration, parameter) != 0;
        });
        if (tracked) {
            continue;
        }
        for (const CXCursor block : unsafe_blocks) {
            if (may_rebind(block, parameter, &unsafe_effects)) {
                const source::SourceLocation at = presumed_location(clang_getCursorLocation(block));
                function.body_rejection = "the unsafe block at " + at.file + ":" + std::to_string(at.line) +
                                          " may change parameter '" + take(clang_getCursorSpelling(parameter)) +
                                          "' itself, which this body does not track, so what it holds afterwards "
                                          "could not be followed";
                return;
            }
        }
    }
    // Every tracked parameter is followed where an unsafe block may reach it.
    std::vector<bool> needed(candidates.size(), lowering.has_post_state() || !unsafe_blocks.empty());
    // A container parameter is always followed: its length is read through its
    // root wherever the body names it. So is an object the body destroys, whose
    // destructor is handed every member.
    for (std::size_t index = 0; index < candidates.size(); ++index) {
        if (candidates[index].sequence.has_value() || lowering.scheduled(candidates[index].declaration)) {
            needed[index] = true;
        }
    }
    mark_writes(scanned, candidates, needed);
    WriteScan aliases{&candidates, &needed};
    std::vector<CXCursor> aliasing_roots{scanned};
    aliasing_roots.insert(aliasing_roots.end(), instantiated.begin(), instantiated.end());
    for (const CXCursor root : aliasing_roots) {
        clang_visitChildren(
            root,
            [](CXCursor child, CXCursor, CXClientData data) {
                const auto& scan = *static_cast<const WriteScan*>(data);
                // A lambda's init-capture `&r = e` declares a reference, which
                // the lambda lists as the capture it is.
                const CXCursor declared =
                    clang_getCursorKind(child) == CXCursor_VariableRef ? clang_getCursorReferenced(child) : child;
                if (clang_getCursorKind(declared) == CXCursor_VarDecl &&
                    source::aliases_storage(passing_of(clang_getCursorType(declared)))) {
                    mark_named(declared, scan);
                }
                mark_iterated(child, scan);
                // A name a reference decomposition binds designates the member it
                // names as a reference local does.
                if (is_decomposition(child)) {
                    for (const CXCursor binding : children_of(child)) {
                        mark_named(binding, scan);
                    }
                }
                return CXChildVisit_Recurse;
            },
            &aliases);
    }
    Locals entry;
    for (std::size_t index = 0; index < candidates.size(); ++index) {
        if (!needed[index])
            continue;
        candidates[index].version = lowering.next_version++;
        // The version a place enters the body with holds its refinement: the
        // caller established it where the value entered the type (SPEC.md
        // REFINE-007, CLASS-010), and the contract supposes it on entry.
        // A constructor's object holds no value yet: each of its places is
        // unassigned, with a flag false at entry, and owes its refinement
        // where a write or the return gives it one (REFINEOBL-007,
        // DEFINEDBEHAVIOR-010).
        const bool constructed =
            constructing && clang_equalCursors(candidates[index].declaration, signature.receiver->record) != 0;
        if (!constructed) {
            lowering.valid_versions.insert(candidates[index].version);
        }
        entry.push_back(candidates[index]);
        // A place enters with the value the caller passed, which no write of
        // this body left: an object it lies in owes nothing for it here.
        entry.back().refinement_owed = entry.back().version;
        if (constructed) {
            entry.back().assigned = false;
            entry.back().initialization = std::nullopt;
        }
    }
    // A parameter the definition assigns for its caller enters holding no
    // value: the caller may hand it a local declared without an initializer.
    // A read of it before the body assigns it is a read of that value, and
    // each return owes it assigned, which the caller then supposes
    // (out_parameters.cpp; SPEC.md VERIFIED-041, DEFINEDBEHAVIOR-010).
    const std::vector<bool> handed_out =
        executable_state ? assigned_parameters(cursor, invariant_prefix) : std::vector<bool>{};
    for (std::size_t index = 0; index < handed_out.size() && index < parameters.size(); ++index) {
        if (!handed_out[index]) {
            continue;
        }
        const auto handed = std::ranges::find_if(entry, [&](const Local& local) {
            return clang_equalCursors(local.declaration, parameters[index]) != 0 && local.path.empty() &&
                   !local.referent.has_value();
        });
        if (handed == entry.end()) {
            function.body_rejection = "parameter '" + take(clang_getCursorSpelling(parameters[index])) +
                                      "', which this function assigns for its caller, is not tracked by its body";
            return;
        }
        handed->assigned = false;
        handed->initialization = std::nullopt;
    }
    for (std::size_t index = 0, places = entry.size(); index < places; ++index) {
        if (entry[index].assigned) {
            continue;
        }
        entry[index].initialization = entry.size();
        Local flag{.declaration = entry[index].declaration,
                   .version = lowering.next_version++,
                   .type = boolean_type(),
                   .path = entry[index].path,
                   .spelling = "whether '" + entry[index].spelling + "' has been assigned"};
        flag.tracks_initialization = true;
        entry.push_back(std::move(flag));
    }
    // Each parameter the body destroys is alive from entry, before any local.
    for (const BodyLowering::Destruction& parameter : lowering.destructions) {
        Local anchor{.declaration = parameter.declaration,
                     .version = lowering.next_version++,
                     .type = boolean_type(),
                     .spelling = "lifetime of '" + parameter.name + "'"};
        anchor.lifetime_anchor = true;
        anchor.tracks_initialization = true;
        entry.push_back(std::move(anchor));
    }
    const Continuation ended{nullptr, &outermost, 0};
    const Continuation body{tried.has_value() ? &ended : nullptr, &statements, 0};
    BodyLowering::TryFrame frame;
    if (tried.has_value()) {
        frame.whole_function = true;
        if (std::optional<std::string> refused = lowering.open_try(frame, *tried, statements, ended)) {
            function.body_rejection = std::move(*refused);
            return;
        }
    }
    function.returned_value = constructing ? lowering.lower_construction(construction, 0, body, entry)
                                           : lowering.lower_statements(body, entry, 0);
    std::erase(lowering.tries, &frame);
    if (function.returned_value) {
        for (std::size_t index = entry.size(); index > 0; --index) {
            const Local& local = entry[index - 1];
            if (local.lifetime_anchor) {
                *function.returned_value = lowering.bind(local.version, BodyLowering::anonymous_place(local.spelling),
                                                         boolean_literal(true, cursor),
                                                         std::move(*function.returned_value), cursor, boolean_type());
                continue;
            }
            if (local.tracks_initialization) {
                *function.returned_value =
                    lowering.bind(local.version, place_of(entry, index - 1), boolean_literal(false, cursor),
                                  std::move(*function.returned_value), cursor, boolean_type());
                continue;
            }
            // A leaf of the implicit object enters as the parameter it is.
            if (signature.receiver.has_value() &&
                clang_equalCursors(local.declaration, signature.receiver->record) != 0) {
                const std::optional<std::size_t> leaf = signature.receiver->leaf_at(local.path);
                if (!leaf.has_value()) {
                    function.returned_value.reset();
                    lowering.rejection = "the implicit object's '" + local.spelling + "' is not one of its leaves";
                    break;
                }
                Expr value;
                value.type = function.parameters[*leaf].type;
                value.location = function.location;
                value.node = ParameterRef{static_cast<std::uint32_t>(*leaf), local.spelling};
                *function.returned_value = lowering.bind(local.version, place_of(entry, index - 1), std::move(value),
                                                         std::move(*function.returned_value), cursor);
                continue;
            }
            const std::optional<std::uint32_t> position = signature.position_of(local.declaration);
            if (!position.has_value()) {
                function.returned_value.reset();
                lowering.rejection = "'" + local.spelling + "' is not a parameter of this body";
                break;
            }
            Expr value;
            value.type = function.parameters[*position].type;
            value.location = function.location;
            value.node = ParameterRef{*position, take(clang_getCursorSpelling(local.declaration))};
            // A member entry holds a projection of the parameter's value rather
            // than the whole of it: the parameter arrives as one value, and its
            // members are the places inside that value.
            bool projected = true;
            for (const PlaceStep& step : local.path) {
                if (step.index >= value.type.projections.size()) {
                    projected = false;
                    break;
                }
                Expr component;
                component.type = value.type.projections[step.index];
                component.location = value.location;
                component.node = Projection{step.index, {std::move(value)}};
                value = std::move(component);
            }
            if (!projected) {
                function.returned_value.reset();
                lowering.rejection = "parameter '" + take(clang_getCursorSpelling(local.declaration)) +
                                     "' has a member this implementation cannot state as a projection of it";
                break;
            }
            *function.returned_value = lowering.bind(local.version, place_of(entry, index - 1), std::move(value),
                                                     std::move(*function.returned_value), cursor);
        }
    }
    if (!function.returned_value) {
        function.body_rejection = lowering.rejection.empty() ? "every path must return a value" : lowering.rejection;
    }
    function.loop_invariants = std::move(lowering.consumed_invariants);
    function.path_contradictions = std::move(lowering.consumed_contradictions);
    function.path_splits = std::move(lowering.consumed_splits);
    function.unsafe_regions = std::move(lowering.consumed_unsafe);
    function.exposed_calls = lowering.uncovered(std::move(lowering.exposed_calls));
    std::ranges::move(lowering.terminating_initializers(construction), std::back_inserter(function.exposed_calls));
    std::ranges::move(lowering.terminating_sites(scanned), std::back_inserter(function.exposed_calls));
    if (executable_state) {
        std::vector<Function::ExposedCall> passing = lowering.argument_sites(scanned);
        for (const CXCursor lambda_body : instantiated) {
            std::ranges::move(lowering.argument_sites(lambda_body), std::back_inserter(passing));
        }
        std::ranges::move(passing, std::back_inserter(function.exposed_calls));
    }
    if (function.returned_value) {
        note_sum_models(*function.returned_value, lowering.library_models);
    }
    function.library_models.assign(lowering.library_models.begin(), lowering.library_models.end());
}

} // namespace cppl::clangbridge::detail

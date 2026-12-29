#include "lowering.hpp"

#include "access.hpp"
#include "aggregate_values.hpp"
#include "bit_fields.hpp"
#include "bound_members.hpp"
#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/storage.hpp"
#include "passed_objects.hpp"
#include "places.hpp"
#include "pointee_values.hpp"
#include "signature.hpp"
#include "smart_pointers.hpp"
#include "types.hpp"
#include "unsafe.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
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
    return entry.symbolic && !entry.is_deref() && !entry.external && !entry.held &&
           !unconfined.contains(clang_hashCursor(entry.declaration));
}

// Wrap `body` in an opaque binding for each dereference place formed while
// the statement was lowered, outermost first so each version is bound
// before anything reads it.
Expr BodyLowering::bind_formed_derefs(Expr body, CXCursor at) {
    // A bound owed of an earlier place may read what this statement binds.
    std::ranges::stable_partition(formed_derefs, [](const Local& entry) { return !entry.bound_only; });
    for (const Local& entry : std::ranges::reverse_view(formed_derefs)) {
        // A place unsafe code left at a version of its own owes nothing more.
        if (entry.left.has_value()) {
            body = bind_left(entry, std::move(body), at);
            continue;
        }
        if (!entry.bound_only && torn.contains(entry.version)) {
            body = bind_left(entry, std::move(body), at);
        } else if (!entry.bound_only) {
            Locals one{entry};
            // An element selected at a term among places this body tracks is
            // the one its indices select (`selected_value`); any other is caller
            // storage or undecided, and holds a value nothing states.
            if (const auto selected = selected_values.find(entry.version); selected != selected_values.end()) {
                body = bind(entry.version, place_of(one, 0), selected->second, std::move(body), at, entry.type);
            } else {
                body = unknown(one, 0, std::move(body), at, confined_element(entry));
            }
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

void BodyLowering::owe_extent(const StatedCapability& stated) {
    if (stated.extent.empty()) {
        return;
    }
    Expr index;
    index.type = stated.extent.front().type;
    index.location = stated.extent.front().location;
    index.node = IntLiteral{0};
    owe_bound(std::move(index), stated.extent.front());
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
const StatedCapability* BodyLowering::granted_capability(const Locals& state, std::uint32_t parameter,
                                                         Capability::Kind kind) const {
    if (capabilities == nullptr || state.revoked.has_value()) {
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

bool BodyLowering::granted(const Locals& state, std::uint32_t parameter, Capability::Kind kind) const {
    return granted_capability(state, parameter, kind) != nullptr;
}

// Why dereferencing pointer parameter `spelling` is refused for want of the
// capability `required`.
std::string BodyLowering::capability_refusal(const Locals& state, const std::string& spelling,
                                             Capability::Kind required) const {
    const bool writing = required == Capability::Kind::Writable;
    const bool nullable = capabilities != nullptr && std::ranges::any_of(*capabilities, [&](const auto& stated) {
                              return stated.nullable && stated.kind == required && stated.spelling == spelling;
                          });
    return std::string(writing ? "writing through '" : "reading '") + spelling + "' requires '" +
           (writing ? "writable(" : "readable(") + spelling + ")', " +
           (state.revoked.has_value() ? revocation(*state.revoked)
            : nullable ? "which the contract states only where '" + spelling + "' is not null, and no test of '" +
                             spelling + " != nullptr' leads here"
                       : "which was not established; 'p != nullptr' does not imply it");
}

// Whether a normal return states the storage the caller can see afterwards:
// a void function's, and one taking a parameter by reference. A member
// function's implicit object is such storage whenever it has a leaf, since
// each leaf is a reference parameter (SPEC.md CLASS-008).
bool BodyLowering::has_post_state() const {
    return executable_state &&
           (result_type.kind == TypeKind::Void || signature.leaves() != 0 || signature.observed != nullptr ||
            signature.bound != nullptr || std::ranges::any_of(parameters, [](CXCursor parameter) {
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
            // A by-value parameter contributes its entry value, including
            // both projections of an incoming owner (STDOBL-024).
            const auto written = clang_getCursorType(parameters[index]);
            if (auto owner = owner_parameter(written))
                input.type = std::move(*owner);
            else
                input.type = convert_type(written, 0, ReferenceModel::Referent, nullptr,
                                          destroyed_as_passed(parameters[index]) ? DestructorModel::Scoped
                                                                                 : DestructorModel::Refused);
            input.location = presumed_location(clang_getCursorLocation(at));
            input.node = ParameterRef{signature.position(index), bridge::parameter_spelling(parameters[index])};
            state.operands.push_back(std::move(input));
        }
    }
    // What the function leaves in each object its contract speaks of through a
    // pointer parameter (SPEC.md STORAGE-013).
    if (!return_pointees(*this, locals, at, state.operands)) {
        return unsupported_expression(at, "an object the contract speaks of through a pointer parameter is not "
                                          "tracked where the function returns");
    }
    // What a destructor leaves in each object a reference member of its class
    // designates (SPEC.md CLASS-044).
    if (!return_bound(*this, locals, at, state.operands)) {
        return unsupported_expression(at, "an object a reference member designates is not tracked where the "
                                          "destructor returns");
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
        Expr whole = level.pointee.has_value() ? pointee_at(locals, level, at)
                                               : aggregates::object_at(locals, frame_of(signature), level.declaration,
                                                                       level.path, level.type, at, level.terms);
        if (std::holds_alternative<Unsupported>(whole.node)) {
            return whole;
        }
        assembled_states.push_back(
            AssembledState{next_version++, std::move(whole),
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

} // namespace cppl::clangbridge::detail

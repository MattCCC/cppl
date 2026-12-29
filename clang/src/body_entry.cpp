#include "access.hpp"
#include "aggregate_values.hpp"
#include "assumed_storage.hpp"
#include "bound_members.hpp"
#include "closures.hpp"
#include "constructors.hpp"
#include "continuation.hpp"
#include "conversions.hpp"
#include "coroutines.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/source/storage.hpp"
#include "decompositions.hpp"
#include "expressions.hpp"
#include "function_try.hpp"
#include "ghost.hpp"
#include "lowering.hpp"
#include "misaligned_storage.hpp"
#include "noexcept_bodies.hpp"
#include "out_parameters.hpp"
#include "places.hpp"
#include "pointee_values.hpp"
#include "refinement_scope.hpp"
#include "refinements.hpp"
#include "refused_casts.hpp"
#include "refused_constructs.hpp"
#include "sequences.hpp"
#include "signature.hpp"
#include "smart_pointers.hpp"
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
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::take;

void extract_body(Function& function, CXCursor cursor, const Signature& signature, const std::string& invariant_prefix,
                  const RefinementScope& refinements, bool executable_state,
                  const std::vector<StatedCapability>* capabilities, UnsafeEffects& unsafe_effects,
                  const std::vector<Selection::InvariantForm>& invariant_forms) {
    const std::vector<CXCursor>& parameters = signature.parameters;
    std::vector<CXCursor> members = children_of(cursor);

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
    std::optional<Coroutine> coroutine;
    if (body_index == members.size() && executable_state) {
        for (std::size_t index = 0; index < members.size(); ++index) {
            coroutine = immediate_coroutine(cursor, members[index], signature);
            if (coroutine) {
                body_index = index;
                members[index] = coroutine->block;
                break;
            }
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
    function.hidden_state = hidden_effect_in(members[body_index]);
    if (coroutine)
        function.hidden_state = "it allocates a coroutine frame (SPEC.md PURE-002, EXPR-030)";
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
    lowering.runs_unsafe = unsafe_effects.of(cursor);
    lowering.scalar_lifetimes =
        executable_state && !tried && !signature.receiver && lowering.closed_scalar_lifetimes(statements);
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
        lowering.plan_unwinding(signature.receiver->record, construction.delegation.has_value());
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
        if (!signature.receiver) {
            function.body_rejection = "the destructor has no modeled object to unwind";
            return;
        }
        lowering.plan_unwinding(signature.receiver->record, false);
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
        if (!refused) {
            refused = assumed_storage(lambda_body, invariant_prefix);
        }
        if (!refused) {
            refused = misaligned_storage(lambda_body, invariant_prefix);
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
    // Whatever storage an unsafe block reaches, it may write, and it may keep the address
    // and write through it later, from another unsafe block that never names it.
    // So every such name is treated as escaped, which is what makes each unsafe
    // block reach it, and as unconfined, since the writes there owed no
    // refinement (SPEC.md UNSAFE-003, TRUST.md TCB-UNSAFE-002).
    const std::vector<CXCursor> unsafe_blocks = unsafe_blocks_in(members[body_index], invariant_prefix);
    for (const CXCursor block : unsafe_blocks) {
        for (const unsigned named : unsafe_storage_names(block)) {
            lowering.escaped.insert(named);
            lowering.unconfined.insert(named);
        }
    }
    function.unsafe_throwing =
        lowering.unsafe_throwing(uncaught_unsafe_blocks(cursor, members[body_index], invariant_prefix), true);
    function.throwing_sites = lowering.body_throwing_sites(scanned);
    if (coroutine)
        function.throwing_sites.push_back(
            Function::ExposedCall{"", "coroutine frame allocation", "", function.location});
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
    if (std::optional<std::string> library =
            unmodeled_library_use(scanned, invariant_prefix, &lowering.closed_owners)) {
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
    // So is a promise of what storage is reached by or how it is aligned, which
    // the compiler believes (SPEC.md DECLCOVER-021).
    if (std::optional<std::string> storage = assumed_storage(scanned, invariant_prefix)) {
        function.body_rejection = std::move(*storage);
        return;
    }
    // So are a reference and a pointer to storage that lies where its type does
    // not allow, and a call of a member function on it (SPEC.md
    // DEFINEDBEHAVIOR-011).
    if (std::optional<std::string> storage = misaligned_storage(scanned, invariant_prefix)) {
        function.body_rejection = std::move(*storage);
        return;
    }
    // A function declared not to throw neither throws nor calls what may; a
    // verified callee is shown not to once every body is known
    // (`terminating_sites`; SPEC.md DEFINEDBEHAVIOR-026, EXCEPTCONCUR-002). The
    // handlers of a destructor's own `try` may catch each exception, which the
    // scan of its definition reads as it reads any other `try` statement.
    if (std::optional<std::string> escape =
            noexcept_escape(cursor, destroying ? cursor : members[body_index], invariant_prefix, signature.verified,
                            signature.cxx17_or_later)) {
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
    if (executable_state && function.result.representation.kind == source::RepresentationKind::StringView) {
        function.body_rejection = "returning a string_view requires evidence of the backing lifetime (STDOBL-018)";
        return;
    }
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
    // STDOBL-024. A caller supplies the initialized object or an empty
    // owner. Neither its presence nor any particular payload is assumed.
    Locals entry;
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
        if (parameter.type.representation.kind == source::RepresentationKind::UniquePtr) {
            const auto position = signature.position(index);
            const auto name = take(clang_getCursorSpelling(parameters[index]));
            if (!lowering.granted(entry, position, Capability::Kind::Readable)) {
                // An unused standard handle only runs its ordinary default
                // destructor. It never observes the pointee's value.
                const auto mentions = [](CXCursor node, CXCursor, CXClientData data) {
                    const auto& owner = *static_cast<const CXCursor*>(data);
                    return clang_equalCursors(clang_getCursorReferenced(node), owner) ? CXChildVisit_Break
                                                                                      : CXChildVisit_Recurse;
                };
                auto owner = parameters[index];
                if (!clang_visitChildren(scanned, mentions, &owner))
                    continue;
                function.body_rejection = std::string("the incoming owner '")
                                              .append(name)
                                              .append("' requires 'readable(")
                                              .append(name)
                                              .append(")' for its storage when present (STDOBL-024)");
                return;
            }
            if (parameter.passing != source::ParameterPassing::Value || signature.receiver || tried ||
                !owner_observations_only(scanned) ||
                std::ranges::any_of(function.parameters,
                                    [](const auto& other) {
                                        return other.passing != source::ParameterPassing::Value ||
                                               (other.type.representation.kind !=
                                                    source::RepresentationKind::UniquePtr &&
                                                !scalar_type(other.type));
                                    }) ||
                (!scalar_type(function.result) && function.result.kind != TypeKind::Void)) {
                function.body_rejection = "an incoming scalar owner permits only read-only observations (STDOBL-024)";
                return;
            }
            entry.readable_owners.emplace_back(parameters[index], position);
            lowering.library_models.insert(source::RepresentationKind::UniquePtr);
            continue;
        }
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
        // (RFC 0020 §3, §7). No code outside this function holds its address:
        // a span's constructors keep none, and a trivially copyable object may
        // reach the parameter as a copy, whatever kept the original's
        // ([class.temporary]).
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
            if (source::is_sequence_view(parameter.type.representation.kind)) {
                if (parameter.passing != source::ParameterPassing::Value) {
                    const std::string view =
                        parameter.type.representation.kind == source::RepresentationKind::Span ? "span" : "string_view";
                    function.body_rejection =
                        std::string(view).append(" parameter '").append(name).append("' is modeled only by value");
                    return;
                }
                const auto position = signature.position(index);
                if (lowering.granted(entry, position, Capability::Kind::ValidRange) ||
                    lowering.granted(entry, position, Capability::Kind::Readable) ||
                    lowering.granted(entry, position, Capability::Kind::Writable))
                    entry.valid_ranges.push_back(position);
                // Only a prefix removal can change a character view's
                // origin. Give that parameter its own versioned root.
                if (parameter.type.representation.kind != source::RepresentationKind::StringView ||
                    !shifts_character_view(scanned, parameters[index]))
                    continue;
            }
            Local root{.declaration = parameters[index],
                       .type = parameter.type,
                       .external = source::aliases_storage(parameter.passing),
                       .spelling = name};
            root.sequence = Local::Sequence{};
            root.sequence->kind = parameter.type.representation.kind;
            root.sequence->element = std::move(*element);
            root.sequence->external_elements = source::is_sequence_view(parameter.type.representation.kind) ||
                                               source::aliases_storage(parameter.passing);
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
            } else if (lowering.runs_unsafe && clang_getCanonicalType(passed).kind == CXType_Record) {
                // Unsafe code may write it all the same, so it is followed
                // whole, as one a reference designates is.
                candidates.push_back(Local{
                    .declaration = parameters[index], .type = parameter.type, .spelling = name, .read_only = true});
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
    // is refused rather than followed by a stale value (SPEC.md UNSAFE-005). So
    // is one that may change an object followed whole for unsafe code alone.
    for (const CXCursor parameter : parameters) {
        const bool tracked = std::ranges::any_of(candidates, [&](const Local& candidate) {
            return clang_equalCursors(candidate.declaration, parameter) != 0 &&
                   (candidate.external || !candidate.read_only);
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
    // Every tracked parameter is followed where unsafe code may reach it.
    std::vector<bool> needed(candidates.size(), lowering.has_post_state() || lowering.runs_unsafe);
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
    // The objects the contract speaks of through its pointer parameters are
    // places from here, so every write that may reach one leaves it unknown.
    if (!enter_pointees(lowering, entry)) {
        function.body_rejection = lowering.rejection.empty()
                                      ? "an object the contract speaks of through a pointer parameter is not tracked"
                                      : lowering.rejection;
        return;
    }
    // So is what each reference member of a destructor's class designates.
    enter_bound(lowering, entry);
    // Code outside this function may hold the address of an object it takes by
    // value: C++ makes what a call or a constructor yields in the parameter's
    // place, and a container moved into it brings its storage along
    // ([dcl.init.general], [class.copy.elision]). So unsafe code this body runs
    // reaches one from the start (TRUST.md TCB-UNSAFE-002).
    for (const CXCursor parameter : parameters) {
        if (clang_getCanonicalType(clang_getCursorType(parameter)).kind == CXType_Record) {
            entry.kept.objects.insert(clang_hashCursor(parameter));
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
    if (coroutine) {
        // The promise's return object is independent of the completion
        // operand. Bind each evaluation once in the order of the user block.
        auto value = lowering.give_back(build_expression(coroutine->result, routed, entry, 0), entry, cursor);
        for (auto it = coroutine->operands.rbegin(); value && it != coroutine->operands.rend(); ++it) {
            value = lowering.bind(lowering.next_version++, BodyLowering::anonymous_place("coroutine operand"),
                                  build_expression(*it, routed, entry, 0), std::move(*value), *it);
        }
        function.returned_value = std::move(value);
    } else {
        function.returned_value = constructing ? lowering.lower_construction(construction, 0, body, entry)
                                               : lowering.lower_statements(body, entry, 0);
    }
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
            // What the contract speaks of through a pointer enters as the
            // value the call found there.
            if (std::optional<Expr> found = entered_pointee(lowering, local, function.location)) {
                *function.returned_value = lowering.bind(local.version, place_of(entry, index - 1), std::move(*found),
                                                         std::move(*function.returned_value), cursor);
                continue;
            }
            if (std::optional<Expr> found = entered_bound(lowering, local, function.location)) {
                *function.returned_value = lowering.bind(local.version, place_of(entry, index - 1), std::move(*found),
                                                         std::move(*function.returned_value), cursor);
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
    function.unknown_causes = std::move(lowering.causes);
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

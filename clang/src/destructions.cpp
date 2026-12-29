#include "access.hpp"
#include "bound_members.hpp"
#include "continuation.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "defaulted_members.hpp"
#include "dispatch.hpp"
#include "lowering.hpp"
#include "places.hpp"
#include "refinements.hpp"
#include "signature.hpp"
#include "symbols.hpp"
#include "types.hpp"
#include "unsafe.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <ranges>
#include <string>
#include <unordered_set>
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
// longer holds its list. An if or for initializer keeps its declaration
// list open through the enclosing statement. An exception leaving the
// list runs the same destructors as it passes to a handler or out of the
// function (unwinding.cpp, handlers.cpp).
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;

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

// Where the first entry of the live object `declaration` stands in `locals`.
std::optional<std::size_t> live_entry(const Locals& locals, CXCursor declaration) {
    // Prefer a complete-object token. It is not consumed by an earlier base
    // step of the same destruction and distinguishes successive executions
    // of a declaration in loop lowering.
    for (std::size_t end = locals.size(); end != 0; --end) {
        const auto entry = end - 1;
        if (locals[entry].lifetime_anchor && !locals[entry].destroyed &&
            clang_equalCursors(locals[entry].declaration, declaration) != 0)
            return entry;
    }
    // A field may have been established while construction is still in
    // progress. It does not establish the lifetime of the complete object.
    return std::nullopt;
}

} // namespace

bool BodyLowering::needs_destruction_plan(CXType declared) const {
    const auto plan = destruction_plan(declared);
    return !plan || !plan->empty();
}

std::expected<std::vector<BodyLowering::DestructionStep>, std::string> BodyLowering::destruction_plan(
    CXType declared, bool include_self) const {
    std::vector<DestructionStep> steps;
    const CXType root = clang_getCanonicalType(declared);
    if (root.kind != CXType_Record && root.kind != CXType_ConstantArray)
        return steps;
    // Top-level supported library objects retain their separate summaries.
    // If such an object is a subobject of a user's destructor and actually
    // runs code, the generic plan below refuses it instead of omitting it.
    if (root.kind == CXType_Record &&
        library_kind(clang_getTypeDeclaration(root)) != source::RepresentationKind::Record)
        return steps;
    if (!requires_program_destruction(root))
        return steps;
    if (signature.verified == nullptr || signature.unsafe_effects == nullptr)
        return std::unexpected("effectful destruction has no verified callable inventory");
    struct Identity {
        CXCursor record;
        std::vector<PlaceStep> prefix;
    };
    std::vector<Identity> visited;
    std::vector<std::vector<PlaceStep>> used;
    std::size_t budget = 4096;
    CXCursor declared_part = clang_getNullCursor(); // of the root, being destroyed
    // Virtual subobjects belong to one complete object. Gather their exact
    // initialization order by depth-first, declaration-order traversal,
    // recording a virtual base only after its own virtual prerequisites.
    // This is a separate inventory from field layout, which cannot determine
    // destruction order when bases are empty or shared.
    const auto virtual_order = [&](CXType complete) -> std::expected<std::vector<CXType>, std::string> {
        std::vector<CXType> ordered;
        std::vector<CXCursor> seen_virtual;
        std::vector<CXCursor> active;
        std::size_t remaining = 4096;
        const auto visit = [&](const auto& recurse, CXType current,
                               unsigned depth) -> std::expected<void, std::string> {
            current = clang_getCanonicalType(current);
            if (current.kind != CXType_Record || depth > kMaxPlaceDepth || remaining == 0)
                return std::unexpected("virtual destruction hierarchy exceeds its resolved bounds");
            --remaining;
            const auto identity = clang_getCanonicalCursor(clang_getTypeDeclaration(current));
            if (clang_Cursor_isNull(clang_getCursorDefinition(identity)) ||
                std::ranges::any_of(active, [&](CXCursor known) { return clang_equalCursors(known, identity); }))
                return std::unexpected("virtual destruction has incomplete or cyclic base identity");
            active.push_back(identity);
            std::vector<CXCursor> bases;
            clang_visitCXXBaseClasses(
                current,
                [](CXCursor base, CXClientData data) {
                    auto& out = *static_cast<std::vector<CXCursor>*>(data);
                    out.push_back(base);
                    return out.size() >= 4096 ? CXVisit_Break : CXVisit_Continue;
                },
                &bases);
            if (bases.size() >= 4096)
                return std::unexpected("too many virtual base edges");
            for (const auto specifier : bases) {
                const auto type = clang_getCanonicalType(clang_getCursorType(specifier));
                const auto target = clang_getCanonicalCursor(clang_getTypeDeclaration(type));
                const bool shared = clang_isVirtualBase(specifier) != 0;
                if (shared && std::ranges::any_of(seen_virtual,
                                                  [&](CXCursor known) { return clang_equalCursors(known, target); }))
                    continue;
                if (auto result = recurse(recurse, type, depth + 1); !result)
                    return result;
                if (shared) {
                    seen_virtual.push_back(target);
                    ordered.push_back(type);
                }
            }
            active.pop_back();
            return {};
        };
        if (auto result = visit(visit, complete, 0); !result)
            return std::unexpected(result.error());
        return ordered;
    };
    const auto descend = [&](const auto& walk, CXType current, CXType owner, const std::vector<PlaceStep>& prefix,
                             bool self, unsigned depth) -> std::expected<void, std::string> {
        if (depth >= kMaxPlaceDepth || prefix.size() >= kMaxPlaceDepth || budget == 0)
            return std::unexpected("destruction hierarchy exceeds its limit");
        --budget;
        current = clang_getCanonicalType(current);
        if (!requires_program_destruction(current))
            return {};
        if (current.kind == CXType_ConstantArray) {
            const auto count = clang_getArraySize(current);
            if (count < 0 || count > 256)
                return std::unexpected("array destruction has no bounded resolved extent");
            const auto element = clang_getCanonicalType(clang_getArrayElementType(current));
            for (auto i = count; i > 0; --i) {
                auto path = prefix;
                path.push_back(PlaceStep{PlaceStep::Kind::Element, static_cast<std::uint32_t>(i - 1)});
                auto next = walk(walk, element, element, path, true, depth + 1);
                if (!next)
                    return next;
            }
            return {};
        }
        if (current.kind != CXType_Record ||
            library_kind(clang_getTypeDeclaration(current)) != source::RepresentationKind::Record)
            return std::unexpected("effectful library or non-record subobject destruction requires its own summary");
        const auto record = clang_getCanonicalCursor(clang_getTypeDeclaration(current));
        const auto definition = clang_getCursorDefinition(record);
        if (clang_Cursor_isNull(definition) || clang_getCursorKind(definition) == CXCursor_UnionDecl ||
            !clang_Cursor_isNull(clang_getSpecializedCursorTemplate(definition)))
            return std::unexpected("destruction subobject is incomplete, a union or a template specialization");
        if (std::ranges::any_of(visited, [&](const Identity& known) {
                return known.prefix == prefix && clang_equalCursors(known.record, record) != 0;
            }))
            return std::unexpected("destruction has a repeated or shared subobject");
        visited.push_back({record, prefix});
        if (effectful_base_destruction(owner) && !bridge::base_decomposition(owner))
            return std::unexpected("effectful base destruction has no unique subobject embedding");
        const bool whole = clang_equalTypes(owner, current) != 0;
        const auto fields = bridge::record_fields(current);
        const auto owner_fields = bridge::record_fields(owner);
        std::optional<std::vector<std::size_t>> embedding;
        if (!whole)
            embedding = bridge::base_positions(current, owner);
        if (!whole && (!embedding || embedding->size() != fields.size()))
            return std::unexpected("destructor receiver is not a unique base of the containing object");
        const auto field_path = [&](std::size_t index) -> std::optional<std::vector<PlaceStep>> {
            if (index >= fields.size())
                return std::nullopt;
            const auto slot = embedding ? (*embedding)[index] : index;
            if (slot >= owner_fields.size() || !clang_equalCursors(clang_getCanonicalCursor(fields[index]),
                                                                   clang_getCanonicalCursor(owner_fields[slot])))
                return std::nullopt;
            auto path = prefix;
            path.push_back(PlaceStep{PlaceStep::Kind::Field, static_cast<std::uint32_t>(slot)});
            return path;
        };
        const auto destructor = self ? provided_destructor(record) : std::nullopt;
        if (self && user_destructor(current) && !destructor)
            return std::unexpected("provided destructor has no resolved declaration");
        if (destructor) {
            if (!whole) {
                auto virtuals = virtual_order(current);
                if (!virtuals)
                    return std::unexpected(virtuals.error());
                // A base invocation skips virtual cleanup. It has the same
                // observable calls only if every skipped destructor is
                // trivial in the program model. The disjoint-leaf check
                // below also rules out a second reader of shared state.
                if (std::ranges::any_of(*virtuals, requires_program_destruction))
                    return std::unexpected(
                        "a provided intermediate destructor requires a distinct base-object contract");
            }
            const auto target = clang_getCanonicalCursor(*destructor);
            const auto unmodeled = [&](const char* reason) {
                return std::unexpected("destructor '" + qualified_name_of(target) +
                                       "' runs where the object's lifetime ends, and its effects are not modeled: " +
                                       reason + " (SPEC.md CLASS-020)");
            };
            // Each object of the plan is complete, or the base one of its own
            // class holds, so a virtual destructor is the one its class names.
            if (clang_CXXMethod_isDeleted(target))
                return unmodeled("it is deleted");
            if (clang_Cursor_isNull(clang_getCursorDefinition(target)))
                return unmodeled("it is not defined in this translation unit");
            if (!std::ranges::contains(*signature.verified, physical_offset(target)))
                return unmodeled("it is not verified");
            auto receiver = receiver_of(target, refinements);
            if (!receiver)
                return std::unexpected(receiver.error());
            DestructionStep step;
            step.destructor = target;
            step.declared = declared_part;
            step.object = prefix;
            for (auto leaf : receiver->leaves) {
                if (leaf.path.empty() || leaf.path.front().kind != PlaceStep::Kind::Field)
                    return std::unexpected("destructor receiver leaf does not name a field");
                auto path = field_path(leaf.path.front().index);
                if (!path)
                    return std::unexpected("destructor receiver field is outside its embedding");
                path->insert(path->end(), leaf.path.begin() + 1, leaf.path.end());
                if (path->size() > kMaxPlaceDepth || std::ranges::contains(used, *path))
                    return std::unexpected("destruction receiver leaves overlap or escape the complete object");
                used.push_back(*path);
                leaf.path = std::move(*path);
                step.embedded.push_back(std::move(leaf));
            }
            if (steps.size() >= kMaxExpressionDepth)
                return std::unexpected("destruction call sequence exceeds its lowering limit");
            steps.push_back(std::move(step));
            // Its contract is checked over its body AND its subobject calls
            // at normal return. Scheduling those again would double-destroy.
            return {};
        }
        // First the actual members declared by this class, in reverse order.
        // Inherited fields are not members of this destruction phase: the
        // corresponding base destructor will destroy them instead.
        for (std::size_t i = fields.size(); i > 0; --i) {
            const auto field = fields[i - 1];
            if (!clang_equalCursors(clang_getCanonicalCursor(clang_getCursorSemanticParent(field)), record))
                continue;
            const auto type = clang_getCanonicalType(clang_getCursorType(field));
            if (!requires_program_destruction(type))
                continue;
            auto path = field_path(i - 1);
            if (!path)
                return std::unexpected("member destruction has no exact receiver path");
            if (depth == 0)
                declared_part = field;
            auto next = walk(walk, type, type, *path, true, depth + 1);
            if (!next)
                return next;
        }
        std::vector<CXCursor> bases;
        clang_visitCXXBaseClasses(
            current,
            [](CXCursor base, CXClientData data) {
                static_cast<std::vector<CXCursor>*>(data)->push_back(base);
                return CXVisit_Continue;
            },
            &bases);
        // Then direct bases in reverse declaration order, not layout order.
        for (const CXCursor base : std::ranges::reverse_view(bases)) {
            const auto type = clang_getCanonicalType(clang_getCursorType(base));
            if (clang_isVirtualBase(base) || !requires_program_destruction(type))
                continue;
            if (depth == 0)
                declared_part = base;
            auto next = walk(walk, type, owner, prefix, true, depth + 1);
            if (!next)
                return next;
        }
        // Only a complete object (including a complete member/array element)
        // owns virtual-base destruction. Intermediate implicit destructors
        // skip those edges. Destroy virtual subobjects once, in the reverse
        // of the independent initialization inventory above.
        if (whole) {
            auto virtuals = virtual_order(current);
            if (!virtuals)
                return std::unexpected(virtuals.error());
            for (const CXType shared : std::ranges::reverse_view(*virtuals)) {
                if (!requires_program_destruction(shared))
                    continue;
                if (depth == 0)
                    declared_part = clang_getCanonicalCursor(clang_getTypeDeclaration(shared));
                auto next = walk(walk, shared, owner, prefix, true, depth + 1);
                if (!next)
                    return next;
            }
        }
        return {};
    };
    if (auto planned = descend(descend, root, root, {}, include_self, 0); !planned)
        return std::unexpected(planned.error());
    if (include_self && steps.empty())
        return std::unexpected("effectful destruction yielded no callable steps");
    return steps;
}

// Records all destruction on the local where its scope ends. The same
// schedule is consumed by every normal and exceptional scope transition.
std::optional<std::string> BodyLowering::schedule_destruction(CXCursor declaration, std::vector<DestructionStep> steps,
                                                              const std::string& name, const Continuation& next) {
    if (steps.empty())
        return "empty effectful destruction plan";
    const auto refusal = [&] {
        return "local '" + name + "' is declared where its lifetime does not end with a block: the destructor '" +
               qualified_name_of(steps.front().destructor) +
               "' runs where it ends, which is modeled only for a local a statement of a block declares (SPEC.md "
               "CLASS-005)";
    };
    if (next.statements == nullptr || next.index == 0 || next.index > next.statements->size())
        return refusal();
    if (next.outer != nullptr) {
        if (next.outer->dispatch || next.outer->decision)
            return refusal();
        if (next.outer->header || next.outer->branch) {
            const auto* end = next.outer->header ? next.outer->header->exit : next.outer->branch->exit;
            if (!end || !end->outer || end->statements != next.statements || end->index != next.statements->size())
                return refusal();
        }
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
    const auto known = std::ranges::find_if(destructions, [&](const Destruction& scheduled) {
        return clang_equalCursors(scheduled.declaration, declaration) != 0;
    });
    if (known == destructions.end()) {
        destructions.push_back(Destruction{declaration, std::move(steps), next.statements, name});
    } else {
        if (known->steps.size() != steps.size())
            return "a destruction schedule changed across control-flow paths";
        for (std::size_t i = 0; i < steps.size(); ++i) {
            const auto& a = known->steps[i];
            const auto& b = steps[i];
            if (!clang_equalCursors(a.destructor, b.destructor) || a.embedded.size() != b.embedded.size())
                return "a destruction target changed across control-flow paths";
            for (std::size_t j = 0; j < a.embedded.size(); ++j) {
                if (a.embedded[j].path != b.embedded[j].path ||
                    !bridge::same_modeled_value(a.embedded[j].type, b.embedded[j].type) ||
                    a.embedded[j].type.refinements != b.embedded[j].type.refinements)
                    return "a destruction receiver changed across control-flow paths";
            }
        }
        // A block that follows a branch is lowered once for every path that
        // reaches it, each time from a statement list of its own, and the
        // lowering of one path ends before the next begins. The declaration is
        // the same one, so the block is: this path's list is its scope now.
        known->scope = next.statements;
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
    // The continuation may schedule another local and grow `destructions`.
    // Copy plans before running it: no pointer into that vector survives a
    // call which recursively lowers later statements.
    std::vector<Destruction> leaving;
    leaving.reserve(ending.size());
    for (const auto& [entry, scheduled] : ending) {
        leaving.push_back(*scheduled);
    }
    return destroy_each(leaving, 0, locals, at, then);
}

// Run exactly one call per planned subobject, in C++ destruction order.
// Calls owe preconditions and carry trust/totality dependencies through the
// existing contract machinery. Each embedded leaf is invalidated before the
// next subobject is approached; no dead storage is handed to another call.
std::optional<Expr> BodyLowering::run_destruction(const std::vector<DestructionStep>& steps, std::size_t index,
                                                  CXCursor root, const Locals& locals, CXCursor at,
                                                  const Branch& then) {
    if (index == steps.size())
        return then(locals);
    if (index > steps.size() || clang_Cursor_isNull(root) || steps.size() > kMaxExpressionDepth)
        return reject("malformed destruction plan");
    return forming(clang_Cursor_isNull(at) ? root : at,
                   [&] { return run_destruction_step(steps, index, root, locals, at, then); });
}

std::optional<Expr> BodyLowering::run_destruction_step(const std::vector<DestructionStep>& steps, std::size_t index,
                                                       CXCursor root, const Locals& locals, CXCursor at,
                                                       const Branch& then) {
    const auto& step = steps[index];
    const auto where = clang_Cursor_isNull(at) ? root : at;
    const auto receiver = receiver_of(step.destructor, refinements);
    if (!receiver || receiver->leaves.size() != step.embedded.size())
        return reject("a destruction target's receiver changed after planning");
    Call call;
    call.callee_usr = symbol_of(step.destructor);
    call.callee_name = qualified_name_of(step.destructor);
    if (call.callee_usr.empty())
        return reject("a destruction target has no callable identity");
    Locals after = locals;
    std::vector<std::size_t> consumed;
    for (std::size_t i = 0; i < step.embedded.size(); ++i) {
        const auto& leaf = step.embedded[i];
        const auto entry = find_local(locals, root, leaf.path);
        if (!entry || *entry >= after.size() || after[*entry].destroyed || after[*entry].referent ||
            std::ranges::contains(consumed, *entry) || !bridge::same_modeled_value(leaf.type, after[*entry].type) ||
            leaf.type.refinements != after[*entry].type.refinements ||
            !bridge::same_modeled_value(leaf.type, receiver->leaves[i].type) ||
            leaf.type.refinements != receiver->leaves[i].type.refinements)
            return reject("a destructor is handed an absent, dead, aliased or differently typed receiver leaf");
        consumed.push_back(*entry);
        Expr read = read_place(locals, *entry, where);
        if (auto* checked = std::get_if<InitializedRead>(&read.node))
            checked->site = InitializedRead::Site::Destroyed;
        call.arguments.push_back(std::move(read));
        after[*entry].destroyed = true;
    }
    // The destructor takes what each reference member of its class designates
    // after the places of its object, and leaves a value there: the variable
    // the local was bound to holds it from here (SPEC.md CLASS-044).
    // Each is read before any is written, and whatever else may be one of
    // them holds a value nothing states afterwards.
    std::vector<std::size_t> handed;
    std::vector<std::size_t> reached;
    const std::vector<BoundMember> followed =
        bound_members(clang_getCursorType(enclosing_record(step.destructor)), refinements);
    for (const BoundMember& member : followed) {
        const std::optional<std::size_t> place = bound_referent(locals, root, member.ordinal);
        if (!place || *place >= after.size() || after[*place].destroyed || std::ranges::contains(handed, *place) ||
            !bridge::same_modeled_value(member.type, after[*place].type))
            return reject("a destructor is handed no live object of its own for the reference member '" +
                          member.spelling + "' of its class (SPEC.md CLASS-044)");
        call.arguments.push_back(read_place(after, *place, where));
        handed.push_back(*place);
    }
    for (const std::size_t place : handed)
        for (const std::size_t changed : invalidate_aliases(place, after))
            if (!std::ranges::contains(handed, changed))
                reached.push_back(changed);
    for (std::size_t member = 0; member < handed.size(); ++member) {
        Local& place = after[handed[member]];
        place.version = next_version++;
        valid_versions.insert(place.version);
        call.effects.push_back(
            CallEffect{static_cast<std::uint32_t>(step.embedded.size() + member), place.version, place.type});
    }
    // Unsafe code the destructor runs may change whatever it reaches, the rest
    // of the object it is part of included.
    if (runs_unsafe && unsafe_effects->of(step.destructor))
        keep_object(root, after);
    if (!run_unsafely(where, step.destructor, after))
        return std::nullopt;
    auto rest = run_destruction(steps, index + 1, root, after, at, then);
    if (!rest)
        return std::nullopt;
    for (const std::size_t changed : std::ranges::reverse_view(reached))
        rest = unknown(after, changed, std::move(*rest), where);
    Expr value;
    value.type = convert_type(clang_getCursorResultType(step.destructor));
    value.location = presumed_location(clang_getCursorLocation(where));
    value.node = std::move(call);
    return bind(next_version++, anonymous_place("subobject destruction"), std::move(value), std::move(*rest), where);
}

// Each local's plan is consumed at its existing block-exit transition. Even
// fields whose type has trivial destruction are dead at the end of the plan.
std::optional<Expr> BodyLowering::destroy_each(const std::vector<Destruction>& leaving, std::size_t index,
                                               const Locals& locals, CXCursor at, const Branch& then) {
    if (index == leaving.size())
        return then(locals);
    const Destruction& ending = leaving[index];
    if (ending.steps.empty())
        return reject("scheduled destruction has no steps");
    return run_destruction(ending.steps, 0, ending.declaration, locals, at, [&](const Locals& state) {
        Locals dead = state;
        for (Local& entry : dead) {
            if (clang_equalCursors(entry.declaration, ending.declaration) != 0)
                entry.destroyed = true;
        }
        return destroy_each(leaving, index + 1, dead, at, then);
    });
}

// A destructor's own body ends before destruction of its bases, which is
// part of that destructor's verified normal return, not a second invocation
// of its contract. The terminal ReturnState records the logical snapshot at
// body end: the source postcondition is independently restricted to old(...)
// for its receiver, and no subsequent C++ expression can read this snapshot.
// All base obligations are checked before the terminal return is reached. A
// handler of the destructor's function-try-block returns with each of them
// already destroyed, by the exception it caught (function_try.cpp).
std::optional<Expr> BodyLowering::finish_return(Expr value, const Locals& locals, CXCursor at) {
    if (clang_getCursorKind(function) != CXCursor_Destructor || unwinding.ended)
        return completed(std::move(value), locals, at);
    if (!signature.receiver || value.type.kind != TypeKind::Void)
        return reject("a destructor has no resolved receiver or has a nonvoid result");
    const auto root = signature.receiver->record;
    auto plan = destruction_plan(clang_getCursorType(root), false);
    if (!plan)
        return reject(plan.error());
    if (plan->empty())
        return completed(std::move(value), locals, at);
    return run_destruction(*plan, 0, root, locals, at, [&](const Locals&) -> std::optional<Expr> {
        return completed(std::move(value), locals, at);
    });
}

// A normal return of `value`: the value is computed first, then every local
// still alive is destroyed, then the function returns (C++ [stmt.return],
// SPEC.md STMT-008).
std::optional<Expr> BodyLowering::returning(Expr value, const Locals& locals, CXCursor at) {
    Paused paused;
    observe(nullptr, locals, paused);
    if (!alive_destroyed(locals).has_value()) {
        return finish_return(std::move(value), locals, at);
    }
    if (value.type.kind == TypeKind::Void) {
        return leave_scopes(nullptr, locals, at, [&](const Locals& state) -> std::optional<Expr> {
            return finish_return(value, state, at);
        });
    }
    // Unsafe code of a destructor that runs now may write the returned object
    // where such code holds its address: C++ may make it in place of the local it
    // is returned from, and a call returned makes it ([class.copy.elision]).
    std::optional<std::string> written;
    if (runs_unsafe && value.type.kind == TypeKind::Value) {
        std::unordered_set<unsigned> held = locals.kept.declarations();
        held.insert(escaped.begin(), escaped.end());
        for (const Destruction& scheduled : destructions) {
            const auto step = std::ranges::find_if(
                scheduled.steps, [&](const DestructionStep& run) { return unsafe_effects->of(run.destructor); });
            if (!written.has_value() && step != scheduled.steps.end() &&
                live_entry(locals, scheduled.declaration).has_value() && unsafe_effects->returns_held(at, held)) {
                written = change_by(unsafe_effects->run_of(at, step->destructor), "the returned object");
            }
        }
    }
    const std::uint32_t version = next_version++;
    Expr read;
    read.type = value.type;
    read.location = value.location;
    read.node = PlaceRef{version, anonymous_place("return value")};
    std::optional<Expr> body = leave_scopes(nullptr, locals, at, [&](const Locals& state) -> std::optional<Expr> {
        if (!written.has_value()) {
            return finish_return(read, state, at);
        }
        return with_unknown(
            read.type, "return value", *written, at,
            [&](Expr left) { return finish_return(std::move(left), state, at); }, *written);
    });
    if (!body) {
        return std::nullopt;
    }
    return bind(version, anonymous_place("return value"), std::move(value), std::move(*body), at);
}

} // namespace cppl::clangbridge::detail

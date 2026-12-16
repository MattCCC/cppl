#include "access.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/location.hpp"
#include "lowering.hpp"
#include "places.hpp"
#include "refinements.hpp"
#include "sequences.hpp"
#include "signature.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

// References bound to storage a value selects: an element at a term, or what a
// pointer designates (SPEC.md 12.9, 12.10, STORAGE-005, VERIFIED-038). Such a
// reference names the storage its indices and its pointer selected where it was
// bound, whatever is written to them afterwards (C++ [dcl.ref]), so its indices
// are read once, there, and owe their bounds there. The capability of the
// pointer is owed by the binding and again by every access through the name.
namespace cppl::clangbridge::detail {

using bridge::take;

std::optional<Expr> BodyLowering::lower_selected_reference(CXCursor declaration, const std::string& name,
                                                           const BoundObject& bound, const Locals& locals,
                                                           const Branch& rest) {
    const std::optional<ResolvedAccess> selected = resolve_access(bound.named);
    if (!selected) {
        return reject("reference '" + name + "' names an object this implementation could not resolve");
    }
    Locals declaring = locals;
    if (!materialize_indices(bound.named, declaring)) {
        return std::nullopt;
    }
    std::vector<Expr> terms = index_terms(*selected, signature, declaring);
    for (const Expr& term : terms) {
        if (const auto* unstated = std::get_if<Unsupported>(&term.node)) {
            return reject("reference '" + name +
                          "' is bound at an index this implementation cannot state: " + unstated->reason);
        }
    }
    if (selected->dereferenced) {
        // Naming an object requires one, which either capability states.
        const std::optional<std::uint32_t> position = signature.position_of(selected->declaration);
        const bool constant = clang_isConstQualifiedType(
                                  clang_getPointeeType(clang_getCanonicalType(clang_getCursorType(declaration)))) != 0;
        const bool readable = position.has_value() && granted(*position, Capability::Kind::Readable);
        const bool writable = position.has_value() && granted(*position, Capability::Kind::Writable);
        const Capability::Kind held =
            readable || (constant && !writable) ? Capability::Kind::Readable : Capability::Kind::Writable;
        if (!reach_pointee(*selected, held, terms)) {
            return std::nullopt;
        }
    } else {
        for (std::size_t step = 0; step < selected->path.size(); ++step) {
            if (selected->path[step].kind == PlaceStep::Kind::Element &&
                selected->path[step].index >= selected->extents[step].value_or(0)) {
                return reject("reference '" + name + "' names an element of '" +
                              aggregates::spelled_access(selected->declaration, selected->path) +
                              "' outside its extent, which is undefined (SPEC.md DEFINEDBEHAVIOR-006)");
            }
        }
        const std::size_t before = declaring.size();
        if (!form_elements(bound.named, declaring, *selected)) {
            return std::nullopt;
        }
        for (std::size_t formed = before; formed < declaring.size(); ++formed) {
            formed_derefs.push_back(declaring[formed]);
        }
    }
    Local fixed{.declaration = declaration, .type = boolean_type(), .spelling = name};
    fixed.index_value = std::move(terms);
    fixed.fixes_indices = true;
    fixed.tracks_initialization = true;
    declaring.push_back(std::move(fixed));
    return rest(declaring);
}

// Forms the scalar place a reference is bound to, where a value selects it.
// One through which the body may write owes the capability a write does.
bool BodyLowering::form_referent(CXCursor named, bool constant, Locals& state) {
    const std::optional<ResolvedAccess> access = resolve_access(named);
    if (!access || selects_sequence_element(named) || (!access->dereferenced && access->symbolic_indices.empty())) {
        return true;
    }
    if (!materialize_indices(named, state)) {
        return false;
    }
    const std::size_t before = state.size();
    const std::optional<std::size_t> formed =
        access->dereferenced
            ? resolve_storage(named, state, constant ? Capability::Kind::Readable : Capability::Kind::Writable)
            : resolve_symbolic_element(state, *access);
    if (!formed) {
        return false;
    }
    for (std::size_t index = before; index < state.size(); ++index) {
        formed_derefs.push_back(state[index]);
    }
    return true;
}

// Why the storage `entry`, which a reference is bound to, may not be read
// through it: a pointer designates it under a capability to write alone.
std::optional<std::string> BodyLowering::unreadable_referent(const Local& entry) const {
    if (!entry.is_deref()) {
        return std::nullopt;
    }
    const std::optional<std::uint32_t> position = signature.position_of(entry.declaration);
    if (position.has_value() && granted(*position, Capability::Kind::Readable)) {
        return std::nullopt;
    }
    return capability_refusal(take(clang_getCursorSpelling(entry.declaration)), Capability::Kind::Readable);
}

// No reference to what a pointer designates outlives the pointer's capability.
void BodyLowering::revoke_references(Locals& state) const {
    for (Local& entry : state) {
        if (entry.revoked.has_value() || !entry.referent.has_value() || *entry.referent >= state.size() ||
            !state[*entry.referent].is_deref()) {
            continue;
        }
        const std::string pointer = take(clang_getCursorSpelling(state[*entry.referent].declaration));
        entry.revoked = "'" + entry.spelling + "' names what '" + pointer + "' designates, and " +
                        capability_refusal(pointer, Capability::Kind::Readable);
    }
}

} // namespace cppl::clangbridge::detail

#include "continuation.hpp"
#include "cppl/clang/ast.hpp"
#include "lowering.hpp"
#include "places.hpp"

#include <algorithm>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <optional>
#include <string>
#include <vector>

// `goto` in a verified body (C++ [stmt.goto], SPEC.md C.11, COVERAGE-040,
// EDGECASE-089). A `goto` continues at its label under the versions current
// where it stands, leaving every loop and switch between the two as a `break`
// does. Each path into a label is lowered on its own route from the label on,
// so a fact used after the label is one that holds on that path, and nothing
// is carried from the others: the join keeps only what every predecessor
// establishes.
//
// Only a label later in a statement list that encloses the `goto` is reached.
// A label before it closes a loop that states no invariant, and one inside
// another statement is a way into the middle of it; both are refused, and so
// is a jump past a declaration into its scope, where the local would stand
// unassigned without the statement that declares it having run.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::take;

std::optional<Expr> BodyLowering::lower_goto(CXCursor statement, const Continuation& next, const Locals& locals,
                                             unsigned depth) {
    const std::vector<CXCursor> parts = children_of(statement);
    if (parts.size() != 1 || clang_getCursorKind(parts.front()) != CXCursor_LabelRef) {
        return reject("the label of this 'goto' could not be resolved");
    }
    const CXCursor label = clang_getCursorReferenced(parts.front());
    if (clang_getCursorKind(label) != CXCursor_LabelStmt) {
        return reject("the label of this 'goto' could not be resolved");
    }
    const std::string name = take(clang_getCursorSpelling(label));

    const std::vector<const LoopFrame*> loops = frames;
    const std::vector<const SwitchFrame*> switches = switch_frames;
    const auto restored = [&](std::optional<Expr> lowered) {
        frames = loops;
        switch_frames = switches;
        return lowered;
    };
    const Continuation* level = &next;
    while (level != nullptr) {
        if (level->iteration != nullptr) {
            const LoopFrame& frame = *level->iteration;
            frames.resize(std::min(frames.size(), frame.frames_outside));
            leave_switches_inside(frame);
            level = frame.exit;
            continue;
        }
        if (level->left != nullptr) {
            switch_frames.resize(std::min(switch_frames.size(), level->left->switches_outside));
            level = level->left->exit;
            continue;
        }
        if (level->header != nullptr || level->dispatch != nullptr || level->branch != nullptr ||
            level->statements == nullptr) {
            return restored(reject("a 'goto' to '" + name +
                                   "' from a place whose following statements this implementation does not follow "
                                   "is not modeled"));
        }
        const std::vector<CXCursor>& list = *level->statements;
        // The label a `goto` names is found by where it stands: the cursor
        // libclang resolves it to need not be the one its list holds.
        const auto at = std::ranges::find_if(list, [&](CXCursor written) {
            return clang_getCursorKind(written) == CXCursor_LabelStmt &&
                   clang_equalLocations(clang_getCursorLocation(written), clang_getCursorLocation(label)) != 0;
        });
        if (at == list.end()) {
            level = level->outer;
            continue;
        }
        const auto position = static_cast<std::size_t>(at - list.begin());
        if (position < level->index) {
            return restored(reject("a 'goto' to '" + name +
                                   "', a label before it, forms a loop that states no invariant, which is not "
                                   "modeled; write the loop as a 'while' or 'for' with its invariant"));
        }
        for (std::size_t skipped = level->index; skipped < position; ++skipped) {
            if (clang_getCursorKind(list[skipped]) == CXCursor_DeclStmt) {
                return restored(
                    reject("a 'goto' to '" + name + "' that jumps past a declaration into its scope is not modeled"));
            }
        }
        Continuation target{level->outer, level->statements, position};
        target.labels = level->labels;
        // Each block the jump leaves ends the lifetime of the locals it
        // declares, and the destructor of each that has one runs first
        // (C++ [stmt.jump], SPEC.md CLASS-005).
        return restored(leave_scopes(&target, locals, statement,
                                     [&](const Locals& state) { return lower_statements(target, state, depth + 1); }));
    }
    return restored(reject("a 'goto' to '" + name +
                           "', a label inside another statement rather than in a statement list enclosing the "
                           "'goto', is not modeled"));
}

} // namespace cppl::clangbridge::detail

#include "cppl/clang/resource_program.hpp"
#include "cppl/clang/runtime_domain.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/source/location.hpp"
#include "places.hpp"
#include "resource_lowering.hpp"

#include <algorithm>
#include <clang-c/CXFile.h>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

// Loops of the resource program (SPEC.md MEM-050, MEM-060, MEM-061).
//
// A loop's head is a node of the program like any other: the certificate
// states one input state for it, the loop resource invariant, which its entry
// edge and every back edge must reach and from which the body is proven. The
// lowering plans that state from the loop's entry. What it emits in the body
// depends on what it follows there, so the end of an iteration must reach the
// head in its terms too; only resources an iteration gave up are left to the
// checker, which refuses the back edge that arrives without them. Whether a
// loop ends is not the calculus's to say: a compile covers a function whose
// program has a cycle only where the ordinary verification proved that each
// loop statement of the definition ends.
namespace cppl::clangbridge::detail {

namespace {

constexpr std::string_view kLoops = "MEM-060";
constexpr unsigned kMaxLoopDepth = 128;

// Whether `location` is where its text is written, not inside a macro's
// expansion, where one position may stand for several statements.
bool written_here(CXSourceLocation location) {
    CXFile expanded_in = nullptr;
    CXFile spelled_in = nullptr;
    unsigned expanded = 0;
    unsigned spelled = 0;
    clang_getExpansionLocation(location, &expanded_in, nullptr, nullptr, &expanded);
    clang_getSpellingLocation(location, &spelled_in, nullptr, nullptr, &spelled);
    return expanded_in != nullptr && spelled_in != nullptr && clang_File_isEqual(expanded_in, spelled_in) != 0 &&
           expanded == spelled;
}

// Every `while`, `do` and `for` statement within `cursor`, outermost first.
bool loop_statements(CXCursor cursor, std::vector<CXCursor>& found, unsigned depth) {
    if (depth > kMaxLoopDepth) {
        return false;
    }
    for (const CXCursor child : bridge::children_of(cursor)) {
        const CXCursorKind kind = clang_getCursorKind(child);
        if (kind == CXCursor_WhileStmt || kind == CXCursor_DoStmt || kind == CXCursor_ForStmt ||
            kind == CXCursor_CXXForRangeStmt) {
            found.push_back(child);
        }
        if (!loop_statements(child, found, depth + 1)) {
            return false;
        }
    }
    return true;
}

} // namespace

// The end of an iteration, or a `continue`, in `arriving`, returning to a
// loop's head lowered in `head`. The objects no scope ends that the iteration
// still holds are the head's, in the head's order, and alike; those it deleted
// are missing, and the checker refuses the back edge that arrives without
// them (MEM-018). Everything else agrees as where routes meet (MEM-050).
ResourceLowering::Done ResourceLowering::reach_head(const PathState& arriving, const PathState& head,
                                                    CXCursor at) const {
    std::size_t next = 0;
    for (const Live& object : arriving.unscoped) {
        const auto same = [&](const Live& held) {
            return held.object.region == object.object.region && held.storage == object.storage &&
                   held.guard == object.guard && held.begins == object.begins;
        };
        const auto found =
            std::find_if(head.unscoped.begin() + static_cast<std::ptrdiff_t>(next), head.unscoped.end(), same);
        if (found == head.unscoped.end()) {
            return std::unexpected(resource_refusal(at, std::string(kLoops),
                                                    "an object 'new' made that exists where an iteration of this "
                                                    "loop ends is not one its head holds alike, which the resource "
                                                    "program does not model"));
        }
        next = static_cast<std::size_t>(found - head.unscoped.begin()) + 1;
    }
    PathState matched = arriving;
    matched.unscoped = head.unscoped;
    return agree(matched, head, at);
}

// A loop is lowered with its head rejoined: every live object's contents at a
// version of the head (MEM-050). Where no iteration returns to the head, the
// loop's entry is the head's only predecessor, and the certificate carries the
// entry's state there unchanged, so the loop is lowered again from its entry
// with no rejoin, as the straight code it then is. The second lowering is the
// program; the checker decides it like any other.
ResourceLowering::Done ResourceLowering::lower_loop(CXCursor statement, unsigned depth,
                                                    Done (ResourceLowering::*form)(CXCursor, unsigned)) {
    ResourceLowering entry = *this;
    heads_.push_back(Head{});
    heads_.back().statement = statement;
    Done lowered = (this->*form)(statement, depth);
    const Head head = heads_.back();
    heads_.pop_back();
    if (!lowered || !head.node.has_value()) {
        return lowered;
    }
    const std::uint32_t node = *head.node;
    for (std::size_t from = node; from < program_.nodes.size(); ++from) {
        if (std::ranges::any_of(program_.nodes[from].edges,
                                [&](const resource::Edge& edge) { return edge.target == node; })) {
            return lowered;
        }
    }
    *this = std::move(entry);
    heads_.push_back(Head{true, std::nullopt});
    lowered = (this->*form)(statement, depth);
    heads_.pop_back();
    return lowered;
}

// The head of the loop being lowered: the next node emitted, rejoined unless
// the loop is lowered as one no iteration returns to.
void ResourceLowering::rejoin_head() {
    if (heads_.empty()) {
        rejoin_versions();
        return;
    }
    if (!heads_.back().straight) {
        // The head's versions of scalars are named, and the entry assigns
        // them (MEM-061, MEM-062).
        const PathState entry = state_;
        rejoin_versions();
        name_head(entry, heads_.back().statement);
        advance_head(entry); // MEM-061
    }
    heads_.back().node = static_cast<std::uint32_t>(program_.nodes.size());
}

std::optional<std::uint32_t> resource_iteration(const resource::Function& program) {
    const std::size_t count = program.nodes.size();
    // 0: not reached; 1: on the current path from a start; 2: done.
    std::vector<std::uint8_t> mark(count, 0);
    std::vector<std::pair<std::uint32_t, std::size_t>> path;
    for (std::uint32_t start = 0; start < count; ++start) {
        if (mark[start] != 0) {
            continue;
        }
        mark[start] = 1;
        path.emplace_back(start, 0);
        while (!path.empty()) {
            auto& [node, edge] = path.back();
            const auto& edges = program.nodes[node].edges;
            if (edge == edges.size()) {
                mark[node] = 2;
                path.pop_back();
                continue;
            }
            const std::uint32_t target = edges[edge++].target;
            if (target >= count || mark[target] == 2) {
                continue;
            }
            if (mark[target] == 1) {
                return target;
            }
            mark[target] = 1;
            path.emplace_back(target, 0);
        }
    }
    return std::nullopt;
}

std::expected<void, ResourceRefusal> resource_progress(const ResourceProgram& lowered, CXCursor definition,
                                                       const TerminationEvidence* evidence) {
    const std::optional<std::uint32_t> head = resource_iteration(lowered.program);
    if (!head.has_value()) {
        return {};
    }
    const source::SourceLocation where =
        *head < lowered.locations.size() ? lowered.locations[*head] : source::SourceLocation{};
    const auto refuse = [&where](const std::string& because) -> std::expected<void, ResourceRefusal> {
        return std::unexpected(ResourceRefusal{
            std::string(kLoops),
            "a loop may begin another iteration at " + source::describe(where) +
                ", and C++ leaves undefined an execution in which such a loop never ends ([intro.progress]), while " +
                because + " (SPEC.md " + std::string(kLoops) + ")",
            where});
    };
    if (evidence == nullptr) {
        return refuse(
            "no verification in this compilation of a definition with its identity proves that its loops end");
    }
    if (!evidence->refusal.empty()) {
        return refuse("its verification does not prove that its loops end: " + evidence->refusal);
    }
    if (!(evidence->definition == bridge::presumed_location(clang_getCursorLocation(definition)))) {
        return refuse("the verified definition with its identity, at " + source::describe(evidence->definition) +
                      ", is not this runtime definition");
    }
    // Every loop statement of the definition, not only those the cycle runs
    // through: each must be one whose termination was proven.
    std::vector<CXCursor> statements;
    if (!loop_statements(definition, statements, 0)) {
        return refuse("its loop statements are nested too deeply to be told apart");
    }
    if (statements.empty()) {
        return refuse("no loop statement of its definition accounts for the iteration");
    }
    std::vector<source::SourceLocation> seen;
    for (const CXCursor statement : statements) {
        const CXSourceLocation at = clang_getCursorLocation(statement);
        const source::SourceLocation loop = bridge::presumed_location(at);
        if (!written_here(at)) {
            return refuse("the loop at " + source::describe(loop) +
                          " is written in a macro's expansion, where its position names no one statement");
        }
        if (std::ranges::find(seen, loop) != seen.end()) {
            return refuse("two loop statements of its definition stand at " + source::describe(loop) +
                          ", so its verification's proof is not tied to one of them");
        }
        seen.push_back(loop);
        if (std::ranges::find(evidence->loops, loop) == evidence->loops.end()) {
            return refuse("its verification does not prove that the loop at " + source::describe(loop) +
                          " ends: it states no measure ('decreases') whose descent the kernel proved");
        }
    }
    return {};
}

} // namespace cppl::clangbridge::detail

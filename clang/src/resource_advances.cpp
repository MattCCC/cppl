#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"
#include "places.hpp"
#include "resource_lowering.hpp"
#include "statements.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <limits>
#include <optional>
#include <utility>
#include <variant>
#include <vector>

// Arrays a loop initializes as its counter advances (SPEC.md MEM-057,
// MEM-061). The lowering plans a loop's head from its entry, and an array's
// elements there as one run (MEM-057), unless the loop is a counted fill: its
// condition `i < E`, `i` a scalar whose head version is named, entering with a
// literal `S`, and `E` a literal no greater than the array's extent `N`. Then
// the head holds the elements below `S` as on entry, `[S, i)` initialized and
// `[i, N)` indeterminate, `i` the term of `@Z` of the head's variable, and the
// certificate's checker owes and proves every bound each step moves: the entry
// brings `[S, S)` initialized, an empty range (MEM-018); a write of `a[i]`
// cuts element `i` from the rest, which the write initializes; each back edge
// joins it to `[S, i)`, the counter one more; the exit by the condition holds
// `[S, E)` initialized, `i` being `E` there.
//
// The path state holds such an array as the head's rejoin left it, so every
// rule of the lowering sees what it sees without this, and each node's plan
// gets the shape the run's version stands for. Whatever else meets the array
// fails the advance, and the function is lowered again with it rejoined
// (`lower_advancing`): a shape this does not model keeps its lowering.
namespace cppl::clangbridge::detail {

namespace {

constexpr std::size_t kMaxRelowerings = 16;
constexpr unsigned kMaxDepth = 256;

// `expression` without parentheses and the implicit conversions libclang
// shows as unexposed expressions of one operand.
CXCursor bare(CXCursor expression) {
    for (unsigned depth = 0; depth < kMaxDepth; ++depth) {
        const CXCursorKind kind = clang_getCursorKind(expression);
        if (kind != CXCursor_ParenExpr && kind != CXCursor_UnexposedExpr) {
            return expression;
        }
        const std::vector<CXCursor> operands = bridge::children_of(expression);
        if (operands.size() != 1) {
            return expression;
        }
        expression = operands.front();
    }
    return expression;
}

// The variable `expression` names, through parentheses and conversions.
std::optional<CXCursor> named_variable(CXCursor expression) {
    const CXCursor named = bare(expression);
    if (clang_getCursorKind(named) != CXCursor_DeclRefExpr) {
        return std::nullopt;
    }
    const CXCursor referenced = clang_getCursorReferenced(named);
    if (clang_getCursorKind(referenced) != CXCursor_VarDecl) {
        return std::nullopt;
    }
    return referenced;
}

// The condition of a `for` or a `while` loop, where it is an expression.
std::optional<CXCursor> loop_condition(CXCursor loop) {
    if (clang_getCursorKind(loop) == CXCursor_WhileStmt) {
        const std::vector<CXCursor> parts = bridge::children_of(loop);
        if (parts.size() == 2 && clang_isExpression(clang_getCursorKind(parts[0])) != 0) {
            return parts[0];
        }
        return std::nullopt;
    }
    if (clang_getCursorKind(loop) == CXCursor_ForStmt) {
        const std::optional<ForParts> parts = for_parts(loop);
        if (parts.has_value() && !parts->variable.has_value()) {
            return parts->condition;
        }
    }
    return std::nullopt;
}

// The counter `i` and the bound `E` of a condition `i < E`, `E` an integer
// literal.
struct Counted {
    CXCursor counter;
    std::uint32_t bound = 0;
};

std::optional<Counted> counted(CXCursor condition) {
    const CXCursor compared = bare(condition);
    if (clang_getCursorKind(compared) != CXCursor_BinaryOperator ||
        clang_getCursorBinaryOperatorKind(compared) != CXBinaryOperator_LT) {
        return std::nullopt;
    }
    const std::vector<CXCursor> operands = bridge::children_of(compared);
    if (operands.size() != 2 || clang_getCursorKind(bare(operands[1])) != CXCursor_IntegerLiteral) {
        return std::nullopt;
    }
    const std::optional<CXCursor> counter = named_variable(operands[0]);
    if (!counter.has_value()) {
        return std::nullopt;
    }
    CXEvalResult evaluated = clang_Cursor_Evaluate(bare(operands[1]));
    if (evaluated == nullptr) {
        return std::nullopt;
    }
    std::optional<std::uint32_t> bound;
    if (clang_EvalResult_getKind(evaluated) == CXEval_Int && clang_EvalResult_isUnsignedInt(evaluated) != 0) {
        const unsigned long long value = clang_EvalResult_getAsUnsigned(evaluated);
        if (value <= std::numeric_limits<std::uint32_t>::max()) {
            bound = static_cast<std::uint32_t>(value);
        }
    } else if (clang_EvalResult_getKind(evaluated) == CXEval_Int) {
        const long long value = clang_EvalResult_getAsLongLong(evaluated);
        if (value >= 0 && value <= std::numeric_limits<std::uint32_t>::max()) {
            bound = static_cast<std::uint32_t>(value);
        }
    }
    clang_EvalResult_dispose(evaluated);
    if (!bound.has_value()) {
        return std::nullopt;
    }
    return Counted{*counter, *bound};
}

// Whether `statement` subscripts the array `array` by `counter` anywhere.
bool subscripts(CXCursor statement, CXCursor array, CXCursor counter, unsigned depth) {
    if (depth > kMaxDepth) {
        return false;
    }
    if (clang_getCursorKind(statement) == CXCursor_ArraySubscriptExpr) {
        const std::vector<CXCursor> operands = bridge::children_of(statement);
        if (operands.size() == 2) {
            const auto first = named_variable(operands[0]);
            const auto second = named_variable(operands[1]);
            const auto is = [](const std::optional<CXCursor>& named, CXCursor declaration) {
                return named.has_value() && clang_equalCursors(*named, declaration) != 0;
            };
            if ((is(first, array) && is(second, counter)) || (is(first, counter) && is(second, array))) {
                return true;
            }
        }
    }
    return std::ranges::any_of(bridge::children_of(statement),
                               [&](CXCursor child) { return subscripts(child, array, counter, depth + 1); });
}

bool is_one(const kernel::Term& term) {
    if (const auto* literal = std::get_if<kernel::Literal>(&term.node)) {
        return literal->value == 1;
    }
    const auto* converted = std::get_if<kernel::Prim>(&term.node);
    return converted != nullptr && converted->op == kernel::PrimOp::Convert && converted->arguments.size() == 1 &&
           is_one(converted->arguments.front());
}

kernel::Term variable_term(resource::LogicalVar variable) {
    return kernel::Term::variable(kernel::VarIndex{variable.value});
}

// The head's bound: the term of `@Z` of the counter's head variable, spelled
// as the lowering spells an index (MEM-057).
template <typename Advance> kernel::Term counter_bound(const Advance& advance) {
    return kernel::Term::primitive(kernel::PrimOp::Convert, kernel::kMathInteger, {variable_term(advance.variable)});
}

LiveRun symbolic(std::uint32_t lo, std::uint32_t hi, resource::ObjectState state, resource::Version version,
                 std::optional<kernel::Term> from, std::optional<kernel::Term> to) {
    return LiveRun{lo, hi, state, version, std::move(from), std::move(to)};
}

// The plan of the array with element `i` and the rest from `at` on, `written`
// where element `i` is initialized at that version.
template <typename Advance>
std::vector<LiveRun> shape(const Advance& advance, const kernel::Term& at, std::optional<resource::Version> written) {
    using resource::ObjectState;
    std::vector<LiveRun> runs;
    if (advance.prefix.has_value()) {
        runs.push_back(*advance.prefix);
    }
    const std::uint32_t start = advance.start;
    runs.push_back(symbolic(start, start, ObjectState::Initialized, advance.initialized, std::nullopt, at));
    if (written.has_value()) {
        const kernel::Term next = resource::plus(at, resource::integer(1));
        runs.push_back(symbolic(start, start, ObjectState::Initialized, *written, at, next));
        runs.push_back(symbolic(start, advance.leaves, ObjectState::Indeterminate, advance.rest, next, std::nullopt));
    } else {
        runs.push_back(symbolic(start, advance.leaves, ObjectState::Indeterminate, advance.rest, at, std::nullopt));
    }
    return runs;
}

// The plan where the write of element `i`, at offset `at`, is made: the
// element cut from the rest.
template <typename Advance> std::vector<LiveRun> writing_shape(const Advance& advance, const kernel::Term& at) {
    std::vector<LiveRun> runs = shape(advance, at, std::nullopt);
    LiveRun rest = runs.back();
    runs.back().to = resource::plus(at, resource::integer(1));
    rest.from = runs.back().to;
    runs.push_back(std::move(rest));
    return runs;
}

// The array where the loop's condition is false: `[S, E)` initialized.
template <typename Advance> std::vector<LiveRun> exit_shape(const Advance& advance) {
    using resource::ObjectState;
    std::vector<LiveRun> runs;
    if (advance.prefix.has_value()) {
        runs.push_back(*advance.prefix);
    }
    const std::uint32_t bound = advance.bound.value_or(advance.start);
    if (advance.start < bound) {
        runs.push_back(LiveRun{advance.start, bound, ObjectState::Initialized, advance.initialized});
    }
    if (bound < advance.leaves) {
        runs.push_back(LiveRun{bound, advance.leaves, ObjectState::Indeterminate, advance.rest});
    }
    return runs;
}

} // namespace

void ResourceLowering::record_value(resource::Version version, const kernel::Term& value) {
    values_.emplace_back(version, value);
}

void ResourceLowering::fail_advance(Advance& advance) {
    advance.active = false;
    if (!advance.failed) {
        advance.failed = true;
        failed_.emplace_back(advance.loop, advance.array);
    }
}

// At a loop's head rejoined from `entry`: each array the loop fills by its
// counter is planned advancing (MEM-061).
void ResourceLowering::advance_head(const PathState& entry) {
    if (!advancing_ || heads_.empty()) {
        return;
    }
    const CXCursor loop = heads_.back().statement;
    const std::optional<CXCursor> condition = loop_condition(loop);
    const std::optional<Counted> shape = condition.has_value() ? counted(*condition) : std::nullopt;
    if (!shape.has_value()) {
        return;
    }
    std::optional<std::size_t> counter;
    for (std::size_t index = 0; index < state_.live.size() && index < entry.live.size(); ++index) {
        if (state_.live[index].naming == Naming::Object &&
            clang_equalCursors(state_.live[index].declaration, shape->counter) != 0) {
            counter = index;
        }
    }
    if (!counter.has_value() || !names_scalar(state_.live[*counter])) {
        return;
    }
    const resource::Version head = state_.live[*counter].object.version;
    const auto join = std::ranges::find_if(joined_, [&](const Joined& joined) { return joined.version == head; });
    const resource::Version entering = entry.live[*counter].object.version;
    const auto value = std::ranges::find_if(
        values_, [&](const std::pair<resource::Version, kernel::Term>& known) { return known.first == entering; });
    const auto* literal = value == values_.end() ? nullptr : std::get_if<kernel::Literal>(&value->second.node);
    if (join == joined_.end() || literal == nullptr || literal->value < 0 ||
        literal->value > kernel::Wide{shape->bound}) {
        return;
    }
    const auto start = static_cast<std::uint32_t>(literal->value);
    for (std::size_t index = 0; index < state_.live.size() && index < entry.live.size(); ++index) {
        const Live& array = state_.live[index];
        const LiveObject& before = entry.live[index].object;
        const bool excluded = std::ranges::any_of(unadvanced_, [&](const std::pair<CXCursor, CXCursor>& pair) {
            return clang_equalCursors(pair.first, loop) != 0 && clang_equalCursors(pair.second, array.declaration) != 0;
        });
        if (array.naming != Naming::Object || array.object.runs.size() != 1 || array.layout.has_value() ||
            array.storage != resource::StorageKind::Automatic || before.state == resource::ObjectState::Initialized ||
            shape->bound > array.object.leaves || excluded || !subscripts(loop, array.declaration, shape->counter, 0)) {
            continue;
        }
        if (!join->variable.has_value()) {
            join->variable = fresh_logical(join->type);
        }
        Advance advance;
        advance.loop = loop;
        advance.array = array.declaration;
        advance.region = array.object.region;
        advance.leaves = array.object.leaves;
        advance.counter = state_.live[*counter].object.pointer;
        advance.head = head;
        advance.variable = *join->variable;
        advance.start = start;
        advance.bound = shape->bound;
        advance.head_node = static_cast<std::uint32_t>(program_.nodes.size());
        if (start > 0) {
            resource::ObjectState least = resource::ObjectState::Initialized;
            for (const LiveRun& run : before.runs) {
                if (run.lo < start) {
                    least = std::min(least, run.state);
                }
            }
            advance.prefix = LiveRun{0, start, least, fresh_version()};
        }
        advance.initialized = fresh_version();
        advance.rest = fresh_version();
        advance.entered = array.object.runs.front().version;
        advances_.push_back(std::move(advance));
        advanced_ = true;
    }
}

// Each node's plan holds an advancing array in the shape the version of the
// path state's run stands for; any other run fails the advance (MEM-061).
void ResourceLowering::plan_advancing(std::vector<LiveObject>& live) {
    for (Advance& advance : advances_) {
        if (!advance.active) {
            continue;
        }
        const auto emitted = static_cast<std::uint32_t>(program_.nodes.size() - 1);
        if (!advance.branch.has_value() && emitted >= advance.head_node &&
            std::holds_alternative<resource::Branch>(program_.nodes.back().operation)) {
            advance.branch = emitted;
        }
        const auto found =
            std::ranges::find_if(live, [&](const LiveObject& object) { return object.region == advance.region; });
        if (found == live.end() || found->runs.size() != 1 || found->runs.front().lo != 0 ||
            found->runs.front().hi != advance.leaves) {
            fail_advance(advance);
            continue;
        }
        const resource::Version version = found->runs.front().version;
        const kernel::Term bound = counter_bound(advance);
        if (advance.writing.has_value()) {
            found->runs = writing_shape(advance, *advance.writing);
            advance.writing.reset();
        } else if (version == advance.entered) {
            found->runs = shape(advance, bound, std::nullopt);
        } else if (std::ranges::find(advance.written, version) != advance.written.end()) {
            found->runs = shape(advance, bound, version);
        } else {
            fail_advance(advance);
        }
    }
}

namespace {

// The read of the counter at its head version whose result `term`, the
// spelling of an index, converts.
template <typename Advance>
bool reads_counter(const resource::Function& program, const Advance& advance, const kernel::Term& term) {
    const auto* converted = std::get_if<kernel::Prim>(&term.node);
    if (converted == nullptr || converted->op != kernel::PrimOp::Convert ||
        !(converted->type == kernel::kMathInteger) || converted->arguments.size() != 1) {
        return false;
    }
    const auto* read = std::get_if<kernel::Var>(&converted->arguments.front().node);
    if (read == nullptr) {
        return false;
    }
    for (std::size_t node = program.nodes.size(); node-- > 0;) {
        const auto* reading = std::get_if<resource::Read>(&program.nodes[node].operation);
        if (reading != nullptr && reading->target.value == read->index.value) {
            return reading->pointer == advance.counter && reading->version == advance.head;
        }
    }
    return false;
}

} // namespace

// A write of `a[i]`, `i` read at its head version: element `i` initialized.
std::optional<ResourceLowering::Done> ResourceLowering::advancing_write(const Place& place, CXCursor at) {
    if (place.object == nullptr || place.member || !place.element.has_value()) {
        return std::nullopt;
    }
    LiveObject& object = place.object->object;
    const auto advance = std::ranges::find_if(
        advances_, [&](const Advance& each) { return each.active && each.region == object.region; });
    if (advance == advances_.end() || object.runs.size() != 1) {
        return std::nullopt;
    }
    const resource::Version holding = object.runs.front().version;
    const bool before = holding == advance->entered;
    if ((!before && std::ranges::find(advance->written, holding) == advance->written.end()) ||
        !reads_counter(program_, *advance, *place.element)) {
        return std::nullopt;
    }
    if (before) {
        advance->writing = *place.element;
    }
    const resource::Version written = fresh_version();
    emit(resource::Write{place.pointer, 1, written}, at);
    advance->writing.reset();
    advance->written.push_back(written);
    object.runs.front().version = written;
    object.version = written;
    return Done{};
}

// Whether `place` is element `i` of an advancing array once written: a read
// of it goes through that element's run.
bool ResourceLowering::advancing_element(const Place& place) const {
    if (place.object == nullptr || place.member || !place.element.has_value()) {
        return false;
    }
    const LiveObject& object = place.object->object;
    const auto advance = std::ranges::find_if(
        advances_, [&](const Advance& each) { return each.active && each.region == object.region; });
    return advance != advances_.end() && object.runs.size() == 1 &&
           std::ranges::find(advance->written, object.runs.front().version) != advance->written.end() &&
           reads_counter(program_, *advance, *place.element);
}

// The runs of an advancing array joined into one: the advance fails.
void ResourceLowering::collapse_advance(const LiveObject& object) {
    for (Advance& advance : advances_) {
        if (advance.active && advance.region == object.region) {
            fail_advance(advance);
        }
    }
}

// Where routes meet: at the loop's exit, the route its condition's false
// edge leaves by holds `[S, E)` initialized, and the advance ends there.
std::vector<LiveObject> ResourceLowering::advancing_arrivals(std::size_t index, const std::vector<Route>& routes,
                                                             std::vector<LiveObject> arrivals) {
    const resource::RegionVar region = state_.live[index].object.region;
    const auto advance =
        std::ranges::find_if(advances_, [&](const Advance& each) { return each.active && each.region == region; });
    if (advance == advances_.end() || heads_.empty() || !advance->branch.has_value() ||
        clang_equalCursors(advance->loop, heads_.back().statement) == 0) {
        return arrivals;
    }
    bool exit = false;
    for (std::size_t route = 0; route < routes.size() && route < arrivals.size(); ++route) {
        const auto& ends = routes[route].ends;
        if (!ends.empty() && std::ranges::all_of(ends, [&](const OpenEnd& end) {
                return end.node == *advance->branch && end.kind == resource::EdgeKind::False;
            })) {
            arrivals[route].runs = exit_shape(*advance);
            exit = true;
        }
    }
    if (exit) {
        advance->active = false;
    }
    return arrivals;
}

// After routes met within the body: where each route wrote element `i`, the
// join version is a written one too.
void ResourceLowering::advance_joined(std::size_t index, const std::vector<LiveObject>& arrivals) {
    const LiveObject& joined = state_.live[index].object;
    for (Advance& advance : advances_) {
        if (!advance.active || advance.region != joined.region || joined.runs.size() != 1) {
            continue;
        }
        const resource::Version version = joined.runs.front().version;
        const bool written = std::ranges::all_of(arrivals, [&](const LiveObject& arriving) {
            return arriving.runs.size() == 1 &&
                   std::ranges::find(advance.written, arriving.runs.front().version) != advance.written.end();
        });
        if (written && std::ranges::find(advance.written, version) == advance.written.end()) {
            advance.written.push_back(version);
        }
    }
}

// An iteration's end, in `arriving`, returning to the head: element `i`
// written and the counter one more than at the head, or the advance fails.
void ResourceLowering::advance_back_edge(const PathState& arriving, const std::vector<OpenEnd>& ends) {
    if (ends.empty() || heads_.empty()) {
        return;
    }
    for (Advance& advance : advances_) {
        if (!advance.active || clang_equalCursors(advance.loop, heads_.back().statement) == 0) {
            continue;
        }
        const auto array = std::ranges::find_if(arriving.live, [&](const Live& live) {
            return live.naming == Naming::Object && live.object.region == advance.region;
        });
        const auto counter = std::ranges::find_if(arriving.live, [&](const Live& live) {
            return live.naming == Naming::Object && live.object.pointer == advance.counter;
        });
        bool brought = array != arriving.live.end() && counter != arriving.live.end() &&
                       array->object.runs.size() == 1 &&
                       std::ranges::find(advance.written, array->object.runs.front().version) != advance.written.end();
        if (brought) {
            const resource::Version version = counter->object.version;
            const auto value =
                std::ranges::find_if(values_, [&](const std::pair<resource::Version, kernel::Term>& known) {
                    return known.first == version;
                });
            const auto* added = value == values_.end() ? nullptr : std::get_if<kernel::Prim>(&value->second.node);
            brought = added != nullptr && added->op == kernel::PrimOp::AddWrap && added->arguments.size() == 2 &&
                      is_one(added->arguments[1]) &&
                      reads_counter(program_, advance,
                                    kernel::Term::primitive(kernel::PrimOp::Convert, kernel::kMathInteger,
                                                            {added->arguments[0]}));
        }
        if (!brought) {
            fail_advance(advance);
        }
    }
}

// Once the body is lowered: an advance whose counter's head version is named
// by no variable states nothing the checker could prove, and fails.
void ResourceLowering::settle_advances(const std::vector<resource::LogicalVar>& unnamed) {
    for (Advance& advance : advances_) {
        if (std::ranges::find(unnamed, advance.variable) != unnamed.end()) {
            fail_advance(advance);
        }
    }
}

// The function lowered with every advance that held, the arrays whose
// advances failed rejoined at those heads; with none where a lowering that
// advanced was refused. None where this is that lowering.
std::optional<std::expected<ResourceProgram, ResourceRefusal>> ResourceLowering::lower_advancing(CXCursor definition) {
    if (relowering_) {
        return std::nullopt;
    }
    // The lowering that stands also gives this one what it learned of the
    // constructor or destructor it lowered: a probe's outcome is read from it
    // (MEM-067).
    const auto stands = [&](ResourceLowering& lowering, std::expected<ResourceProgram, ResourceRefusal> lowered) {
        special_ = std::move(lowering.special_);
        return lowered;
    };
    std::vector<std::pair<CXCursor, CXCursor>> excluded;
    for (std::size_t attempt = 0; attempt < kMaxRelowerings; ++attempt) {
        ResourceLowering trial = *this;
        trial.relowering_ = true;
        trial.unadvanced_ = excluded;
        auto lowered = trial.lower(definition);
        if (!trial.advanced_ || (lowered && trial.failed_.empty())) {
            return stands(trial, std::move(lowered));
        }
        if (!lowered) {
            break;
        }
        bool more = false;
        for (const auto& pair : trial.failed_) {
            const bool known = std::ranges::any_of(excluded, [&](const std::pair<CXCursor, CXCursor>& each) {
                return clang_equalCursors(each.first, pair.first) != 0 &&
                       clang_equalCursors(each.second, pair.second) != 0;
            });
            if (!known) {
                excluded.push_back(pair);
                more = true;
            }
        }
        if (!more) {
            break;
        }
    }
    ResourceLowering plain = *this;
    plain.relowering_ = true;
    plain.advancing_ = false;
    auto lowered = plain.lower(definition);
    return stands(plain, std::move(lowered));
}

} // namespace cppl::clangbridge::detail

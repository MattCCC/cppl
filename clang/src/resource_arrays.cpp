#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"
#include "places.hpp"
#include "resource_lowering.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

// Local arrays of scalars, subscripts, array-to-pointer conversion and pointer
// arithmetic (SPEC.md 32.10, MEM-057).
//
// An array is one region whose leaves are its elements. Subscripts and pointer
// arithmetic are `Offset`s by an index that is a term of the mathematical
// integers, followed by the read or write of one leaf; every bound is the
// checker's to owe and the evidence's to meet. The lowering follows the
// elements as runs of leaves, each one chunk with one state and one version,
// so that the producer can split and join chunks where the program reads and
// writes them; that plan is no evidence, and the checker decides every access.
namespace cppl::clangbridge::detail {

using bridge::children_of;

namespace {

constexpr std::string_view kCorrespondence = "MEM-047";
constexpr std::string_view kArrays = "MEM-057";

// Larger extents are refused rather than followed.
constexpr long long kMaxExtent = 1LL << 20;

std::vector<CXCursor> operands_of(CXCursor expression) {
    std::vector<CXCursor> found;
    for (const CXCursor child : children_of(expression)) {
        if (clang_isExpression(clang_getCursorKind(child)) != 0) {
            found.push_back(child);
        }
    }
    return found;
}

CXCursor without_parentheses(CXCursor expression) {
    CXCursor inner = expression;
    while (clang_getCursorKind(inner) == CXCursor_ParenExpr && operands_of(inner).size() == 1) {
        inner = operands_of(inner).front();
    }
    return inner;
}

bool is_array(CXType type) {
    const CXTypeKind kind = clang_getCanonicalType(type).kind;
    return kind == CXType_ConstantArray || kind == CXType_IncompleteArray || kind == CXType_VariableArray ||
           kind == CXType_DependentSizedArray;
}

bool is_pointer(CXCursor expression) {
    return clang_getCanonicalType(clang_getCursorType(expression)).kind == CXType_Pointer;
}

// Whether `expression`, without parentheses and the implicit operations
// around it, converts an array to a pointer.
bool decays_array(CXCursor expression) {
    std::optional<CXCursor> inner = bridge::implicit_operand(without_parentheses(expression));
    for (unsigned depth = 0; depth < 8 && inner.has_value(); ++depth) {
        const CXCursor converted = without_parentheses(*inner);
        if (is_array(clang_getCursorType(converted))) {
            return true;
        }
        inner = bridge::implicit_operand(converted);
    }
    return false;
}

// An index's value as a term of `@Z`: a literal folded, and otherwise the
// conversion of the value Clang's conversions of it give (C++ [expr.add]).
kernel::Term mathematical(const ResourceLowering::Value& index) {
    if (const auto* literal = std::get_if<kernel::Literal>(&index.term.node)) {
        return resource::integer(literal->value);
    }
    if (const auto* converted = std::get_if<kernel::Prim>(&index.term.node);
        converted != nullptr && converted->op == kernel::PrimOp::Convert && converted->arguments.size() == 1) {
        if (const auto* literal = std::get_if<kernel::Literal>(&converted->arguments.front().node)) {
            return resource::integer(kernel::wrap_into(converted->type, literal->value));
        }
    }
    return kernel::Term::primitive(kernel::PrimOp::Convert, kernel::kMathInteger, {index.term});
}

// The element a pointer designates, with the first one spelled as none, so
// that two spellings of one element compare equal where routes meet.
std::optional<kernel::Term> element_spelling(kernel::Term element) {
    if (const auto value = resource::integer_value(element); value && *value == 0) {
        return std::nullopt;
    }
    return element;
}

// The least state of an array's runs, and its first run's version, which
// stand for the whole object where the lowering asks of it as of a scalar.
void summarize(LiveObject& object) {
    object.state = resource::ObjectState::Initialized;
    for (const LiveRun& run : object.runs) {
        object.state = std::min(object.state, run.state);
    }
    object.version = object.runs.front().version;
}

// The position of the run holding leaf `leaf`, or of the nearest run to it
// where no run does.
std::size_t run_holding(const LiveObject& object, kernel::Wide leaf) {
    for (std::size_t index = 0; index < object.runs.size(); ++index) {
        if (leaf < kernel::Wide{object.runs[index].hi}) {
            return index;
        }
    }
    return object.runs.size() - 1;
}

} // namespace

bool resource_declares_array(CXCursor variable) {
    const CXType declared = clang_getCursorType(variable);
    if (is_array(declared)) {
        return true;
    }
    const bool deduced = declared.kind == CXType_Auto ||
                         (declared.kind == CXType_Pointer && clang_getPointeeType(declared).kind == CXType_Auto);
    if (!deduced) {
        return false;
    }
    const std::vector<CXCursor> initializer = operands_of(variable);
    return initializer.size() == 1 && decays_array(initializer.front());
}

// A local array: its storage of `N` leaves is acquired where it is declared,
// its elements' initializers are evaluated in order, and its objects begin
// together, initialized by a braced list or indeterminate with none
// (MEM-057; C++ [dcl.init.aggr]).
ResourceLowering::Done ResourceLowering::lower_array(CXCursor variable, const std::string& name,
                                                     std::vector<CXCursor> initializer) {
    const CXType type = clang_getCanonicalType(clang_getCursorType(variable));
    const auto refuse = [&](std::string what) {
        return std::unexpected(resource_refusal(variable, std::string(kArrays),
                                                "local '" + name + "' is " + std::move(what) +
                                                    ", which the resource program does not model"));
    };
    if (!is_array(type)) {
        return refuse("a pointer 'auto' deduces from an array");
    }
    if (type.kind != CXType_ConstantArray) {
        return refuse("an array of variable extent");
    }
    const CXType element = clang_getArrayElementType(type);
    if (is_array(element)) {
        return refuse("an array of more than one dimension");
    }
    const auto scalar = resource_scalar(element);
    if (!scalar) {
        return refuse("an array of " + scalar.error());
    }
    const long long extent = clang_getArraySize(type);
    if (extent <= 0) {
        return refuse("an array of zero extent");
    }
    if (extent > kMaxExtent) {
        return refuse("an array of more elements than the lowering follows");
    }
    const auto leaves = static_cast<std::uint32_t>(extent);
    // The declaration's children hold the extent's expression before the
    // initializer, so the initializer is taken as the declaration names it.
    initializer.clear();
    if (const CXCursor written = clang_Cursor_getVarDeclInitializer(variable); clang_Cursor_isNull(written) == 0) {
        initializer.push_back(written);
    }
    bool initialized = false;
    if (!initializer.empty()) {
        const CXCursor list = initializer.front();
        if (initializer.size() != 1 || clang_getCursorKind(list) != CXCursor_InitListExpr) {
            return refuse(clang_getCursorKind(bridge::strip_parens(list)) == CXCursor_StringLiteral
                              ? "an array initialized by a string literal"
                              : "an array initialized by other than a braced list");
        }
        initializer = operands_of(list);
        if (initializer.size() > leaves) {
            return refuse("an array initialized by more elements than it has");
        }
        for (const CXCursor value : initializer) {
            const CXCursorKind kind = clang_getCursorKind(value);
            if (kind == CXCursor_InitListExpr) {
                return refuse("an array whose element is initialized by a braced list");
            }
            if (kind == CXCursor_UnexposedExpr && !bridge::implicit_operand(value).has_value()) {
                return refuse("an array initialized by a designated or otherwise unresolved element");
            }
        }
        initialized = true;
    }

    Live live;
    live.declaration = variable;
    live.type = *scalar;
    live.object.name = name;
    live.object.leaves = leaves;
    live.object.storage = resource::PointerVar{program_.pointers++};
    live.object.pointer = live.object.storage;
    live.object.region = resource::RegionVar{program_.regions++};
    emit(resource::Acquire{live.object.storage,
                           live.object.region,
                           resource::StorageKind::Automatic,
                           resource::ReleaseForm::ScopeEnd,
                           {},
                           resource::integer(extent),
                           1,
                           false},
         variable);
    live.object.runs = {LiveRun{0, leaves, resource::ObjectState::Absent, fresh_version()}};
    summarize(live.object);
    // The name is in scope in its own initializer (C++ [basic.scope.pdecl]):
    // an element read there is read from storage whose objects have not begun.
    state_.live.push_back(live);
    for (const CXCursor value : initializer) {
        auto computed = value_of(value, 0);
        if (!computed) {
            return std::unexpected(computed.error());
        }
        if (!(computed->type == *scalar)) {
            return std::unexpected(
                resource_refusal(value, std::string(kCorrespondence),
                                 "an initializer of array '" + name + "' is not of its element type"));
        }
    }
    const resource::PointerVar object{program_.pointers++};
    const resource::Version contents = fresh_version();
    const resource::ObjectState established =
        initialized ? resource::ObjectState::Initialized : resource::ObjectState::Indeterminate;
    emit(resource::Begin{object, state_.live.back().object.storage, leaves, 1, established, contents}, variable);
    LiveObject& begun = state_.live.back().object;
    begun.pointer = object;
    begun.runs = {LiveRun{0, leaves, established, contents}};
    summarize(begun);
    return {};
}

// The values of two `operands`, of which one is a pointer and the other of
// integral type, evaluated left to right.
auto ResourceLowering::pointer_and_index(const std::vector<CXCursor>& operands, unsigned depth)
    -> Lowered<std::pair<PointerValue, Value>> {
    if (is_pointer(operands[0])) {
        auto pointer = pointer_value(operands[0], depth + 1);
        if (!pointer) {
            return std::unexpected(pointer.error());
        }
        auto index = value_of(operands[1], depth + 1);
        if (!index) {
            return std::unexpected(index.error());
        }
        return std::pair{std::move(*pointer), std::move(*index)};
    }
    auto index = value_of(operands[0], depth + 1);
    if (!index) {
        return std::unexpected(index.error());
    }
    auto pointer = pointer_value(operands[1], depth + 1);
    if (!pointer) {
        return std::unexpected(pointer.error());
    }
    return std::pair{std::move(*pointer), std::move(*index)};
}

// `E1[E2]`: `*((E1)+(E2))`, the operands evaluated left to right, one a
// pointer and the other of integral type (C++ [expr.sub]).
ResourceLowering::Lowered<ResourceLowering::Place> ResourceLowering::subscript_place(CXCursor expression,
                                                                                     unsigned depth) {
    const std::vector<CXCursor> operands = operands_of(expression);
    if (operands.size() != 2 || is_pointer(operands[0]) == is_pointer(operands[1])) {
        return std::unexpected(resource_refusal(expression, std::string(kCorrespondence),
                                                "the operands of this subscript could not be resolved"));
    }
    const auto parts = pointer_and_index(operands, depth);
    if (!parts) {
        return std::unexpected(parts.error());
    }
    auto moved = offset_by(parts->first, parts->second, false, expression);
    if (!moved) {
        return std::unexpected(moved.error());
    }
    const auto type = resource_scalar(clang_getCursorType(expression));
    if (!type || !moved->pointer.has_value() || !(*type == moved->type)) {
        return std::unexpected(resource_refusal(expression, std::string(kCorrespondence),
                                                "the element this subscript designates is not of its type"));
    }
    return place_through(*moved->pointer, moved->region, moved->type, moved->element);
}

// An array converted to a pointer: the pointer to its first element, in the
// array object of all its elements (MEM-057; C++ [conv.array]).
ResourceLowering::Lowered<ResourceLowering::PointerValue> ResourceLowering::decayed_pointer(CXCursor array) {
    const CXCursor named = without_parentheses(array);
    const Live* live =
        clang_getCursorKind(named) == CXCursor_DeclRefExpr ? find_live(clang_getCursorReferenced(named)) : nullptr;
    if (live == nullptr || live->naming != Naming::Object || live->object.runs.empty()) {
        return std::unexpected(resource_refusal(array, std::string(kArrays),
                                                "an array that is not a local array of this function is not "
                                                "modeled by the resource program"));
    }
    return PointerValue{live->object.pointer, live->object.region, live->type};
}

// `p + i`, `i + p` and `p - i`: an offset of `p` by the value of `i`, or by
// its negation (MEM-057; C++ [expr.add]).
ResourceLowering::Lowered<ResourceLowering::PointerValue> ResourceLowering::offset_pointer(CXCursor expression,
                                                                                           unsigned depth) {
    const std::vector<CXCursor> operands = operands_of(expression);
    const CXBinaryOperatorKind op = clang_getCursorBinaryOperatorKind(expression);
    if (clang_getCursorKind(expression) != CXCursor_BinaryOperator ||
        (op != CXBinaryOperator_Add && op != CXBinaryOperator_Sub)) {
        return std::unexpected(resource_refusal(expression, std::string(kArrays),
                                                "a pointer given by a " + resource_kind_name(expression) +
                                                    " is not modeled by the resource program"));
    }
    if (operands.size() != 2 || is_pointer(operands[0]) == is_pointer(operands[1]) ||
        (op == CXBinaryOperator_Sub && !is_pointer(operands[0]))) {
        return std::unexpected(resource_refusal(expression, std::string(kCorrespondence),
                                                "the operands of this pointer arithmetic could not be resolved"));
    }
    const auto parts = pointer_and_index(operands, depth);
    if (!parts) {
        return std::unexpected(parts.error());
    }
    return offset_by(parts->first, parts->second, op == CXBinaryOperator_Sub, expression);
}

// The offset of `base` by `index` elements, or by its negation, into `into`
// or a pointer of its own. The checker owes its bounds (MEM-013); the element
// it designates is spelled as the checker spells the offset, the stride of an
// array of scalars being one.
ResourceLowering::Lowered<ResourceLowering::PointerValue> ResourceLowering::offset_by(
    const PointerValue& base, const Value& index, bool negated, CXCursor at, std::optional<resource::PointerVar> into) {
    if (!base.pointer.has_value()) {
        return std::unexpected(resource_refusal(at, std::string(kArrays),
                                                "an offset of a null pointer constant is not modeled by the "
                                                "resource program"));
    }
    kernel::Term amount = mathematical(index);
    if (negated) {
        amount = resource::times(resource::integer(-1), std::move(amount));
    }
    const resource::PointerVar result = into.value_or(resource::PointerVar{program_.pointers++});
    emit(resource::Offset{result, *base.pointer, amount}, at);
    kernel::Term element = resource::plus(base.element.value_or(resource::integer(0)), std::move(amount));
    return PointerValue{result, base.region, base.type, element_spelling(std::move(element))};
}

// `++p`, `--p`, `p++`, `p--`, `p += i` and `p -= i` at the top of a
// full-expression: the local pointer is offset in place (MEM-051, MEM-057).
ResourceLowering::Done ResourceLowering::step_pointer(CXCursor statement, CXCursor pointer,
                                                      std::optional<CXCursor> amount, bool negated) {
    const CXCursor named = without_parentheses(pointer);
    Live* live =
        clang_getCursorKind(named) == CXCursor_DeclRefExpr ? find_live(clang_getCursorReferenced(named)) : nullptr;
    if (live == nullptr || live->naming != Naming::Pointer) {
        return std::unexpected(resource_refusal(named, std::string(kArrays),
                                                "a pointer that is not a local pointer of this function is not "
                                                "modeled by the resource program yet"));
    }
    Value index{resource::integer(1), kernel::kMathInteger};
    if (amount.has_value()) {
        auto value = value_of(*amount, 0);
        if (!value) {
            return std::unexpected(value.error());
        }
        index = std::move(*value);
    }
    // `emit` does not move what is live, so `live` still names it.
    const PointerValue base{live->alias, live->designates, live->type, live->element};
    auto moved = offset_by(base, index, negated, statement, live->alias);
    if (!moved) {
        return std::unexpected(moved.error());
    }
    live->element = moved->element;
    return {};
}

// A read of one element: through the run that holds it where its index is a
// literal, and otherwise through the one run its elements are joined into.
// An index outside the array reads through the nearest run, so that the
// checker refuses the access by its bounds (MEM-057).
ResourceLowering::Lowered<ResourceLowering::Value> ResourceLowering::read_element(const Place& place, CXCursor at) {
    LiveObject& object = place.object->object;
    const auto index = resource::integer_value(place.element.value_or(resource::integer(0)));
    if (!index.has_value() && !advancing_element(place)) { // MEM-061
        collapse_runs(object, false);
    }
    const resource::Version version = object.runs[run_holding(object, index.value_or(0))].version;
    const resource::LogicalVar target = fresh_logical(place.type);
    const resource::LogicalVar saved = fresh_logical(place.type);
    emit(resource::Read{target, saved, place.pointer, 1, version}, at);
    return Value{kernel::Term::variable(kernel::VarIndex{target.value}), place.type};
}

// A write of one element at a fresh version. At a literal index in an
// indeterminate run, the element is split from the run first, so that it
// alone becomes initialized; in an initialized run the whole run takes the
// version. At any other index the runs are joined first, and the write leaves
// their state as it was (MEM-018, MEM-057). The value an assignment stores in
// a scalar member of an automatic class object names the member's contents;
// named contents are stored in one leaf, so the member is split from its run
// whatever the run's state (MEM-062, MEM-066).
ResourceLowering::Done ResourceLowering::write_element(const Place& place, CXCursor at,
                                                       const std::optional<Value>& value) {
    if (std::optional<Done> advanced = advancing_write(place, at)) { // MEM-061
        return *advanced;
    }
    LiveObject& object = place.object->object;
    const auto index = resource::integer_value(place.element.value_or(resource::integer(0)));
    // A literal index outside the array is joined as any other index is; the
    // checker refuses the write itself.
    const bool outside = index.has_value() && (*index < 0 || *index >= kernel::Wide{object.leaves});
    if (!index.has_value() || outside) {
        collapse_runs(object, false);
    }
    const kernel::Wide leaf = outside ? 0 : index.value_or(0);
    const bool literal = index.has_value() && !outside;
    const resource::ObjectState before = object.runs[run_holding(object, leaf)].state;
    // A member's leaf is always at a literal index of its object.
    const bool names = value.has_value() && place.member && place.object->storage == resource::StorageKind::Automatic;
    if (literal && (names || before == resource::ObjectState::Indeterminate)) {
        const auto at_leaf = static_cast<std::uint32_t>(leaf);
        std::vector<LiveRun> split;
        for (const LiveRun& run : object.runs) {
            if (at_leaf < run.lo || at_leaf >= run.hi) {
                split.push_back(run);
                continue;
            }
            if (run.lo < at_leaf) {
                split.push_back(LiveRun{run.lo, at_leaf, run.state, run.version});
            }
            split.push_back(LiveRun{at_leaf, at_leaf + 1, run.state, run.version});
            if (at_leaf + 1 < run.hi) {
                split.push_back(LiveRun{at_leaf + 1, run.hi, run.state, run.version});
            }
        }
        object.runs = std::move(split);
    }
    const resource::Version written = fresh_version();
    if (names) {
        name_contents(written, place.type, value, at);
    }
    emit(resource::Write{place.pointer, 1, written}, at);
    // A write makes the objects of its chunk initialized only where it covers
    // the chunk exactly, which the checker decides by the terms' spelling:
    // never at an index that is not a literal.
    LiveRun& run = object.runs[run_holding(object, leaf)];
    if (run.state != resource::ObjectState::Absent) {
        run.version = written;
        if (literal && run.hi - run.lo == 1) {
            run.state = resource::ObjectState::Initialized;
        }
    }
    summarize(object);
    return {};
}

// Where routes meet: the runs are cut wherever a run of any route ends, and
// each piece keeps its state and version where every route gives it the same
// ones, and is otherwise in the least state and at a join version (MEM-050,
// MEM-057). Adjacent pieces that agree are one run again.
void ResourceLowering::join_runs(std::size_t index, const std::vector<Route>& routes) {
    // The first route's state is the one being joined into; the others still
    // hold their own.
    std::vector<LiveObject> arrivals;
    arrivals.reserve(routes.size());
    arrivals.push_back(state_.live[index].object);
    for (std::size_t other = 1; other < routes.size(); ++other) {
        arrivals.push_back(routes[other].state.live[index].object);
    }
    arrivals = advancing_arrivals(index, routes, std::move(arrivals)); // MEM-061
    std::vector<std::uint32_t> cuts;
    for (const LiveObject& arriving : arrivals) {
        for (const LiveRun& run : arriving.runs) {
            cuts.push_back(run.lo);
            cuts.push_back(run.hi);
        }
    }
    std::ranges::sort(cuts);
    const auto [first, last] = std::ranges::unique(cuts);
    cuts.erase(first, last);
    struct Piece {
        LiveRun run;
        std::vector<resource::Version> versions;
    };
    std::vector<Piece> pieces;
    for (std::size_t cut = 0; cut + 1 < cuts.size(); ++cut) {
        Piece piece{LiveRun{cuts[cut], cuts[cut + 1], resource::ObjectState::Initialized, {}}, {}};
        for (const LiveObject& arriving : arrivals) {
            const LiveRun& run = arriving.runs[run_holding(arriving, cuts[cut])];
            piece.run.state = std::min(piece.run.state, run.state);
            piece.versions.push_back(run.version);
        }
        if (!pieces.empty() && pieces.back().run.state == piece.run.state && pieces.back().versions == piece.versions) {
            pieces.back().run.hi = piece.run.hi;
        } else {
            pieces.push_back(std::move(piece));
        }
    }
    LiveObject& joined = state_.live[index].object;
    joined.runs.clear();
    for (Piece& piece : pieces) {
        const bool agree = std::ranges::all_of(
            piece.versions, [&](const resource::Version& version) { return version == piece.versions.front(); });
        piece.run.version = agree ? piece.versions.front() : fresh_version();
        joined.runs.push_back(piece.run);
    }
    summarize(joined);
    advance_joined(index, arrivals); // MEM-061
}

// The runs of an array joined into one, initialized only where every element
// is, and otherwise indeterminate: before an access at an index that is not a
// literal, at the end of its lifetime, and, `renamed` to a version of its own,
// at a loop's head (MEM-057).
void ResourceLowering::collapse_runs(LiveObject& object, bool renamed) {
    if (object.runs.empty()) {
        return;
    }
    collapse_advance(object); // MEM-061
    summarize(object);
    const bool agree = std::ranges::all_of(
        object.runs, [&](const LiveRun& run) { return run.version == object.runs.front().version; });
    const resource::Version version = agree && !renamed ? object.version : fresh_version();
    object.runs = {LiveRun{0, object.leaves, object.state, version}};
    summarize(object);
}

} // namespace cppl::clangbridge::detail

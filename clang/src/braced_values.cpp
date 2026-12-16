#include "aggregate_values.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "lowering.hpp"
#include "places.hpp"
#include "types.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

// A braced list of a record or an array where it is a value rather than a
// local's initializer: returned, or assigned to an object (C++ [stmt.return],
// [expr.assign]). C++ initializes the object it forms exactly as a local's
// aggregate initializer would (C++ [dcl.init.list]), so its members are taken as
// a local's are (declarations.cpp `collect_leaves`): in the order they are
// written, each left out one value-initialized, each named one by name. Each is
// bound at its declared type, so a refined member owes its predicate where the
// value enters it (SPEC.md 12.10, REFINEOBL-002), and the value is assembled
// from every one of them (TRUST.md TCB-AGGREGATE-001).
namespace cppl::clangbridge::detail {

using bridge::presumed_location;
using bridge::same_modeled_value;

namespace {

// The value of `type` at `path`, a member that is itself a record or an array
// assembled from its own members, and each scalar member the next of `reads`,
// which must be the read of the leaf at that path.
std::optional<Expr> assemble(const Type& type, const std::vector<PlaceStep>& path,
                             const std::vector<BodyLowering::AggregateLeaf>& leaves, const std::vector<Expr>& reads,
                             std::size_t& next, CXCursor at) {
    if (!aggregates::structural(type) || path.size() >= kMaxPlaceDepth) {
        return std::nullopt;
    }
    const bool array = type.representation.kind != source::RepresentationKind::Record;
    Aggregate assembled;
    for (std::size_t member = 0; member < type.projections.size(); ++member) {
        std::vector<PlaceStep> reached = path;
        reached.push_back(
            PlaceStep{array ? PlaceStep::Kind::Element : PlaceStep::Kind::Field, static_cast<std::uint32_t>(member)});
        if (type.projections[member].kind == TypeKind::Value) {
            std::optional<Expr> nested = assemble(type.projections[member], reached, leaves, reads, next, at);
            if (!nested) {
                return std::nullopt;
            }
            assembled.operands.push_back(std::move(*nested));
            continue;
        }
        if (next >= reads.size() || leaves[next].path != reached) {
            return std::nullopt;
        }
        assembled.operands.push_back(reads[next++]);
    }
    Expr expr;
    expr.type = type;
    expr.location = presumed_location(clang_getCursorLocation(at));
    expr.node = std::move(assembled);
    return expr;
}

} // namespace

std::optional<Expr> BodyLowering::lower_braced(CXCursor list, const std::string& written, const Locals& locals,
                                               CXCursor at,
                                               const std::function<std::optional<Expr>(Expr, const Locals&)>& rest,
                                               DestructorModel destructors) {
    const Type type = convert_type(clang_getCursorType(list), 0, ReferenceModel::Opaque, refinements, destructors);
    std::vector<AggregateLeaf> leaves;
    if (auto refusal = collect_leaves(type, list, written, {}, leaves)) {
        return reject(*refusal);
    }
    Locals state = locals;
    std::vector<std::uint32_t> versions;
    std::vector<Expr> values;
    std::vector<Expr> reads;
    for (const AggregateLeaf& leaf : leaves) {
        std::vector<std::size_t> invalidated;
        std::optional<Expr> evaluated = initial_value(leaf, state, invalidated, at);
        if (!evaluated) {
            return std::nullopt;
        }
        if (const auto* unsupported = std::get_if<Unsupported>(&evaluated->node)) {
            return reject(unsupported->reason);
        }
        if (!invalidated.empty()) {
            return reject("initializing '" + leaf.spelling + "' has uncertain aliases; use a separate call statement");
        }
        if (!same_modeled_value(leaf.type, evaluated->type)) {
            return reject("initializing '" + leaf.spelling + "' of type '" + leaf.type.spelling + "' from '" +
                          evaluated->type.spelling + "' is a conversion that is not modeled");
        }
        versions.push_back(next_version++);
        Expr read;
        read.type = leaf.type;
        read.location = presumed_location(clang_getCursorLocation(at));
        read.node = PlaceRef{versions.back(), anonymous_place(leaf.spelling)};
        reads.push_back(std::move(read));
        values.push_back(std::move(*evaluated));
    }
    std::size_t next = 0;
    std::optional<Expr> whole = assemble(type, {}, leaves, reads, next, at);
    if (!whole || next != reads.size()) {
        return reject("'" + written + "' of type '" + type.spelling +
                      "' is not assembled from the members its braced list initializes");
    }
    std::optional<Expr> body = rest(std::move(*whole), state);
    if (!body) {
        return std::nullopt;
    }
    // Innermost member last, so each member's version is bound before what
    // reads it and the version order matches the binding order.
    for (std::size_t leaf = leaves.size(); leaf > 0; --leaf) {
        body = bind(versions[leaf - 1], anonymous_place(leaves[leaf - 1].spelling), std::move(values[leaf - 1]),
                    std::move(*body), at, leaves[leaf - 1].type);
    }
    return body;
}

} // namespace cppl::clangbridge::detail

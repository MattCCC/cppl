#include "cppl/clang/ast.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "elaborate_detail.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <utility>
#include <variant>
#include <vector>

// An element a term selects of an array a value holds: `row.values[i]` of a
// parameter passed by value (SPEC.md 12.10, STORAGE-005). The formal core
// observes a component by its position alone, so the element is the one at
// position 0 where the index is 0, the one at position 1 where it is 1, and so
// on; the last stands where the index is none of the others, and the bound the
// subscript owes beside it (`ElementBound`) shows that the index is then the
// last position. An element that is itself an object is stated component by
// component, since the core selects between scalars alone.
namespace cppl::elaboration::detail::elaborator {

namespace {

using clangbridge::Expr;
using clangbridge::Type;
using clangbridge::TypeKind;

// The components one read may be stated over. A cost threshold.
constexpr std::size_t kMaxSelectedComponents = 256;

bool array_value(const Type& type) {
    using Kind = source::RepresentationKind;
    return (type.representation.kind == Kind::Array || type.representation.kind == Kind::StdArray) &&
           type.representation.rejection.empty() && !type.projections.empty();
}

// The operand a component is selected from, through the bounds around it.
const Expr* selected_from(const Expr& expr) {
    if (const auto* projection = std::get_if<clangbridge::Projection>(&expr.node)) {
        return projection->operands.size() == 1 ? &projection->operands.front() : nullptr;
    }
    const auto* bound = std::get_if<clangbridge::ElementBound>(&expr.node);
    return bound != nullptr && bound->operands.size() == 2 ? &bound->operands[1] : nullptr;
}

const clangbridge::Element* selected_element(const Expr& expr) {
    const auto* element = std::get_if<clangbridge::Element>(&expr.node);
    return element != nullptr && element->operands.size() == 2 && array_value(element->operands[0].type) ? element
                                                                                                         : nullptr;
}

class Selection {
  public:
    // What the components at `path`, the outermost first, of `expr` are, or
    // nothing where it would be stated over too many, or between values the
    // core does not select between.
    std::optional<Expr> component(const Expr& expr, std::vector<std::uint32_t> path) {
        if (const auto* projection = std::get_if<clangbridge::Projection>(&expr.node);
            projection != nullptr && projection->operands.size() == 1) {
            path.insert(path.begin(), projection->index);
            return component(projection->operands.front(), std::move(path));
        }
        if (const auto* bound = std::get_if<clangbridge::ElementBound>(&expr.node);
            bound != nullptr && bound->operands.size() == 2) {
            std::optional<Expr> observed = component(bound->operands[1], std::move(path));
            if (!observed.has_value()) {
                return std::nullopt;
            }
            Expr owing;
            owing.type = observed->type;
            owing.location = expr.location;
            owing.node = clangbridge::ElementBound{bound->extent, {bound->operands[0], std::move(*observed)}};
            return owing;
        }
        if (const clangbridge::Element* element = selected_element(expr)) {
            return at_term(*element, expr.location, path);
        }
        if (remaining_ == 0) {
            return std::nullopt;
        }
        --remaining_;
        // Receiver array parameters are already projections. Select the
        // parameter directly. Never discard evaluation of a sibling operand.
        if (const auto* members = std::get_if<clangbridge::Aggregate>(&expr.node);
            members && array_value(expr.type) && path.size() == 1 &&
            members->operands.size() == expr.type.projections.size() && path.front() < members->operands.size() &&
            std::ranges::all_of(members->operands, [](const Expr& member) {
                return std::holds_alternative<clangbridge::ParameterRef>(member.node);
            })) {
            return members->operands[path.front()];
        }
        Expr selected = expr;
        for (const std::uint32_t index : path) {
            if (index >= selected.type.projections.size()) {
                return std::nullopt;
            }
            Expr inner;
            inner.type = selected.type.projections[index];
            inner.location = expr.location;
            inner.node = clangbridge::Projection{index, {std::move(selected)}};
            selected = std::move(inner);
        }
        return selected;
    }

  private:
    std::optional<Expr> at_term(const clangbridge::Element& element, const source::SourceLocation& location,
                                const std::vector<std::uint32_t>& path) {
        const Expr& subject = element.operands[0];
        const Expr& index = element.operands[1];
        Type type = subject.type.projections.front();
        for (const std::uint32_t step : path) {
            if (step >= type.projections.size()) {
                return std::nullopt;
            }
            Type inner = type.projections[step];
            type = std::move(inner);
        }
        if (type.kind == TypeKind::Value) {
            Expr whole;
            whole.type = type;
            whole.location = location;
            clangbridge::Aggregate parts;
            for (std::size_t part = 0; part < type.projections.size(); ++part) {
                std::vector<std::uint32_t> inner = path;
                inner.push_back(static_cast<std::uint32_t>(part));
                std::optional<Expr> held = at_term(element, location, inner);
                if (!held.has_value()) {
                    return std::nullopt;
                }
                parts.operands.push_back(std::move(*held));
            }
            if (parts.operands.empty()) {
                return std::nullopt;
            }
            whole.node = std::move(parts);
            return whole;
        }
        if (type.kind != TypeKind::Int && type.kind != TypeKind::Bool) {
            return std::nullopt;
        }
        std::optional<Expr> selected;
        for (std::size_t position = subject.type.projections.size(); position > 0; --position) {
            std::vector<std::uint32_t> inner = path;
            inner.insert(inner.begin(), static_cast<std::uint32_t>(position - 1));
            std::optional<Expr> held = component(subject, std::move(inner));
            if (!held.has_value()) {
                return std::nullopt;
            }
            if (!selected.has_value()) {
                selected = std::move(held);
                continue;
            }
            Expr place;
            place.type = index.type;
            place.location = index.location;
            place.node = clangbridge::IntLiteral{static_cast<std::int64_t>(position - 1)};
            Expr here;
            here.type.kind = TypeKind::Bool;
            here.type.spelling = "bool";
            here.location = index.location;
            here.node = clangbridge::Binary{clangbridge::BinaryOp::Equal, {index, std::move(place)}};
            Expr either;
            either.type = type;
            either.location = location;
            either.node = clangbridge::Conditional{{std::move(here), std::move(*held), std::move(*selected)}};
            selected = std::move(either);
        }
        return selected;
    }

    std::size_t remaining_ = kMaxSelectedComponents;
};

} // namespace

bool selects_at_term(const clangbridge::Expr& expr) {
    const Expr* at = &expr;
    while (selected_element(*at) == nullptr) {
        // A bound stated of its own is converted as one.
        if (at == &expr && std::holds_alternative<clangbridge::ElementBound>(expr.node)) {
            return false;
        }
        at = selected_from(*at);
        if (at == nullptr) {
            return false;
        }
    }
    return true;
}

std::optional<clangbridge::Expr> element_at_term(const clangbridge::Expr& expr) {
    return Selection{}.component(expr, {});
}

} // namespace cppl::elaboration::detail::elaborator

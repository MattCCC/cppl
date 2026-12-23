#pragma once

// The types, expressions and the function with a contract that the tests of
// verified contracts (unit_contracts_test) are written with.

#include "cppl/kernel/types.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/place.hpp"
#include "cppl/vir/types.hpp"

#include <cstdint>
#include <string>
#include <utility>

namespace contracts_test_detail {

namespace k = cppl::kernel;
namespace v = cppl::vir;

inline const auto kUnsigned = k::Type::integer(32, k::Signedness::Unsigned);
inline const auto vUnsigned = v::Type::integer(32, false);

inline v::Expr parameter(std::uint32_t position) {
    v::Expr expression;
    expression.type = vUnsigned;
    expression.node = v::ParameterRef{position, {}};
    return expression;
}

inline v::Expr equality(v::Expr left, v::Expr right) {
    v::Expr expression;
    expression.type = v::Type::boolean();
    expression.node = v::Binary{v::BinaryOp::Equal, {std::move(left), std::move(right)}};
    return expression;
}

// `unsigned first(unsigned x, unsigned y) ensures (result == x) { return x; }`
inline v::Function first() {
    v::Function function;
    function.symbol = v::SymbolId{"first"};
    function.qualified_name = "first";
    function.parameters = {{"x", vUnsigned}, {"y", vUnsigned}};
    function.result = vUnsigned;
    function.returned_value = parameter(0);
    function.contract = v::Contract{.postcondition = equality(parameter(2), parameter(0))};
    return function;
}

inline v::Expr number(std::int64_t value) {
    v::Expr expression;
    expression.type = vUnsigned;
    expression.node = v::IntLiteral{value};
    return expression;
}

// The place these tests version: one local of the body under test.
inline v::Place named(std::string spelling = "y") {
    v::Place place;
    place.root.kind = v::PlaceRoot::Kind::Local;
    place.root.id = 0;
    place.spelling = std::move(spelling);
    return place;
}

inline v::Expr local(std::uint32_t version) {
    v::Expr expression;
    expression.type = vUnsigned;
    expression.node = v::PlaceRef{version, named()};
    return expression;
}

inline v::Expr versioned(std::uint32_t version, v::Expr value, v::Expr body) {
    v::Expr expression;
    expression.type = body.type;
    expression.node = v::PlaceVersion{version, named(), {std::move(value), std::move(body)}, {}};
    return expression;
}

} // namespace contracts_test_detail

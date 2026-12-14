// Exercise the real Context::define and type_of implementations, including
// both binder order and refusal paths. Not a proof of native correspondence.
#include "cppl/kernel/context.hpp"

#include <cassert>
#include <cstdint>
#include <limits>
#include <vector>

using namespace cppl::kernel;

int main() {
    const IntType i8{8, Signedness::Signed};
    const IntType u16{16, Signedness::Unsigned};
    const Type I{i8}, U{u16};
    const Term zero = Term::literal(i8, 0);
    const Term one = Term::literal(i8, 1);
    Context ctx;
    auto expect_refusal = [&](Definition d, CoreErrorKind error) {
        const auto size = ctx.definition_count();
        auto result = ctx.define(std::move(d));
        assert(!result && result.error().kind == error);
        assert(ctx.definition_count() == size);
    };
    expect_refusal({DefId{7}, "forward", {}, I, Term::call(DefId{8}, {})}, CoreErrorKind::UnknownDefinition);
    expect_refusal({DefId{7}, "self", {}, I, Term::call(DefId{7}, {})}, CoreErrorKind::UnknownDefinition);
    assert(ctx.lookup(DefId{7}) == nullptr);
    assert(ctx.define({DefId{7}, "base", {}, I, zero}));
    expect_refusal({DefId{7}, "duplicate", {}, I, one}, CoreErrorKind::DuplicateDefinition);
    assert(ctx.lookup(DefId{7})->body == zero);
    expect_refusal({DefId{8}, "wrong result", {}, U, Term::call(DefId{7}, {})}, CoreErrorKind::TypeMismatch);
    expect_refusal({DefId{8}, "bad unused parameter", {Type::integer(65, Signedness::Signed)}, I, zero},
                   CoreErrorKind::MalformedType);
    expect_refusal({DefId{8}, "unbound", {}, I, Term::variable(VarIndex{0})}, CoreErrorKind::VariableOutOfScope);
    assert(ctx.define({DefId{8}, "base use", {}, I, Term::call(DefId{7}, {})}));
    assert(ctx.define({DefId{9}, "first", {I, U}, I, Term::variable(VarIndex{1})}));
    assert(ctx.define({DefId{10}, "second", {I, U}, U, Term::variable(VarIndex{0})}));
    const Term args = Term::call(DefId{9}, {zero, Term::literal(u16, 3)});
    assert(type_of(ctx, {}, args) == I);
    auto bad_args = type_of(ctx, {}, Term::call(DefId{9}, {one, zero}));
    assert(!bad_args && bad_args.error().kind == CoreErrorKind::TypeMismatch);
    const Type nominal = Type::value("domain", {I, U});
    const Type indexed = Type::indexed(I, 4);
    const Term proj = Term::project(nominal, 1, Term::variable(VarIndex{0}));
    const Term elem = Term::element(indexed, Term::variable(VarIndex{0}), Term::literal(u16, 3));
    const Type F = Type::floating(FloatFormat::Binary32);
    const Term fl = Term::float_literal(FloatFormat::Binary32, 0x3f800000u);
    const Term fp = Term::float_primitive(FloatOp::FAdd, F, {fl, fl});
    const Term prim = Term::primitive(PrimOp::AddWrap, i8, {zero, one});
    const std::vector<Type> pvars{nominal}, evars{indexed};
    assert(type_of(ctx, pvars, proj) == U);
    assert(type_of(ctx, evars, elem) == I);
    assert(type_of(ctx, {}, fp) == F);
    assert(type_of(ctx, {}, prim) == I);
    for (std::uint32_t id = 11; id < 75; ++id) {
        assert(ctx.define({DefId{id}, "chain", {}, I, Term::call(DefId{id == 11 ? 8u : id - 1}, {})}));
        // Do not retain native vector element pointers across appends.
        assert(ctx.lookup(DefId{7})->body == zero);
        assert(type_of(ctx, {}, args) == I);
        assert(type_of(ctx, pvars, proj) == U);
        assert(type_of(ctx, evars, elem) == I);
        assert(type_of(ctx, {}, fp) == F);
        assert(type_of(ctx, {}, prim) == I);
    }
    assert(ctx.definition_count() == 68);
    CoreLimits limits;
    limits.max_term_depth = std::numeric_limits<std::uint32_t>::max();
    auto too_deep = type_of(ctx, {}, zero, limits);
    assert(!too_deep && too_deep.error().kind == CoreErrorKind::DepthLimitExceeded);
    // Admission uses its own default depth, not the later caller's limit.
    Context boundary;
    auto body = zero;
    for (unsigned level = 0; level < 512; ++level) {
        std::vector<Term> operands;
        operands.push_back(std::move(body));
        body = Term::primitive(PrimOp::Convert, i8, std::move(operands));
    }
    assert(boundary.define({DefId{400}, "at default depth", {}, I, body}));
    assert(boundary.definition_count() == 1);
    CoreLimits larger;
    larger.max_term_depth = 513;
    std::vector<Term> operands;
    operands.push_back(std::move(body));
    auto too_nested = Term::primitive(PrimOp::Convert, i8, std::move(operands));
    assert(type_of(boundary, {}, too_nested, larger) == I);
    const auto deep_definition = boundary.define({DefId{1}, "past default depth", {}, I, std::move(too_nested)});
    assert(!deep_definition && deep_definition.error().kind == CoreErrorKind::DepthLimitExceeded);
    assert(boundary.definition_count() == 1 && boundary.lookup(DefId{1}) == nullptr);
    // The dependency order is the vector order, not the numeric order of IDs.
    assert(boundary.define({DefId{1}, "lower id", {}, I, Term::call(DefId{400}, {})}));
    const auto forward = boundary.define({DefId{2}, "future id", {}, I, Term::call(DefId{3}, {})});
    assert(!forward && forward.error().kind == CoreErrorKind::UnknownDefinition);
    assert(boundary.define({DefId{3}, "later admitted", {}, I, Term::call(DefId{1}, {})}));
    assert(boundary.define({DefId{2}, "now admitted", {}, I, Term::call(DefId{3}, {})}));
    const auto& rows = boundary.definitions();
    assert(rows.size() == 4 && rows[0].id.value == 400 && rows[1].id.value == 1 && rows[2].id.value == 3 &&
           rows[3].id.value == 2);
    // Invalid unused types may not enter the signature table.
    const auto invalid = boundary.define({DefId{8}, "empty nominal", {Type::value("")}, I, zero});
    assert(!invalid && invalid.error().kind == CoreErrorKind::MalformedType);
    assert(boundary.definition_count() == 4);
}

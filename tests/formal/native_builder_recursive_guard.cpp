// Full kernel test. The probe is the production linear_builder.hpp with only
// Builder's private access specifier changed. Other kernel objects are real.
#include "native_builder_probe.cpp"

#include <array>
#include <cassert>
#include <iostream>
#include <optional>
#include <utility>
#include <vector>

namespace k = cppl::kernel;
using Fuel = k::detail::BuilderFuel;
namespace {
template <class F> auto with_budget(k::Builder& b, std::uint32_t remaining, F&& f) {
    assert(b.fuel_.remaining() == Fuel::max_depth);
    assert(remaining <= Fuel::max_depth);
    std::array<std::optional<Fuel::Scope>, Fuel::max_depth> held{};
    for (std::uint32_t i = 0; i < Fuel::max_depth - remaining; ++i) {
        held[i].emplace(b.fuel_);
        assert(*held[i]);
    }
    auto result = std::forward<F>(f)();
    assert(b.fuel_.remaining() == remaining);
    return result;
}
} // namespace
int main() {
    k::Context context;
    const k::CoreLimits limits;
    const k::IntType u8{8, k::Signedness::Unsigned}, u16{16, k::Signedness::Unsigned};
    const k::Type locals[]{k::Type{u8}};
    const auto x = k::Term::variable(k::VarIndex{0});
    const auto lit = k::Term::literal(u8, 2);
    const auto conversion = k::Term::primitive(k::PrimOp::Convert, u16, {x});
    const auto quotient = k::Term::primitive(k::PrimOp::Quotient, u8, {x, lit});
    const auto remainder = k::Term::primitive(k::PrimOp::Remainder, u8, {x, lit});
    std::size_t cases = 0;
    // All four methods refuse before inspecting even deliberately malformed
    // operands. No cache, row, variable or marker may be published.
    {
        k::Builder b(context, locals, limits);
        const k::Prim malformed{k::PrimOp::Convert, u16, {}};
        assert(!with_budget(b, 0, [&] { return b.value(lit, u8); }));
        assert(!with_budget(b, 0, [&] { return b.variable(u8, {x}); }));
        assert(!with_budget(b, 0, [&] { return b.define_conversion(0, malformed); }));
        assert(!with_budget(b, 0, [&] { return b.define_division(malformed); }));
        assert(b.system_.variables.empty() && b.system_.constraints.empty() && b.system_.disjunctions.empty());
        assert(b.variables_.empty() && b.values_.empty() && b.divisions_.empty() && b.ranges_.empty());
        assert(b.fuel_.remaining() == Fuel::max_depth);
        cases += 4;
        assert(with_budget(b, 1, [&] { return b.value(lit, u8); }));
        assert(with_budget(b, 1, [&] { return b.value(lit, u8); })); // cached hit
        assert(!with_budget(b, 0, [&] { return b.value(lit, u8); }));
        cases += 3;
    }
    // Register before recursion; a successful conversion and a quotient /
    // remainder pair both need nested calls, and all guards unwind on refusal.
    for (const auto& factor : {conversion, quotient, remainder}) {
        const auto type = std::get<k::Prim>(factor.node).type;
        bool succeeded = false;
        for (std::uint32_t fuel = 0; fuel <= 8; ++fuel) {
            k::Builder b(context, locals, limits);
            auto result = with_budget(b, fuel, [&] { return b.variable(type, {factor}); });
            assert(b.fuel_.remaining() == Fuel::max_depth);
            if (fuel == 0 || fuel == 1)
                assert(!result);
            if (succeeded)
                assert(result);
            if (result) {
                succeeded = true;
                const auto n = b.system_.variables.size(), rows = b.system_.constraints.size();
                const auto hit = with_budget(b, 1, [&] { return b.variable(type, {factor}); });
                assert(hit && *hit == *result);
                assert(b.system_.variables.size() == n && b.system_.constraints.size() == rows);
                assert(!with_budget(b, 0, [&] { return b.variable(type, {factor}); }));
                cases += 2;
            }
            ++cases;
        }
        assert(succeeded);
    }
    std::cout << cases << " production recursive Builder budget edges passed\n";
}

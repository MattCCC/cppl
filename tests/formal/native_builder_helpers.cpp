// Test-only access to the actual Builder helpers. The generated include is
// exactly linear_builder.hpp with Builder's one access specifier changed to public.
#include "native_builder_probe.cpp"

#include <cassert>
#include <initializer_list>
#include <iostream>
#include <map>

namespace k = cppl::kernel;
namespace {
k::Expression expression(std::initializer_list<std::pair<std::uint32_t, k::Wide>> rows, k::Wide c) {
    k::Expression e;
    e.constant = c;
    for (const auto& [i, v] : rows)
        e.terms.emplace(i, v);
    return e;
}
bool same_rows(const k::Expression& e, const std::map<std::uint32_t, k::Wide>& oracle) {
    auto it = e.terms.begin();
    for (const auto& row : oracle) {
        if (it == e.terms.end() || *it != row)
            return false;
        ++it;
    }
    return it == e.terms.end();
}
} // namespace
int main() {
    k::CoreLimits limits;
    k::Context context;
    k::Builder builder(context, {}, limits);
    std::size_t cases = 0;
    for (k::Wide a = -8; a <= 8; ++a) {
        for (k::Wide b = -8; b <= 8; ++b) {
            const auto l = expression({{0, a}, {1, b}}, 3), r = expression({{0, b}, {1, a}}, -2);
            const auto v = [](const k::Expression& e, k::Wide x, k::Wide y) {
                k::Wide result = e.constant;
                for (const auto& [i, c] : e.terms)
                    result += c * (i == 0 ? x : y);
                return result;
            };
            auto d = builder.subtract(l, r);
            auto s = builder.scaled(l, b);
            auto f = builder.linear(l, r, 1);
            assert(d && s && f);
            for (k::Wide x = -4; x <= 4; ++x) {
                for (k::Wide y = -4; y <= 4; ++y) {
                    assert(v(*d, x, y) == v(l, x, y) - v(r, x, y));
                    assert(v(*s, x, y) == v(l, x, y) * b);
                    k::Wide cv = f->constant;
                    for (const auto& [i, c] : f->terms)
                        cv += c * (i == 0 ? x : y);
                    assert(cv == v(l, x, y) - v(r, x, y) + 1);
                    ++cases;
                }
            }
            for (auto [i, c] : d->terms) {
                (void)i;
                assert(c != 0);
            }
            for (auto [i, c] : s->terms) {
                (void)i;
                assert(c != 0);
            }
        }
    }
    const auto maximum = static_cast<k::Wide>((k::WideUnsigned{1} << 127) - 1);
    const auto minimum = -maximum - 1;
    const auto low = expression({{0, minimum}}, minimum);
    auto cancel = builder.subtract(low, low);
    assert(cancel && cancel->terms.empty() && cancel->constant == 0);
    assert(!builder.scaled(low, -1));
    assert(!builder.subtract(k::Expression{}, low));
    assert(!builder.finish(expression({}, maximum), 1));
    k::Wide wide = minimum;
    assert(k::subtract_wide(wide, minimum) && wide == 0);
    wide = 0;
    assert(!k::subtract_wide(wide, minimum));
    wide = maximum;
    assert(!k::subtract_wide(wide, -1));
    wide = -maximum;
    assert(k::add(wide, -1) && wide == minimum);
    k::Wide product = 0;
    assert(!k::multiply(minimum, -1, product));
    assert(k::multiply(maximum, -1, product) && product == -maximum);
    // Real kernel::divide/remainder and the production wrap-range method.
    assert(builder.floor_divide(minimum, 2) == minimum / 2);
    assert(builder.floor_divide(maximum, 2) == maximum / 2);
    const k::IntType u1{1, k::Signedness::Unsigned};
    for (k::Wide n = -100; n <= 100; ++n) {
        for (k::Wide d = 1; d <= 32; ++d) {
            const auto f = builder.floor_divide(n, d);
            assert(f * d <= n && n < (f + 1) * d);
        }
        const auto bounds = builder.wrap_range(expression({}, n), u1);
        assert(bounds.first == bounds.second && bounds.first == builder.floor_divide(n, 2));
    }
    const auto edge = builder.wrap_range(expression({}, minimum + 1), u1);
    assert(edge.first == minimum / 2 && edge.second == minimum / 2);
    // Exact ordered representation, not only equality under valuations.
    // In particular subtract erases only the updated key if it becomes zero.
    const auto sparse_l = expression({{0, 2}, {2, 3}, {4, 0}, {9, -7}}, 5);
    const auto sparse_r = expression({{1, 5}, {2, 3}, {9, -2}, {12, 8}}, 1);
    const std::map<std::uint32_t, k::Wide> expected_difference{{0, 2}, {1, -5}, {4, 0}, {9, -5}, {12, -8}};
    auto sparse_difference = builder.subtract(sparse_l, sparse_r);
    assert(sparse_difference && same_rows(*sparse_difference, expected_difference) && sparse_difference->constant == 4);
    const std::vector<std::pair<std::uint32_t, k::Wide>> expected_rows{{0, 2}, {1, -5}, {9, -5}, {12, -8}};
    auto sparse_row = builder.linear(sparse_l, sparse_r, 1);
    assert(sparse_row && sparse_row->terms == expected_rows && sparse_row->constant == 5);
    const std::map<std::uint32_t, k::Wide> expected_scaled{{0, -4}, {2, -6}, {9, 14}};
    auto sparse_scaled = builder.scaled(sparse_l, -2);
    assert(sparse_scaled && same_rows(*sparse_scaled, expected_scaled) && sparse_scaled->constant == -10);
    auto zero_scale = builder.scaled(sparse_l, 0);
    assert(zero_scale && zero_scale->terms.empty() && zero_scale->constant == 0);
    // The static-range method uses real variable metadata and narrowed ranges.
    const k::IntType i8{8, k::Signedness::Signed};
    builder.system_.variables.push_back({k::VariableRole::Value, i8, k::Term::literal(i8, 0)});
    builder.system_.variables.push_back(
        {k::VariableRole::Value, k::kMathInteger, k::Term::literal(k::kMathInteger, 0)});
    builder.system_.variables.push_back({k::VariableRole::Wrap, i8, k::Term::literal(i8, 0)});
    auto bounds = builder.static_range(expression({{0, -2}}, 3));
    assert(bounds && bounds->first == -251 && bounds->second == 259);
    assert(!builder.static_range(expression({{1, 1}}, 0)));
    builder.ranges_.emplace(1, std::pair<k::Wide, k::Wide>{-4, 9});
    bounds = builder.static_range(expression({{0, 2}, {1, -3}}, 3));
    assert(bounds && bounds->first == -280 && bounds->second == 269);
    assert(!builder.static_range(expression({{2, 1}}, 0)));
    assert(!builder.static_range(expression({{3, 1}}, 0)));
    assert(!builder.static_range(expression({{0, maximum}}, 0)));
    std::cout << cases << " valuation cases plus Builder refusal/range edges passed\n";
}

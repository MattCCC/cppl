// The two translation units differ only in their ordered storage implementation.
// Compare entire native systems, not merely their satisfiability or verdicts.
#include "cppl/kernel/linear.hpp"

#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <new>
#include <span>
#include <utility>
#include <vector>

namespace cppl::kernel {
std::expected<ArithmeticSystem, CoreError> arithmetic_system_reference(const Context&, std::span<const Proposition>,
                                                                       const Proposition&, const CoreLimits&,
                                                                       std::span<const Type>);
std::expected<void, std::string> refutes_reference(const ArithmeticSystem&, const ArithmeticCertificate&,
                                                   const CoreLimits&);
} // namespace cppl::kernel
namespace k = cppl::kernel;
namespace {
std::size_t cases = 0, live = 0, allocations = 0, remaining = 0;
bool fault = false;
void* allocate(std::size_t n) {
    if (fault) {
        if (remaining == 0)
            throw std::bad_alloc{};
        --remaining;
    }
    void* p = std::malloc(n == 0 ? 1 : n);
    if (!p)
        throw std::bad_alloc{};
    ++live;
    ++allocations;
    return p;
}
void release(void* p) noexcept {
    if (p) {
        assert(live);
        --live;
        std::free(p);
    }
}
struct Fault {
    explicit Fault(std::size_t n) {
        assert(!fault);
        remaining = n;
        fault = true;
    }
    ~Fault() {
        fault = false;
    }
    Fault(const Fault&) = delete;
    Fault& operator=(const Fault&) = delete;
};
void same(const k::ArithmeticSystem& a, const k::ArithmeticSystem& b) {
    assert(a.variables.size() == b.variables.size());
    for (std::size_t i = 0; i < a.variables.size(); ++i) {
        const auto& x = a.variables[i];
        const auto& y = b.variables[i];
        assert(x.role == y.role && x.type == y.type && x.term == y.term && x.lowest == y.lowest &&
               x.highest == y.highest);
    }
    assert(a.constraints == b.constraints && a.disjunctions == b.disjunctions);
    const auto valid = [&](const k::LinearConstraint& row) {
        for (std::size_t i = 0; i < row.terms.size(); ++i) {
            assert(row.terms[i].first < a.variables.size() && row.terms[i].second != 0);
            if (i)
                assert(row.terms[i - 1].first < row.terms[i].first);
        }
    };
    for (const auto& row : a.constraints)
        valid(row);
    for (const auto& pair : a.disjunctions) {
        valid(pair[0]);
        valid(pair[1]);
    }
}
using Result = std::expected<k::ArithmeticSystem, k::CoreError>;
void equal_result(const Result& a, const Result& b) {
    assert(a.has_value() == b.has_value());
    if (a)
        same(*a, *b);
    else
        assert(a.error().kind == b.error().kind && a.error().detail == b.error().detail);
}
k::Term literal(k::IntType t, k::Wide x) {
    return k::Term::literal(t, x);
}
k::Term binary(k::PrimOp op, k::IntType t, const k::Term& x, const k::Term& y) {
    return k::Term::primitive(op, t, {x, y});
}
k::Proposition eq(k::IntType t, const k::Term& x, const k::Term& y) {
    return k::Proposition::equality(k::Type{t}, x, y);
}
k::Proposition truth(const k::Term& x, bool v) {
    return eq(k::kBoolean, x, literal(k::kBoolean, v ? 1 : 0));
}
void compare(const k::Context& context, std::span<const k::Proposition> fs, const k::Proposition& p,
             const k::CoreLimits& l, std::span<const k::Type> g) {
    const auto a = k::arithmetic_system(context, fs, p, l, g);
    const auto b = k::arithmetic_system_reference(context, fs, p, l, g);
    equal_result(a, b);
    ++cases;
}
void compare_certificate(const k::ArithmeticSystem& s, const k::ArithmeticCertificate& c, const k::CoreLimits& l) {
    const auto a = k::refutes(s, c, l), b = k::refutes_reference(s, c, l);
    assert(a.has_value() == b.has_value());
    if (!a)
        assert(a.error() == b.error());
    ++cases;
}
void builder_cases() {
    const k::Term x = k::Term::variable(k::VarIndex{1}), y = k::Term::variable(k::VarIndex{0});
    constexpr std::array ops{k::PrimOp::AddWrap,   k::PrimOp::SubWrap,     k::PrimOp::MulWrap, k::PrimOp::Quotient,
                             k::PrimOp::Remainder, k::PrimOp::AddFits,     k::PrimOp::SubFits, k::PrimOp::MulFits,
                             k::PrimOp::Equal,     k::PrimOp::NotEqual,    k::PrimOp::Less,    k::PrimOp::LessEqual,
                             k::PrimOp::Greater,   k::PrimOp::GreaterEqual};
    for (const std::uint16_t w : {0, 1, 2, 7, 8, 16, 31, 32, 63, 64})
        for (const auto sign : {k::Signedness::Signed, k::Signedness::Unsigned}) {
            const k::IntType t{w, sign};
            if (!k::is_supported(t))
                continue;
            k::Context context;
            const k::Type locals[]{k::Type{t}, k::Type{t}};
            const auto zero = literal(t, 0);
            std::vector<k::Wide> constants;
            const auto add = [&](k::Wide n) {
                if (k::is_representable(t, n))
                    constants.push_back(n);
            };
            for (k::Wide v : {-3, -2, -1, 0, 1, 2, 3})
                add(v);
            if (w != 0) {
                const k::Wide m = k::Wide{1} << w;
                if (sign == k::Signedness::Signed) {
                    add(-m / 2);
                    add(m / 2 - 1);
                } else
                    add(m - 1);
            } else {
                add(-(k::Wide{1} << 63));
                add((k::Wide{1} << 64) - 1);
            }
            const auto p0 = eq(t, x, zero), p1 = eq(t, y, zero);
            const std::array facts{p0, p1, p0};
            const k::CoreLimits normal;
            for (const auto op : ops) {
                const auto result_type = (k::is_comparison(op) || k::is_representability(op)) ? k::kBoolean : t;
                const auto goal_for = [&](const k::Term& a, const k::Term& b) {
                    return eq(result_type, binary(op, t, a, b), literal(result_type, 0));
                };
                const auto both = goal_for(x, y);
                compare(context, {}, both, normal, locals);
                compare(context, facts, both, normal, locals);
                compare(context, std::span<const k::Proposition>{&both, 1}, k::Proposition::falsity(), normal, locals);
                for (const auto n : constants) {
                    const auto c = literal(t, n);
                    compare(context, {}, goal_for(x, c), normal, locals);
                    compare(context, {}, goal_for(c, y), normal, locals);
                    compare(context, {}, goal_for(c, c), normal, locals);
                }
            }
            // Both primitive types and both binder orders. Reusing the quotient
            // and remainder forces their mutually recursive registration paths.
            for (const k::Wide c : constants) {
                const auto divisor = literal(t, c);
                const auto q = binary(k::PrimOp::Quotient, t, x, divisor);
                const auto r = binary(k::PrimOp::Remainder, t, x, divisor);
                const auto identity = binary(k::PrimOp::AddWrap, t, binary(k::PrimOp::MulWrap, t, q, divisor), r);
                const auto p = eq(t, identity, x);
                const std::array fr{eq(t, r, zero), eq(t, q, y), eq(t, r, y), eq(t, q, y)};
                compare(context, fr, p, normal, locals);
            }
            for (const auto target : {k::IntType{1, k::Signedness::Unsigned}, k::IntType{8, k::Signedness::Signed},
                                      k::IntType{64, k::Signedness::Unsigned}, k::kMathInteger}) {
                const auto c = k::Term::primitive(k::PrimOp::Convert, target, {x});
                const auto again = k::Term::primitive(k::PrimOp::Convert, t, {c});
                compare(context, facts, eq(t, again, x), normal, locals);
                const auto cond = binary(k::PrimOp::LessEqual, t, x, y);
                const auto not_cond = k::Term::primitive(k::PrimOp::Not, k::kBoolean, {cond});
                compare(context, facts, truth(not_cond, true), normal, locals);
                const auto select = k::Term::primitive(k::PrimOp::Select, t, {not_cond, x, y});
                compare(context, facts, eq(t, select, x), normal, locals);
            }
            // Exact admission and resource boundaries; reuse the same input so
            // no large corpus or unbounded solver search is needed.
            for (const unsigned n : {0, 1, 2, 3, 4, 8}) {
                auto l = normal;
                l.max_arithmetic_facts = n;
                l.max_term_depth = n;
                l.max_normalization_steps = n;
                l.max_polynomial_terms = n;
                l.max_monomial_degree = n;
                compare(context, facts, eq(t, binary(k::PrimOp::MulWrap, t, x, y), zero), l, locals);
            }
            compare(context, facts, p0, normal, {}); // free-variable refusal
            const auto unknown = k::Term::call(k::DefId{9}, {});
            compare(context, {}, eq(t, unknown, x), normal, locals);
        }
}
k::ArithmeticCertificate sum(std::initializer_list<std::pair<std::uint32_t, k::Wide>> rows) {
    return k::ArithmeticCertificate{k::FarkasSum{{rows}}};
}
void certificate_cases() {
    const auto max = std::numeric_limits<k::Wide>::max(), min = std::numeric_limits<k::Wide>::min();
    k::CoreLimits limits;
    k::ArithmeticSystem sys;
    for (unsigned n : {0, 1, 2, 3, 7, 31, 127, 1024, 4096}) {
        sys.variables.clear();
        sys.constraints = {{{}, 0}, {{}, 1}};
        for (unsigned i = 0; i < n; ++i) {
            sys.variables.push_back({k::VariableRole::Value, k::kMathInteger, literal(k::kMathInteger, 0)});
            const auto a = static_cast<k::Wide>(i % 7 + 1);
            sys.constraints[0].terms.emplace_back(i, a);
            sys.constraints[1].terms.emplace_back(n - i - 1, -static_cast<k::Wide>((n - i - 1) % 7 + 1));
        }
        compare_certificate(sys, sum({{0, 1}, {1, 1}}), limits);
        assert(k::refutes(sys, sum({{0, 1}, {1, 1}}), limits));
        compare_certificate(sys, sum({{0, 2}, {1, 1}}), limits);
        compare_certificate(sys, sum({{1, 1}, {0, 1}}), limits);
        compare_certificate(sys, sum({{0, 1}, {0, 1}}), limits);
        compare_certificate(sys, sum({{0, 1}, {1, 0}}), limits);
        if (n) {
            sys.constraints[1].terms.emplace_back(0, 1);
            compare_certificate(sys, sum({{0, 1}, {1, 1}}), limits);
        }
    }
    sys.constraints = {{{{0, max}, {0, 1}, {0, -1}}, 1}, {{{0, -max}}, 0}};
    compare_certificate(sys, sum({{0, 1}, {1, 1}}), limits);
    assert(!k::refutes(sys, sum({{0, 1}, {1, 1}}), limits));
    sys.constraints = {{{{0, min}}, 1}};
    compare_certificate(sys, sum({{0, 2}}), limits);
    sys.constraints = {{{}, 1}};
    sys.disjunctions = {std::array{k::LinearConstraint{{}, 0}, k::LinearConstraint{{}, 1}}};
    const auto leaf = sum({{0, 1}});
    const auto branch = k::ArithmeticCertificate{k::DisjunctionCases{0, k::Box{leaf}, k::Box{leaf}}};
    for (unsigned n : {0, 1, 2, 3, 4}) {
        limits.max_certificate_nodes = n;
        compare_certificate(sys, branch, limits);
    }
}
void allocation_failures() {
    const k::IntType t{8, k::Signedness::Signed};
    const k::Type locals[]{k::Type{t}};
    const k::Context context;
    const auto x = k::Term::variable(k::VarIndex{0});
    const auto two = literal(t, 2);
    const auto q = binary(k::PrimOp::Quotient, t, x, two), r = binary(k::PrimOp::Remainder, t, x, two);
    const auto goal = eq(t, binary(k::PrimOp::AddWrap, t, binary(k::PrimOp::MulWrap, t, q, two), r), x);
    const auto expected = k::arithmetic_system(context, {}, goal, {}, locals);
    assert(expected);
    const auto before = live, start = allocations;
    {
        const auto actual = k::arithmetic_system(context, {}, goal, {}, locals);
        equal_result(actual, expected);
    }
    const auto count = allocations - start;
    assert(count > 0 && live == before);
    // All prefixes for the small case; an evenly spaced sample for a very
    // allocation-heavy implementation, retaining the first and final edges.
    const auto stride = count > 1024 ? (count + 1023) / 1024 : 1;
    for (std::size_t budget = 0; budget < count; budget += stride) {
        try {
            Fault f(budget);
            const auto result = k::arithmetic_system(context, {}, goal, {}, locals);
            assert(!result);
        } catch (const std::bad_alloc&) {
        }
        assert(live == before);
        ++cases;
    }
    try {
        Fault f(count - 1);
        const auto result = k::arithmetic_system(context, {}, goal, {}, locals);
        assert(!result);
    } catch (const std::bad_alloc&) {
    }
    assert(live == before);
    const auto recovered = k::arithmetic_system(context, {}, goal, {}, locals);
    equal_result(recovered, expected);
    ++cases;
}
} // namespace
void* operator new(std::size_t n) {
    return allocate(n);
}
void* operator new[](std::size_t n) {
    return allocate(n);
}
void operator delete(void* p) noexcept {
    release(p);
}
void operator delete[](void* p) noexcept {
    release(p);
}
void operator delete(void* p, std::size_t) noexcept {
    release(p);
}
void operator delete[](void* p, std::size_t) noexcept {
    release(p);
}
int main() {
    const auto before = live;
    builder_cases();
    certificate_cases();
    allocation_failures();
    assert(live == before);
    std::cout << cases << " full native ordered-storage differential/failure checks passed\n";
}

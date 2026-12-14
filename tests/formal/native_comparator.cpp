// Exercise actual kernel compare/describe; finite regression, not a proof.
#include "cppl/kernel/arithmetic.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <algorithm>
#include <cassert>
#include <compare>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <vector>

namespace k = cppl::kernel;
namespace {
struct TermLess {
    bool operator()(const k::Term& a, const k::Term& b) const {
        return std::is_lt(k::compare(a, b));
    }
};
std::vector<k::Type> type_samples() {
    using S = k::Signedness;
    using F = k::FloatFormat;
    const auto i8 = k::Type::integer(8, S::Signed);
    const auto u8 = k::Type::integer(8, S::Unsigned);
    const auto f32 = k::Type::floating(F::Binary32);
    const auto f64 = k::Type::floating(F::Binary64);
    std::vector<k::Type> ts{k::Type{k::kMathInteger},
                            i8,
                            u8,
                            f32,
                            f64,
                            k::Type::integer(1, S::Unsigned),
                            k::Type::integer(16, S::Signed),
                            k::Type::integer(64, S::Unsigned),
                            k::Type::indexed(i8, 2),
                            k::Type::indexed(i8, 10),
                            k::Type::indexed(u8, 2),
                            k::Type::indexed(f32, 2),
                            k::Type::indexed(i8, k::kUnboundedMagnitude)};
    // Embedded NUL, high bytes, and grammar delimiters are part of the name,
    // not delimiters. Every one of these names has a nonzero byte length.
    const std::vector<std::string> names{"a",
                                         "aa",
                                         "a:b",
                                         "a]{};",
                                         "3:a:b",
                                         "value[1:a]{i8;}",
                                         std::string("a\0b", 3),
                                         std::string(1, static_cast<char>(0xff)),
                                         std::string(1, static_cast<char>(0x80)),
                                         "\xC3\xA9"};
    for (const auto& name : names) {
        ts.push_back(k::Type::value(name, {}));
        ts.push_back(k::Type::value(name, {i8, u8}));
        ts.push_back(k::Type::value(name, {u8, i8}));
        ts.push_back(k::Type::value(name, {k::Type::indexed(f64, 12), k::Type::value(";}", {i8})}));
    }
    ts.push_back(ts[0]); // structural duplicate, copied payload
    return ts;
}
std::vector<k::Term> term_samples(const std::vector<k::Type>& types) {
    using T = k::Term;
    using S = k::Signedness;
    using F = k::FloatFormat;
    const k::IntType i8{8, S::Signed}, u8{8, S::Unsigned};
    const auto v0 = T::variable({0}), v1 = T::variable({1}), v2 = T::variable({2});
    std::vector<T> ts{v0,
                      v1,
                      v2,
                      T::literal(i8, 0),
                      T::literal(u8, 0),
                      T::literal(i8, -128),
                      T::literal(k::kMathInteger, -k::kUnboundedMagnitude),
                      T::literal(k::kMathInteger, k::kUnboundedMagnitude),
                      T::call({0}, {}),
                      T::call({0}, {v0}),
                      T::call({0}, {v0, v1}),
                      T::call({0}, {v1}),
                      T::call({1}, {v0}),
                      T::float_literal(F::Binary32, 0),
                      T::float_literal(F::Binary32, 0x80000000u),
                      T::float_literal(F::Binary64, 0),
                      T::float_literal(F::Binary64, 0x8000000000000000ull)};
    for (unsigned o = 0; o <= static_cast<unsigned>(k::PrimOp::Convert); ++o) {
        const auto op = static_cast<k::PrimOp>(o);
        ts.push_back(T::primitive(op, i8, {v0, v1}));
        ts.push_back(T::primitive(op, u8, {v1, v0}));
    }
    for (unsigned o = 0; o <= static_cast<unsigned>(k::FloatOp::FConvert); ++o) {
        const auto op = static_cast<k::FloatOp>(o);
        ts.push_back(T::float_primitive(op, k::Type::floating(F::Binary32), {v0, v1}));
        ts.push_back(T::float_primitive(op, k::Type::floating(F::Binary64), {v0, v1}));
    }
    for (const auto& type : types) {
        // Comparison itself works on raw vectors; these deliberately include
        // malformed arities and type/operation pairings. No such input is
        // passed to check or normalize; the comparator alone is exercised.
        ts.push_back(T::project(type, 0, v0));
        ts.push_back(T::project(type, 1, v1));
        ts.push_back(T::element(type, v0, v1));
    }
    const auto dom = k::Type::value("domain", {k::Type{i8}});
    ts.push_back(T{k::Projection{dom, 0, {}}});
    ts.push_back(T{k::Projection{dom, 0, {v0}}});
    ts.push_back(T{k::Projection{dom, 0, {v0, v1}}});
    const auto idx = k::Type::indexed(k::Type{i8}, 4);
    ts.push_back(T{k::Element{idx, {v0}}});
    ts.push_back(T{k::Element{idx, {v0, v1}}});
    ts.push_back(T{k::Element{idx, {v0, v1, v2}}});
    ts.push_back(ts.front());
    ts.push_back(ts[ts.size() - 3]);
    return ts;
}
} // namespace
int main() {
    const auto types = type_samples();
    std::map<std::string, k::Type> descriptions;
    for (const auto& type : types) {
        assert(k::is_supported(type));
        const auto [it, inserted] = descriptions.try_emplace(k::describe(type), type);
        assert(inserted || it->second == type);
    }
    for (const auto& a : types)
        for (const auto& b : types)
            assert((k::describe(a) == k::describe(b)) == (a == b));
    const auto terms = term_samples(types);
    // Native signedness enum order, decimal spelling, vector prefix.
    assert(k::compare(k::Term::literal({8, k::Signedness::Signed}, 0),
                      k::Term::literal({8, k::Signedness::Unsigned}, 0)) < 0);
    const auto v = k::Term::variable({0});
    assert(k::compare(k::Term::project(k::Type::integer(16, k::Signedness::Signed), 0, v),
                      k::Term::project(k::Type::integer(8, k::Signedness::Signed), 0, v)) < 0);
    assert(k::compare(k::Term::call({0}, {v}), k::Term::call({0}, {v, v})) < 0);
    for (const auto& a : terms)
        for (const auto& b : terms) {
            const auto ab = k::compare(a, b), ba = k::compare(b, a);
            assert((ab == 0) == (a == b));
            assert((ab < 0) == (ba > 0));
            assert((ab > 0) == (ba < 0));
        }
    // A strict total order on the finite corpus gives one ascending sequence.
    // Check ALL pairs in that sequence, not merely adjacent elements. This
    // detects a transitivity cycle regardless of insertion order.
    auto sorted = terms;
    for (std::size_t i = 1; i < sorted.size(); ++i)
        for (std::size_t j = i; j > 0 && TermLess{}(sorted[j], sorted[j - 1]); --j)
            std::swap(sorted[j], sorted[j - 1]);
    for (std::size_t i = 0; i < sorted.size(); ++i)
        for (std::size_t j = i; j < sorted.size(); ++j)
            assert(k::compare(sorted[i], sorted[j]) <= 0);
    std::map<k::Term, unsigned, TermLess> first, reversed;
    for (const auto& t : terms)
        ++first[t];
    for (auto it = terms.rbegin(); it != terms.rend(); ++it)
        ++reversed[*it];
    assert(first == reversed);
    for (const auto& t : terms) {
        auto it = first.find(t);
        assert(it != first.end() && it->first == t);
    }
    std::cout << "native comparator: " << types.size() * types.size() << " type pairs, " << terms.size() * terms.size()
              << " term pairs, " << first.size() << " unique keys\n";
}

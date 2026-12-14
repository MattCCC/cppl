// Standalone regression for the actual substitution.cpp implementation.
#include "cppl/kernel/substitution.hpp"

#include <cassert>
#include <cstddef>
#include <cstdint>
#include <iostream>
#include <limits>
#include <utility>
#include <vector>

using namespace cppl::kernel;

namespace {
constexpr std::uint32_t high = std::numeric_limits<std::uint32_t>::max();
const Type boolean{kBoolean};
const Type record = Type::value("T", {boolean});
const Type array = Type::indexed(boolean, 4);
const Type fp = Type::floating(FloatFormat::Binary64);
Term v(std::uint32_t i) {
    return Term::variable(VarIndex{i});
}
Term call(std::vector<Term> args) {
    return Term::call(DefId{7}, std::move(args));
}
Term wrap(unsigned tag, const std::vector<Term>& args) {
    switch (tag) {
        case 0:
            return call(args);
        case 1:
            return Term::primitive(PrimOp::Not, kBoolean, args);
        case 2:
            return Term{Projection{record, 0, args}};
        case 3:
            return Term{Element{array, args}};
        default:
            return Term::float_primitive(FloatOp::FNeg, fp, args);
    }
}
Proposition eq(Term a, Term b) {
    return Proposition::equality(boolean, std::move(a), std::move(b));
}
template <class F> void refuses(F run) {
    bool caught = false;
    try {
        run();
    } catch (const SubstitutionOverflow&) {
        caught = true;
    }
    assert(caught);
}
} // namespace
int main() {
    std::size_t cases = 0;
    // Raw children include malformed projection/element arities. These are
    // tested as native objects, not claimed to be represented logical terms.
    for (unsigned tag = 0; tag < 5; ++tag) {
        for (unsigned length = 0; length < 65; ++length) {
            for (std::uint32_t cutoff = 0; cutoff < 4; ++cutoff) {
                std::vector<Term> original, shifted, instantiated;
                for (std::uint32_t i = 0; i < length; ++i) {
                    const auto k = i % 7;
                    original.push_back(v(k));
                    shifted.push_back(v(k < cutoff ? k : k + 5));
                    instantiated.push_back(v(k == cutoff ? 9 + cutoff : k > cutoff ? k - 1 : k));
                }
                const auto input = wrap(tag, original);
                assert(shift(input, 5, cutoff) == wrap(tag, shifted));
                assert(instantiate(input, v(9), cutoff) == wrap(tag, instantiated));
                assert(input == wrap(tag, original));
                cases += 3;
            }
        }
        // Force failure after each possible prefix of successfully copied
        // children. The source object must survive unchanged.
        for (unsigned pos = 0; pos < 64; ++pos) {
            std::vector<Term> children(64, v(0));
            children[pos] = v(high);
            auto input = wrap(tag, children);
            refuses([&] { (void)shift(input, 1); });
            assert(input == wrap(tag, children));
            children[pos] = v(1);
            input = wrap(tag, children);
            refuses([&] { (void)instantiate(input, v(high), 1); });
            assert(input == wrap(tag, children));
            cases += 4;
        }
    }
    // Both quantifier forms increase depth; the lifted witness stays free.
    for (std::uint32_t depth = 0; depth < 65; ++depth) {
        auto input = eq(v(depth), v(depth + 1));
        auto expected_shift = eq(v(depth + 3), v(depth + 4));
        auto expected_inst = eq(v(11 + depth), v(depth));
        for (std::uint32_t i = 0; i < depth; ++i) {
            if (i % 2 == 0) {
                input = Proposition::for_all(boolean, input);
                expected_shift = Proposition::for_all(boolean, expected_shift);
                expected_inst = Proposition::for_all(boolean, expected_inst);
            } else {
                input = Proposition::exists(boolean, input);
                expected_shift = Proposition::exists(boolean, expected_shift);
                expected_inst = Proposition::exists(boolean, expected_inst);
            }
        }
        assert(shift(input, 3) == expected_shift);
        assert(instantiate(input, v(11)) == expected_inst);
        cases += 2;
        if (depth != 0) {
            refuses([&] { (void)instantiate(input, v(high)); });
            ++cases;
        }
    }
    std::cout << cases << " substitution traversal checks passed\n";
}

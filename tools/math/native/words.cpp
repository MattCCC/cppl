#include "commands.hpp"
#include "io.hpp"
#include "review.hpp"

#include <compare>
#include <cstddef>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <string_view>

// Differential test only. Use sign and magnitude, so even (2^64-1)^2
// is representable without signed overflow. Fail on larger intermediates.
namespace math {
namespace {
using Magnitude = __uint128_t;
struct Integer {
    Magnitude mag{};
    bool neg{};
    Integer(Magnitude n = 0, bool minus = false) : mag(n), neg(n && minus) {}
    bool operator==(const Integer&) const = default;
    bool operator<(const Integer& b) const {
        if (neg != b.neg)
            return neg;
        return neg ? mag > b.mag : mag < b.mag;
    }
    Integer operator-() const {
        return {mag, !neg};
    }
    Integer operator+(const Integer& b) const {
        if (neg != b.neg)
            return mag >= b.mag ? Integer(mag - b.mag, neg) : Integer(b.mag - mag, b.neg);
        if (mag > ~Magnitude{} - b.mag)
            throw std::overflow_error("word addition");
        return {mag + b.mag, neg};
    }
    Integer operator*(const Integer& b) const {
        if (b.mag && mag > ~Magnitude{} / b.mag)
            throw std::overflow_error("word multiplication");
        return {mag * b.mag, neg != b.neg};
    }
    Integer divide(const Integer& b, bool rem) const {
        if (!b.mag)
            throw std::domain_error("unguarded word division");
        return rem ? Integer(mag % b.mag, neg) : Integer(mag / b.mag, neg != b.neg);
    }
    string str() const {
        return (neg ? "-" : "") + std::to_string(static_cast<uint64_t>(mag));
    }
};
struct Word {
    bool sign;
    Magnitude modulus;
    explicit Word(const string& ty) : sign(!ty.starts_with('U')) {
        const string prefix = sign ? "Int" : "UInt";
        check(ty.starts_with(prefix), "word type");
        auto bits = number(ty.substr(prefix.size()));
        check(bits == 8 || bits == 16 || bits == 32 || bits == 64, "word width");
        modulus = Magnitude{1} << bits;
    }
    Integer narrow(Integer x) const {
        const auto m = x.mag % modulus;
        const auto r = x.neg && m ? modulus - m : m;
        if (sign && r >= modulus / 2)
            return {modulus - r, true};
        return {r};
    }
};
Integer value(const review::Expr& t, Integer x, Integer y) {
    if (t.leaf()) {
        if (t.is("x"))
            return x;
        if (t.is("y"))
            return y;
        Integer n;
        for (char d : t.op) {
            if (d < '0' || d > '9')
                throw std::runtime_error("word digit");
            n = n * Integer(10) + Integer(d - '0');
        }
        return n;
    }
    auto a = value(t[0], x, y);
    if (t.is("@Z"))
        return a;
    if (t.is("?"))
        return value(t[a.mag ? 1 : 2], x, y);
    if (t.is("&&") && !a.mag)
        return {};
    auto b = value(t[1], x, y);
    if (t.is("&&"))
        return b;
    if (t.is("+"))
        return a + b;
    if (t.is("-"))
        return a + (-b);
    if (t.is("*"))
        return a * b;
    if (t.is("/") || t.is("%"))
        return a.divide(b, t.is("%"));
    if (t.is("<"))
        return Integer(a < b);
    if (t.is("=="))
        return Integer(a == b);
    throw std::runtime_error("word operation " + t.op);
}
Integer expected(const string& op, Integer x, Integer y) {
    if (op == "Add")
        return x + y;
    if (op == "Sub")
        return x + (-y);
    if (op == "Mul")
        return x * y;
    if (op == "Div")
        return y.mag ? x.divide(y, false) : Integer{};
    if (op == "Mod")
        return y.mag ? x.divide(y, true) : x;
    throw std::runtime_error("word operation " + op);
}
} // namespace
void word_tests(const Strings& args) {
    check(args.empty(), "word-tests < TABLE");
    Set seen;
    size_t cases = 0;
    for (string line; std::getline(std::cin, line);) {
        auto first = line.find(' '), second = line.find(' ', first + 1);
        check(first != string::npos && second != string::npos && seen.insert(line.substr(0, second)).second,
              "word row");
        auto type = line.substr(0, first), op = line.substr(first + 1, second - first - 1);
        const Word source(type);
        bool cast = op.starts_with("Int") || op.starts_with("UInt");
        const Word target(cast ? op : type);
        auto goal = review::parse("law math_test(@Z x, @Z y) proves (" + line.substr(second + 1) + ");").goal;
        std::set<Integer> points;
        for (unsigned i = 0; i < 256; ++i)
            points.insert(source.narrow(i));
        for (unsigned bits : {7, 8, 15, 16, 31, 32, 63, 64})
            for (bool neg : {false, true})
                for (Integer d : {Integer{1, true}, Integer{}, Integer{1}})
                    points.insert(source.narrow(Integer{Magnitude{1} << bits, neg} + d));
        const std::set<Integer> zero{Integer{}};
        for (auto x : points)
            for (auto y : cast ? zero : points) {
                auto want = target.narrow(cast ? x : expected(op, x, y));
                if (value(goal, x, y) != want)
                    throw std::runtime_error(type + " " + op + " " + x.str() + " " + y.str());
                ++cases;
            }
    }
    check(std::cin.eof() && !std::cin.bad() && seen.size() == 104, "word coverage");
    std::cout << cases << " fixed-width checks passed\n";
}
} // namespace math

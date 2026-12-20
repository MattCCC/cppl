#!/usr/bin/env bash
# SPEC: COVERAGE-029, COVERAGE-071, COVERAGE-072, EXPR-029, VERIFIED-001, ERASE-002
# Aliases must share one mutable capture. RTTI must use the live complete
# object only when C++ evaluates the polymorphic operand.
set -euo pipefail
CPPL="$1"
CLANG="$4"
mkdir -p "$3"
cd "$(mktemp -d "$3/calls.XXXXXX")"

refuse() {
    local name="$1" reason="$2"
    cat > "$name.cpp"
    if "$CPPL" -std=c++23 -c "$name.cpp" -o "$name.o" > "$name.log" 2>&1 ||
        [[ -e "$name.o" ]] || ! grep -Fq "$reason" "$name.log"; then
        cat "$name.log" >&2
        echo "wrong outcome for $name" >&2
        exit 1
    fi
}

cat > observations.cpp <<'CPP'
#include <typeinfo>
struct P { unsigned x; };
struct B { virtual ~B() = default; };
struct C : B { unsigned n; };
struct D final : C { unsigned z; };
struct E final : B { unsigned m; };
verified bool a(D obj) ensures (result) { return typeid(static_cast<C&>(obj)) == typeid(D); }
verified bool b(D obj) ensures (result) { return typeid(*dynamic_cast<D*>(static_cast<B*>(&obj))) == typeid(D); }
verified bool c(D obj) ensures (result) { return typeid(dynamic_cast<C&>(static_cast<B&>(obj))) == typeid(D); }
verified bool d(D obj) ensures (result) { return dynamic_cast<E*>(dynamic_cast<C*>(static_cast<B*>(&obj))) == nullptr; }
verified bool e(const P* p) ensures (result) { return typeid(*p) == typeid(P); }
verified bool cv(D obj) ensures (result) { return typeid(static_cast<B&>(obj)) == typeid(const D&); }
verified bool hit(D obj) ensures (result) { return static_cast<bool>(dynamic_cast<D*>(static_cast<B*>(&obj))); }
verified bool miss(D obj) ensures (result) { return !dynamic_cast<E*>(static_cast<B*>(&obj)); }
verified unsigned f(unsigned i) ensures(result == i+2u) { auto a=[i]() mutable { return ++i; }; auto &ref=a; ref(); return a.operator()(); }
verified auto fp(unsigned i) -> unsigned ensures(result == i) { auto g=[](auto x) {return x;}; return g.operator()(i); }
verified unsigned copied(unsigned x) ensures (result == x + 1u) {
    auto count = [x]() mutable { return ++x; };
    auto copy = count;
    auto& alias = copy;
    alias();
    return count();
}
verified unsigned chain(unsigned x) ensures (result == x) {
    auto pass = [](auto y) { return y; };
    const auto& first = pass;
    const auto& next = first;
    auto copy = next;
    return copy.operator()<unsigned>(x);
}
int main() {
    return !a({}) || !b({}) || !c({}) || !d({}) || !e(nullptr) || f(4u) != 6u ||
           f(~0u) != 1u || fp(3u) != 3u || chain(9u) != 9u || copied(6u) != 7u ||
           !cv({}) || !hit({}) || !miss({});
}
CPP
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" observations.cpp --cppl-trust-report --cppl-emit-projection=erased.ii -o verified > report
    grep -Eq '^Function contracts proven: +12$' report
    grep -Eq '^Unresolved obligations: +0$' report
    ./verified
    "$CLANG" "-std=$standard" -x c++-cpp-output erased.ii -o native
    ./native
done
refuse stale 'does not satisfy its contract' <<'CPP'
verified unsigned wrong(unsigned x) ensures (result == x+1u) {
    auto count = [x]() mutable { return ++x; };
    auto& alias = count;
    alias.operator()();
    return count();
}
CPP
refuse escape 'escaping closure' <<'CPP'
template<class F> void save(F& ref) { static F* saved; saved = &ref; }
verified unsigned leak(unsigned x) ensures (result == x) {
    auto pass = [](unsigned y) { return y; };
    auto& alias = pass;
    save(alias);
    return pass(x);
}
CPP
refuse wrong_type 'does not satisfy its contract' <<'CPP'
#include <typeinfo>
struct Base { virtual ~Base() = default; };
struct Child final : Base {};
verified bool wrong(Child x) ensures (result) { return typeid(static_cast<Base&>(x)) == typeid(Base); }
CPP
refuse foreign 'unsupported-semantics' <<'CPP'
#include <typeinfo>
struct B { virtual ~B() = default; };
verified bool unknown(B* p) ensures (result) { return typeid(*p) == typeid(B); }
CPP
refuse bad_cast 'unsupported-semantics' <<'CPP'
#include <typeinfo>
struct B { virtual ~B() = default; };
struct D final : B {};
verified bool missing(B value) ensures (result) { return typeid(dynamic_cast<D&>(value)) == typeid(D); }
CPP
refuse conversion 'unsupported-semantics' <<'CPP'
#include <typeinfo>
struct B { virtual operator bool() const { return true; } };
verified bool unknown(B* p) ensures (result) { return typeid(*p) == typeid(B); }
CPP
refuse null_result 'unsupported-semantics' <<'CPP'
#include <typeinfo>
struct B { virtual ~B() = default; };
struct D final : B {};
verified bool missing(B value) ensures (result) { return typeid(*dynamic_cast<D*>(&value)) == typeid(D); }
CPP

#!/usr/bin/env bash
# SPEC: DEP-006, DEP-007, DEP-009, PURE-008, CONTRACT-001, EXISTS-003, FORALL-001
# Carry both the domain and value of an application through each binder shift.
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

cat > applications.cpp <<'CPP'
type Below(unsigned x) = unsigned where (self < x);
type Nonzero = unsigned where (self != 0u);
verified pure unsigned ident(unsigned n) expects (n != 0u) ensures (result == n) { return n; }
verified pure unsigned echo(Nonzero n) ensures (result == n) { return n; }
verified pure Nonzero again(Nonzero n) ensures (result == n) { return n; }
law refined(Nonzero n, @Seq<Below<again(n)>> s) expects (size(s)>0) proves (at(s,0)<n);
verified pure unsigned cap(const unsigned n, const Below<n> p) ensures (result == n) { return n; }
verified pure constexpr unsigned fixed(unsigned x) expects (x > 5u) ensures (result == x) { return x; }
law bound(Nonzero n, @Seq<Below<ident(echo(n))>> s) expects (size(s)>0) proves (at(s,0)<n);
law dep(Nonzero n, @Seq<Below<cap(n,0u)>> s) expects (size(s)>0) proves (at(s,0)<n);
law const_call(@Seq<Below<fixed(6u)>> s) expects (size(s)>0) proves (at(s,0)<6u);
law from_key(Nonzero n, @Map<unsigned, Below<ident(n)>> m) expects (contains(m,0u)) proves (at(m,0u)<n);
law forall_call() proves (forall (Nonzero n, @Seq<Below<ident(n)>> s) { size(s)>0 ==> at(s,0)<n });
law intro(Nonzero n, Below<ident(n)> i) proves (exists (Below<echo(n)> j) { j == i });
verified auto get(const unsigned n) -> Below<ident(n)> expects (n!=0u) { return n-1u; }
verified unsigned from(unsigned n) expects(n != 0u) ensures (result < n) { return get(n); }
verified auto relay(const unsigned n) -> Below<echo(n)> expects(n != 0u) { return get(n); }
law selected(unsigned n, @Seq<Below<(n > 0u ? ident(n) : 1u)>> s) proves (size(s) == size(s));
verified unsigned within(unsigned n) expects (n > 0u) ensures (result < n) { return n-1u; }
verified pure unsigned check(unsigned n) expects (n > 0u) ensures (result == n) { return n; }
verified auto read(const unsigned n) -> Below<check(n)> expects(n > 0u) { return within(n); }
verified unsigned use(const unsigned n) expects(n > 0u) ensures (result<n) { return read(n); }
verified unsigned zero() ensures (result == 0u) { return read(1u); }
int main() {
    return from(4u) != 3u || relay(3u) != 2u || use(6u) != 5u || zero() != 0u;
}
CPP
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" applications.cpp --cppl-trust-report --cppl-emit-projection=erased.ii -o verified > report
    grep -Eq '^Laws proven: +8$' report
    grep -Eq '^Function contracts proven: +13$' report
    grep -Eq '^Unresolved obligations: +0$' report
    ./verified
    "$CLANG" "-std=$standard" -x c++-cpp-output erased.ii -o native
    ./native
done

# The body ignores its argument. Its type still restricts the call.
refuse ignored "law 'ignored' is not proven" <<'CPP'
type Nonzero = unsigned where (self != 0u);
using Input = Nonzero;
verified pure unsigned fixed(Input n) ensures (result == 1u) { return 1u; }
law ignored(unsigned n) proves (fixed(n) == 1u);
CPP
refuse nested "law 'nested' is not proven" <<'CPP'
type Nonzero = unsigned where (self > 0u);
type Below(unsigned x) = unsigned where (self < x);
verified pure unsigned echo(Nonzero x) ensures (result == x) { return x; }
verified pure unsigned fixed(unsigned x) expects (x <= 1u) ensures (result == 1u) { return 1u; }
law nested(@Map<unsigned, Below<fixed(echo(0u))>> m) proves (contains(m,0u) == contains(m,0u));
CPP
refuse later "law 'later' is not proven" <<'CPP'
type Below(unsigned x) = unsigned where (self < x);
verified pure unsigned check(unsigned x) expects (x > 0u) ensures (result == x) { return x; }
law later(unsigned n, @Seq<Below<check(n)>> s) expects (n > 0u) proves (size(s) == size(s));
CPP
refuse false_result "does not satisfy its contract" <<'CPP'
type Below(unsigned x) = unsigned where (self < x);
verified unsigned within(unsigned n) expects (n > 0u) ensures (result < n) { return n-1u; }
verified pure unsigned check(unsigned n) expects (n > 0u) ensures (result == n) { return n; }
verified auto read(const unsigned n) -> Below<check(n)> expects(n > 0u) { return within(n); }
verified unsigned wrong(unsigned n) expects(n > 0u) ensures(result == n) { return read(n); }
CPP
refuse no_domain "call-site precondition" <<'CPP'
type Below(unsigned x) = unsigned where (self < x);
verified unsigned within(unsigned n) expects (n > 0u) ensures (result < n) { return n-1u; }
verified pure unsigned check(unsigned n) expects (n > 0u) ensures (result == n) { return n; }
verified auto read(const unsigned n) -> Below<check(n)> expects(n > 0u) { return within(n); }
verified unsigned wrong(unsigned n) ensures(result < n) { return read(n); }
CPP

# SPEC: SPECEXPR-006, PURE-008, FORALL-001, DEP-009, CXXTYPE-015
# A loop is used only via its established result. The application binder
# must precede all quantified variables and their collection indices.
cat > counter.hpp <<'CPP'
type Below(unsigned n) = unsigned where (self < n);
verified pure unsigned count(unsigned n) expects (n > 0u) ensures (result == n) {
    unsigned i=0u;
    while (i<n) invariant(i<=n) decreases(n-i) {++i;}
    return i;
}
CPP
cat > characterized.cpp <<'CPP'
#include "counter.hpp"
verified auto forward(const unsigned n) -> Below<n> expects (n > 0u) { return count(n)-1u; }
verified unsigned based(unsigned n) expects(n > 0u)
    ensures (result == count(n) && (forall (@Seq<Below<result>> s) { size(s)>0 ==> at(s,0)<n })) {return count(n);}
verified unsigned bounded(unsigned n) expects (n > 0u)
    ensures (forall (@Seq<Below<count(n)>> s) { size(s) > 0 ==> at(s,0)<n }) {return n;}
verified unsigned positive(unsigned n) expects (n > 0u)
    ensures (forall (@Seq<Below<count(count(n))>> s) { size(s) > 0 ==> at(s,0)<n }) {return n;}
verified unsigned both(unsigned n) expects (n > 0u)
    ensures (result == count(n) && (forall (@Seq<Below<count(n)>> s) { size(s) > 0 ==> at(s,0)<n })) {return count(n);}
verified unsigned lazy(unsigned n)
    ensures (forall (@Seq<Below<(n > 0u ? count(n) : 1u)>> s) { size(s)==size(s) }) {return n;}
verified unsigned requires_old(unsigned n)
    expects (n > 0u)
    ensures ((count(n) == n) && (forall (unsigned k, @Seq<Below<k>> s) { size(s) > 0 ==> at(s,0)<k })) {return n;}
verified pure unsigned total(unsigned n) ensures (result == n) {
    unsigned i=0u;
    while (i<n) invariant(i<=n) decreases(n-i) {++i;}
    return i;
}
verified unsigned plain(unsigned n) ensures (forall (@Seq<Below<total(n)>> s) {size(s)>0 ==> at(s,0)<n}) {return n;}
int main() {
    return forward(4u) != 3u || based(3u) != 3u || bounded(8u) != 8u ||
           positive(4u) != 4u || both(9u) != 9u || lazy(0u) != 0u ||
           requires_old(2u) != 2u || plain(3u) != 3u;
}
CPP
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" characterized.cpp --cppl-trust-report --cppl-emit-projection=counter.ii -o checked > report
    grep -Eq '^Function contracts proven: +10$' report
    grep -Eq '^Loop measures proven: +2$' report
    grep -Eq '^Unresolved obligations: +0$' report
    ./checked
    "$CLANG" "-std=$standard" -x c++-cpp-output counter.ii -o counted
    ./counted
done
refuse captured "does not satisfy its contract" <<'CPP'
#include "counter.hpp"
verified unsigned independent(unsigned n) expects (n > 0u)
    ensures (result == count(n) && (forall (unsigned k) { k == n })) { return count(n); }
CPP
grep -Fq 'counterexample: the goal is false' captured.log
refuse missing_input "does not satisfy its contract" <<'CPP'
#include "counter.hpp"
verified unsigned missing(unsigned n)
    ensures (forall (@Seq<Below<count(n)>> s) { size(s) == size(s) }) { return n; }
CPP
refuse local_input 'fixed clause arguments' <<'CPP'
#include "counter.hpp"
verified unsigned later(unsigned n)
    ensures (forall (unsigned k, @Seq<Below<count(k)>> s) { size(s) == size(s) }) { return n; }
CPP
refuse wrong_bound 'does not satisfy its contract' <<'CPP'
#include "counter.hpp"
verified unsigned wrong(unsigned n) expects (n > 0u)
    ensures (forall (@Seq<Below<count(n)>> s) { size(s)>0 ==> at(s,0) < n - 1u }) { return n; }
CPP
refuse dropped 'does not satisfy its contract' <<'CPP'
#include "counter.hpp"
verified unsigned discard(unsigned n)
    ensures (forall (@Seq<Below<count(n)>> s) { true }) { return n; }
CPP
refuse caller_domain "call-site precondition for 'wrong -> needed' is not proven" <<'CPP'
#include "counter.hpp"
verified unsigned needed(unsigned n)
    expects (forall (@Seq<Below<count(n)>> s) { size(s) == size(s) })
    ensures (result == n) { return n; }
verified unsigned ok(unsigned n) expects (n > 0u) ensures(result == n) {return needed(n);}
verified unsigned wrong() ensures(result==0u){return needed(0u);}
CPP
# The body selects one value, but its contract permits both.
refuse weak_result "does not satisfy its contract" <<'CPP'
type Below(unsigned x) = unsigned where (self < x);
verified pure unsigned possible(unsigned n)
    ensures(result == 1u || result == 2u) {
    unsigned answer = 1u;
    if (n > 0u) answer = 2u;
    return answer;
}
verified unsigned too_strong() ensures (forall (@Seq<Below<possible(0u)>> s) {size(s)>0 ==> at(s,0)<1u}) {return 1u;}
CPP

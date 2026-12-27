#!/usr/bin/env bash
# SPEC: REFINE-015 REFINE-066 REFINE-067 DEP-002 DEP-009 ERASE-019
set -euo pipefail
cppl=$1
mkdir -p "$3"
cd "$(mktemp -d "$3/defaults.XXXXXXXX")"
refuse() {
    local name=$1 reason=$2 standard
    cat > "$name.cpp"
    for standard in c++17 c++20 c++23 c++26; do
        if "$cppl" "-std=$standard" -fsyntax-only "$name.cpp" --cppl-trust-report \
            --cppl-emit-evidence="$name.ev" --cppl-emit-projection="$name.ii" > "$name.log" 2>&1; then
            echo "$name accepted in $standard" >&2
            exit 1
        fi
        grep -Fq "$reason" "$name.log" || { cat "$name.log" >&2; exit 1; }
        test ! -e "$name.ev"
        test ! -e "$name.ii"
        if grep -Eq 'PROVEN|C\+\+L Trust Report|\[internal\]' "$name.log"; then exit 1; fi
    done
}
refuse wrong "law 'wrong' is not proven" <<'CPP'
type Low(unsigned k = 5u) = unsigned where (self < k);
law wrong(Low<> i) proves (i < 4u);
CPP
refuse explicit_override "law 'wrong' is not proven" <<'CPP'
type Low(unsigned k = 5u) = unsigned where (self < k);
law wrong(Low<9u> i) proves (i < 5u);
CPP
refuse missing 'too few template arguments' <<'CPP'
type Low(unsigned k) = unsigned where (self < k);
law wrong(Low<> i) proves (i < 5u);
CPP
refuse rebound "law 'wrong' is not proven" <<'CPP'
type Window(unsigned n = 3u, unsigned k = n + 4u, unsigned v = k + n) = unsigned where (self < v);
law wrong(Window<9u> i) proves (i < 10u);
CPP
refuse truncated "law 'wrong' is not proven" <<'CPP'
type Large(unsigned long long k = 18446744073709551615ULL) = unsigned long long where (self == k);
law wrong(Large<> i) proves (i == 4294967295ULL);
CPP
refuse narrow 'narrowed' <<'CPP'
type Low(unsigned char k = 256) = unsigned where (self < k);
law wrong(Low<> i) proves (i < 5u);
CPP
refuse ordinary ERASE-019 <<'CPP'
type Low(unsigned k = 5u) = unsigned where (self < k);
namespace nested {
template<unsigned k = 5u> using Low = unsigned;
law plain(Low<> i) proves (i == i);
}
CPP
refuse instantiate ERASE-019 <<'CPP'
template<unsigned N> struct Value { static constexpr unsigned get() { return N; } };
type Low(unsigned n, unsigned k = Value<n>::get()) = unsigned where (self < k);
law hidden(Low<5u> i) proves (i < 5u);
CPP
refuse unselected ERASE-019 <<'CPP'
template<unsigned N> constexpr unsigned get() { return N; }
type Low(unsigned n, unsigned k = true ? 5u : get<n>()) = unsigned where (self < k);
law hidden(Low<3u> i) proves (i < 5u);
CPP
refuse overloaded ERASE-019 <<'CPP'
enum class Count : unsigned { four = 4 };
constexpr unsigned operator+(Count, unsigned) { return 7u; }
type Low(Count n, unsigned k = n + 1u) = unsigned where (self < k);
law hidden(Low<Count::four> i) proves (i < 7u);
CPP

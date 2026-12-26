#!/usr/bin/env bash
set -euo pipefail
CPPL="$1"
CLANG="$4"
RECHECK="$5"
mkdir -p "$3"
cd "$(mktemp -d "$3/exports.XXXXXX")"

# SPEC: CLASS-016, CLASS-017, MODULE-002, ERASE-019. Run the same queries
# against exports of this unit and of a module compiled by Clang alone.
cat > choices.cpp <<'CPP'
export module choices;
export enum class E : unsigned { zero, one };
export constexpr bool operator==(E, E) { return true; }
export template<class B> struct Loud : B { unsigned kind() const override { return 50u; } };
CPP
cat > comparison.cpp <<'CPP'
#ifndef IMPORTED
module;
#endif
#include <utility>
#ifdef IMPORTED
import choices;
#else
export module comparison;
export {
    enum class E : unsigned { zero, one };
    constexpr bool operator==(E, E) { return true; }
}
#endif
verified bool equal(const std::pair<E, E>& x, const std::pair<E, E>& y)
    ensures (result == (static_cast<unsigned>(x.first) == static_cast<unsigned>(y.first) &&
                        static_cast<unsigned>(x.second) == static_cast<unsigned>(y.second))) { return x == y; }
CPP
cat > dispatch.cpp <<'CPP'
#ifdef IMPORTED
import choices;
#else
export module dispatch;
export template<class B> struct Loud : B { unsigned kind() const override { return 50u; } };
#endif
namespace {
struct Base {
    verified virtual unsigned kind() const ensures (result <= 5u) { return 1u; }
    virtual ~Base() = default;
};
}
verified unsigned read_kind(const Base& b) ensures (result <= 5u) { return b.kind(); }
unsigned run() { return read_kind(Loud<Base>{}); }
CPP
cat > specialization.cpp <<'CPP'
export module specialization;
template<class T> struct Box { T value; };
template<class T> struct Width { static constexpr unsigned value = 1u; };
export verified unsigned before() ensures (result == 1u) { ghost unsigned w = Width<Box<int>>::value; return 1u; }
template<class T> struct Width<Box<T>> { static constexpr unsigned value = 5u; };
export verified unsigned after() ensures (result == 1u) { return Width<Box<int>>::value; }
CPP
cat > override.cpp <<'CPP'
export module overriding;
export struct Base { verified virtual unsigned kind() const ensures (result == 1u) { return 1u; } };
export struct Other : Base { unsigned kind() const override { return 2u; } };
CPP
cat > ordinary.cpp <<'CPP'
module;
#include <utility>
export module ordinary;
export enum class E : unsigned { zero, one };
export verified bool equal(const std::pair<E, E>& x, const std::pair<E, E>& y)
    ensures (result == (static_cast<unsigned>(x.first) == static_cast<unsigned>(y.first) &&
                        static_cast<unsigned>(x.second) == static_cast<unsigned>(y.second))) { return x == y; }
CPP

refuse() {
    local name="$1" reason="$2" status=0
    shift 2
    "$CPPL" "${flags[@]}" "$@" -c "$name.cpp" -o "$name.o" --cppl-emit-trust-report="$name.json" \
        > "$name.log" 2>&1 || status=$?
    if [[ "$status" != 1 || -e "$name.o" || -e "$name.json" ]] || ! grep -Fq "$reason" "$name.log"; then
        cat "$name.log" >&2
        echo "wrong module outcome for $name in $standard" >&2
        exit 1
    fi
}

for standard in c++20 c++23 c++26; do
    flags=("-std=$standard" -fprebuilt-module-path=.)
    "$CLANG" "-std=$standard" -x c++-module choices.cpp --precompile -o choices.pcm
    refuse comparison "a component of type"
    refuse comparison "a component of type" -DIMPORTED
    refuse dispatch "a specialization of it may override"
    refuse dispatch "cannot enumerate all module exports" -DIMPORTED
    refuse specialization "proof-only text may instantiate"
    refuse override "overrides verified function 'Base::kind' and is not verified"
    "$CPPL" "${flags[@]}" -c ordinary.cpp -o ordinary.o --cppl-emit-evidence=ordinary.ev \
        --cppl-trust-report > ordinary.report
    grep -Eq '^Unresolved obligations: +0$' ordinary.report
    "$RECHECK" ordinary.ev > ordinary.replay
    grep -Eq ' 0 trusted, 0 rejected of [1-9][0-9]* obligations' ordinary.replay
done

#!/usr/bin/env bash
# The productions of docs/GRAMMAR.md written as whole programs. Each accepted
# program compiles in every target standard, its evidence rechecks with every
# obligation proven, and it runs. Each refused spelling fails with its own
# diagnostic at the position of the construct, never with a C++ parse error
# that stands in for the rule.
# SPEC: REFINE-016, DEP-006, DEP-007, FORALL-003
set -euo pipefail

CPPL="$1"
WORK="$3"
RECHECK="$5"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/grammar.XXXXXX")
cd "$run"

fail() {
    echo "$1" >&2
    if [ -n "${2:-}" ]; then cat "$2" >&2; fi
    exit 1
}

# accept NAME COUNT: NAME.cpp compiles and links in each standard, every one of
# its COUNT obligations is proven assumption-free and the program exits 0.
accept() {
    local name=$1 count=$2 std
    for std in c++17 c++20 c++23; do
        "$CPPL" -std="$std" "$name.cpp" -o "$name.$std" --cppl-emit-evidence="$name.$std.ev" \
            > "$name.$std.log" 2>&1 || fail "$name was refused in $std" "$name.$std.log"
        "$RECHECK" "$name.$std.ev" > "$name.$std.report" 2>&1 || fail "$name did not recheck in $std" "$name.$std.report"
        grep -Fq "$count proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of $count obligations" \
            "$name.$std.report" || fail "$name: not $count proven obligations in $std" "$name.$std.report"
        "./$name.$std" || fail "$name did not run in $std"
    done
}

# refuse NAME POSITION MESSAGE: NAME.cpp is refused in each standard, without
# an object, with MESSAGE reported at NAME.cpp:POSITION.
refuse() {
    local name=$1 position=$2 message=$3 std
    for std in c++17 c++20 c++23; do
        if "$CPPL" -std="$std" -c "$name.cpp" -o "$name.$std.o" > "$name.$std.log" 2>&1; then
            fail "$name was accepted in $std" "$name.$std.log"
        fi
        test ! -e "$name.$std.o" || fail "$name left an object in $std"
        grep -F "$name.cpp:$position: error" "$name.$std.log" | grep -Fq "$message" ||
            fail "$name: expected '$message' at $position in $std" "$name.$std.log"
    done
}

# GRAMMAR 16 and 28, DEP-006: an index family whose index and carrier are
# spelled through a qualified type is symbolic over an earlier quantifier
# binder, a Law parameter and a by-value parameter of a verified function.
cat > qualified_index.cpp <<'CPP'
#include <cstddef>
type Index(std::size_t n) = std::size_t where (self < n);
law quantified(unsigned x) proves (forall (std::size_t n, Index<n> i) { i < n });
law nested(unsigned x) proves (forall (std::size_t n) { forall (Index<n> i) { i < n } });
law parameter(std::size_t n, Index<n> i) proves (i < n);
verified std::size_t within(const std::size_t n, const Index<n> i)
    ensures (result < n)
{
    return i;
}
int main() { return within(4u, 3u) == 3u ? 0 : 1; }
CPP
accept qualified_index 4

# The membership a symbolic index gives is exactly the predicate, never more.
cat > qualified_index_wrong.cpp <<'CPP'
#include <cstddef>
type Index(std::size_t n) = std::size_t where (self < n);
law wrong(std::size_t n) proves (forall (Index<n> i) { i + 1u < n });
CPP
refuse qualified_index_wrong 3:5 "law 'wrong' is not proven"

# A carrier that does name an index differs per index (REFINE-016, DEP-007).
# The refusal names the index where the base type uses it, however many other
# names the base shares with the index declarations, and whether the family is
# applied at a constant or at a symbolic index.
cat > dependent_carrier.cpp <<'CPP'
#include <array>
#include <cstddef>
type Row(std::size_t n) = std::array<int, n> where (true);
law rows(std::size_t n) proves (forall (Row<n> r) { true });
CPP
refuse dependent_carrier 3:43 "refinement type 'Row': its base type names the index 'n'"
cat > dependent_carrier_constant.cpp <<'CPP'
#include <cstddef>
template <std::size_t k> struct Cells { std::size_t size = k; };
type Grid(std::size_t rows, std::size_t columns) = Cells<rows * columns> where (self.size == rows * columns);
law cells(Grid<2, 3> g) proves (g.size == 6u);
CPP
refuse dependent_carrier_constant 3:58 "refinement type 'Grid': its base type names the index 'rows'"

# GRAMMAR 3.1: a mathematical type closes its arguments before a defining
# `=` however tightly it is written, so `@Fin<n>= i` is `@Fin<n> = i`.
cat > closing_angle.cpp <<'CPP'
@def pick(@N n, @Fin<n> i) : @Fin<n>= i;
law picked(@N n, @Fin<n> i) proves(value(pick(n, i)) == value(i));
int main() { return 0; }
CPP
accept closing_angle 1

# GRAMMAR 3.1, FORALL-003: the legacy arrows stay accepted in a clause that
# writes no canonical arrow. A Law's parameters, premises and conclusion are
# separate clauses, so a legacy premise may stand beside a canonical
# conclusion.
cat > legacy_arrows.cpp <<'CPP'
law imply(@Prop P) proves(P -> P);
law same(@Prop P, @Prop Q) proves((P <-> Q) -> (Q <-> P));
law apart(@Prop P, @Prop Q) expects(P -> Q, P) proves(Q ==> Q);
int main() { return 0; }
CPP
accept legacy_arrows 3
cat > legacy_equivalence_wrong.cpp <<'CPP'
law apart(@Prop P, @Prop Q) proves(P <-> Q);
CPP
refuse legacy_equivalence_wrong 1:5 "mathematical declaration 'apart': typed Law is not proven"

#!/usr/bin/env bash
# SPEC: SCHEMA-076 SCHEMA-085 SCHEMA-070 SCHEMA-094 CXXTYPE-015 CXXTYPE-016
# The sequence Laws of <cppl/sequence_algebra.hpp>: sizes of concat, update,
# reverse and transform, reads of update and transform under their bounds,
# update twice and at its own read, reverse is an involution (a written body
# supplies the index arithmetic), and transform distributes over concat,
# reverse and update. Everything is proven for every element type, rechecked
# and erased; clients invoke the Laws by name.
set -euo pipefail
cppl=$1
clang=$4
recheck=$5
root=$(cd "$(dirname "$0")/../.." && pwd)
header=$root/stdlib/include/cppl/sequence_algebra.hpp
mkdir -p "$3"
cd "$(mktemp -d "$3/sequences.XXXXXXXX")"

laws=$(grep -c '^law ' "$header")
[[ $laws -ge 15 ]]

printf '#include <cppl/sequence_algebra.hpp>\n' > header.cpp
"$cppl" -std=c++20 -fsyntax-only -I"$root/stdlib/include" header.cpp --cppl-emit-evidence=header.ev \
    --cppl-emit-projection=header.ii --cppl-trust-report > header.report
grep -Eq '^Laws trusted: +0$' header.report
"$recheck" header.ev > header.log
total=$(grep -Eo '^Laws proven: +[0-9]+' header.report | grep -Eo '[0-9]+$')
[[ $total -gt $laws ]]
grep -Fq "$total proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of $total obligations," header.log
for name in concat_size update_size reverse_size transform_size concat_size_associative update_read_same \
            update_read_other update_twice update_own_read reverse_involutive transform_read transform_concat \
            transform_reverse transform_update transform_all; do
    grep -Fq "law proposition $((${#name})):$name " header.ev
done
if grep -Eq '@Type|@Fn|@Seq|@Prop|law |lambda' header.ii; then exit 1; fi

# Clients reach the involution by invocation, or state it themselves (below).
cat > client.cpp <<'CPP'
#include <cppl/sequence_algebra.hpp>
law client_reverse_twice(@Type T, @Seq<T> s)
    proves (reverse(reverse(s)) == s)
{
    exact reverse_involutive(T, s);
}
law client_reverse_named(@Type A, @Type B, @Seq<A> s, @Fn<A, B> f, @Seq<B> m)
    expects (h : m == transform(s, f))
    proves (reverse(reverse(m)) == m)
{
    exact reverse_involutive(B, m);
}
int main() { return 7; }
CPP
"$cppl" -std=c++20 -I"$root/stdlib/include" client.cpp -o client --cppl-emit-evidence=client.ev \
    --cppl-emit-projection=client.ii --cppl-trust-report > client.report
grep -Eq '^Laws trusted: +0$' client.report
"$recheck" client.ev > client.log
for name in client_reverse_twice client_reverse_named; do
    grep -Fq "law proposition $((${#name})):$name " client.ev
done
proven=$(grep -Eo '^Laws proven: +[0-9]+' client.report | grep -Eo '[0-9]+$')
[[ $proven -eq $((total + 2)) ]]
grep -Fq "$proven proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected" client.log
status=0
./client || status=$?
test "$status" = 7
if grep -Eq '@Type|@Fn|@Seq|law |lambda' client.ii; then exit 1; fi
"$clang" -std=c++20 -x c++-cpp-output client.ii -o native
status=0
./native || status=$?
test "$status" = 7

refuse() {
    local name=$1 reason=$2
    if "$cppl" -std=c++20 -fsyntax-only -I"$root/stdlib/include" "$name.cpp" --cppl-emit-evidence="$name.ev" \
        > "$name.out" 2> "$name.err"; then
        exit 1
    fi
    grep -Fq "$reason" "$name.err"
    test ! -s "$name.ev"
}

# SCHEMA-094. The congruent scalar reading compares two reads of one sequence
# by their indices, so the involution holds without its written index
# arithmetic too, in the header and in a client that does not invoke the Law:
# each adds one certificate of that reading. An odd number of reversals is no
# identity.
congruent() {
    { grep -Eo '\(numeric [23] ' "$1" || true; } | wc -l
}
awk '$0 == "    proves (reverse(reverse(s)) == s)" {print $0 ";"; skip=4; next} skip {skip--; next} {print}' \
    "$header" > bare.hpp
if cmp -s "$header" bare.hpp; then exit 1; fi
if grep -Fq 'natSub' bare.hpp; then exit 1; fi
printf '#include "bare.hpp"\n' > bare.cpp
cat > unwritten.cpp <<'CPP'
#include <cppl/sequence_algebra.hpp>
law unwritten(@Type T, @Seq<T> s) proves (reverse(reverse(s)) == s);
CPP
for name in bare unwritten; do
    "$cppl" -std=c++20 -fsyntax-only -I"$root/stdlib/include" $name.cpp --cppl-emit-evidence=$name.ev \
        --cppl-trust-report > $name.report
    grep -Eq '^Laws trusted: +0$' $name.report
    "$recheck" $name.ev > $name.log
    grep -Fq ' 0 trusted, 0 rejected' $name.log
    [[ $(congruent $name.ev) -eq $(($(congruent header.ev) + 1)) ]]
done
cat > once.cpp <<'CPP'
#include <cppl/sequence_algebra.hpp>
law once(@Type T, @Seq<T> s) proves (reverse(s) == s);
CPP
refuse once "mathematical declaration 'once': typed Law is not proven"
cat > thrice.cpp <<'CPP'
#include <cppl/sequence_algebra.hpp>
law thrice(@Type T, @Seq<T> s) proves (reverse(reverse(reverse(s))) == s);
CPP
refuse thrice "mathematical declaration 'thrice': typed Law is not proven"

# Damaged statements: transform loses the reversal, a second update keeps the
# first value, a read of another index forgets that the indices differ.
sed 's/^    proves (transform(reverse(s), f) == reverse(transform(s, f)));$/    proves (transform(reverse(s), f) == transform(s, f));/' \
    "$header" > unreversed.hpp
if cmp -s "$header" unreversed.hpp; then exit 1; fi
printf '#include "unreversed.hpp"\n' > unreversed.cpp
refuse unreversed "mathematical declaration 'transform_reverse': typed Law is not proven"
sed 's/^    proves (update(update(s, i, v), i, w) == update(s, i, w));$/    proves (update(update(s, i, v), i, w) == update(s, i, v));/' \
    "$header" > first.hpp
if cmp -s "$header" first.hpp; then exit 1; fi
printf '#include "first.hpp"\n' > first.cpp
refuse first "mathematical declaration 'update_twice': typed Law is not proven"
sed 's/^    expects (h : j < size(s), d : i != j)$/    expects (h : j < size(s))/' "$header" > same.hpp
if cmp -s "$header" same.hpp; then exit 1; fi
printf '#include "same.hpp"\n' > same.cpp
refuse same "mathematical declaration 'update_read_other': typed Law is not proven"

# A read of a construction owes its bound.
cat > unbounded.cpp <<'CPP'
#include <cppl/sequence_algebra.hpp>
law unbounded(@Type A, @Type B, @Seq<A> s, @Fn<A, B> f, @N i) proves (transform(s, f)[i] == f(s[i]));
CPP
refuse unbounded "SCHEMA-085"

# SCHEMA-094. The identity and the inverse of transform under a pointwise
# premise need the instance of that premise at a read, which only the
# congruent scalar reading takes: each Law adds a certificate of that
# reading. The premise of another function gives no instance.
cat > pointwise.cpp <<'CPP'
#include <cppl/sequence_algebra.hpp>
law transform_identity(@Type A, @Seq<A> s, @Fn<A, A> f)
    expects (e : forall(A x){f(x) == x})
    proves (transform(s, f) == s);
law transform_inverse(@Type A, @Type B, @Seq<A> s, @Fn<A, B> f, @Fn<B, A> g)
    expects (e : forall(A x){g(f(x)) == x})
    proves (transform(transform(s, f), g) == s);
CPP
"$cppl" -std=c++20 -fsyntax-only -I"$root/stdlib/include" pointwise.cpp --cppl-emit-evidence=pointwise.ev \
    --cppl-trust-report > pointwise.report
grep -Eq '^Laws trusted: +0$' pointwise.report
"$recheck" pointwise.ev > pointwise.log
grep -Fq ' 0 trusted, 0 rejected' pointwise.log
for name in transform_identity transform_inverse; do
    grep -Fq "law proposition $((${#name})):$name " pointwise.ev
done
[[ $(congruent pointwise.ev) -ge $(($(congruent header.ev) + 2)) ]]
cat > other.cpp <<'CPP'
#include <cppl/sequence_algebra.hpp>
law transform_other(@Type A, @Seq<A> s, @Fn<A, A> f, @Fn<A, A> g)
    expects (e : forall(A x){g(x) == x})
    proves (transform(s, f) == s);
CPP
refuse other "mathematical declaration 'transform_other': typed Law is not proven"

# Altered evidence: a lemma reference is redirected to another Law of the
# same width, so only the dependency check can refuse it.
awk '!edited {edited=sub(/\(lemma 9 /,"(lemma 1 ")} {print}' header.ev > edited.ev
if cmp -s header.ev edited.ev; then exit 1; fi
status=0
"$recheck" edited.ev > edited.log 2>&1 || status=$?
test "$status" != 0
grep -Fq 'typed Law dependency identity mismatch' edited.log
echo "sequences: $laws Laws, $total obligations rechecked without assumptions"

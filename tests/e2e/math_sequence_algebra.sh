#!/usr/bin/env bash
# SPEC: SCHEMA-076 SCHEMA-085 SCHEMA-070 SCHEMA-094 CXXTYPE-015 CXXTYPE-016 COLLTERM-004 COLLTERM-005
# Check the sequence Laws at an arbitrary element type. Recheck their
# evidence and erase the proofs. Clients invoke the Laws by name.
set -euo pipefail
cppl=$1
clang=$4
recheck=$5
root=$(cd "$(dirname "$0")/../.." && pwd)
header=$root/stdlib/include/cppl/sequence_algebra.hpp
mkdir -p "$3"
cd "$(mktemp -d "$3/sequences.XXXXXXXX")"

laws=$(grep -c '^law ' "$header")
[[ $laws -ge 28 ]]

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
            transform_reverse transform_update transform_all concat_associative concat_empty_left concat_empty_right \
            concat_read_left concat_read_right reverse_concat reverse_read transform_compose slice_all slice_empty \
            slice_concat_prefix slice_read slice_length; do
    grep -Fq "law proposition $((${#name})):$name " header.ev
done
if grep -Eq '@Type|@Fn|@Seq|@Prop|law |lambda' header.ii; then exit 1; fi

# Specialize the Laws, including composition with a repeated function.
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
law client_concat(@Type T, @Seq<T> a, @Seq<T> b, @Seq<T> c)
    proves (concat(concat(a, b), c) == concat(a, concat(b, c)))
{
    exact concat_associative(T, a, b, c);
}
law client_reverse_concat(@Type T, @Seq<T> a, @Seq<T> b)
    proves (reverse(concat(a, b)) == concat(reverse(b), reverse(a)))
{
    exact reverse_concat(T, a, b);
}
law client_first_segment(@Type T, @Seq<T> a, @Seq<T> b, @Seq<T> c)
    proves (concat(concat(reverse(a), b), c) == concat(reverse(a), concat(b, c)))
{
    exact concat_associative(T, reverse(a), b, c);
}
law client_middle_segment(@Type T, @Seq<T> a, @Seq<T> b, @Seq<T> c, @N i, T v)
    proves (concat(concat(a, update(b, i, v)), c) == concat(a, concat(update(b, i, v), c)))
{
    exact concat_associative(T, a, update(b, i, v), c);
}
law client_last_segment(@Type T, @Seq<T> a, @Seq<T> b, @Seq<T> c)
    proves (concat(concat(a, b), reverse(c)) == concat(a, concat(b, reverse(c))))
{
    exact concat_associative(T, a, b, reverse(c));
}
law client_mirrored_write(@Type T, @Seq<T> a, @Seq<T> b, @Seq<T> c, @N i, T v)
    proves (concat(concat(reverse(update(a, i, v)), b), c) ==
            concat(reverse(update(a, i, v)), concat(b, c)))
{
    exact concat_associative(T, reverse(update(a, i, v)), b, c);
}
law client_write_mirrored(@Type T, @Seq<T> a, @Seq<T> b, @Seq<T> c, @N i, T v)
    proves (concat(concat(a, update(reverse(b), i, v)), c) ==
            concat(a, concat(update(reverse(b), i, v), c)))
{
    exact concat_associative(T, a, update(reverse(b), i, v), c);
}
law client_mapped_segment(@Type T, @Seq<T> a, @Seq<T> b, @Seq<T> c, @Fn<T, T> f, @N i, T v)
    proves (concat(concat(a, b), transform(update(c, i, v), f)) ==
            concat(a, concat(b, transform(update(c, i, v), f))))
{
    exact concat_associative(T, a, b, transform(update(c, i, v), f));
}
law client_slice(@Type T, @Seq<T> a, @N lo, @N hi)
    expects (l : lo <= hi, u : hi <= size(a))
    proves (lo + size(slice(a, lo, hi)) == hi)
{
    exact slice_length(T, a, lo, hi);
}
law client_composition(@Type T, @Seq<T> s, @Fn<T, T> f, @Fn<T, T> g)
    expects (p : forall(T x){f(f(x)) == g(x)})
    proves (transform(transform(s, f), f) == transform(s, g))
{
    exact transform_compose(T, T, T, s, f, f, g);
}
int main() { return 7; }
CPP
"$cppl" -std=c++20 -I"$root/stdlib/include" client.cpp -o client --cppl-emit-evidence=client.ev \
    --cppl-emit-projection=client.ii --cppl-trust-report > client.report
grep -Eq '^Laws trusted: +0$' client.report
"$recheck" client.ev > client.log
for name in client_reverse_twice client_reverse_named client_concat client_reverse_concat client_slice client_composition \
    client_first_segment client_middle_segment client_last_segment client_mirrored_write client_write_mirrored \
    client_mapped_segment; do
    grep -Fq "law proposition $((${#name})):$name " client.ev
done
proven=$(grep -Eo '^Laws proven: +[0-9]+' client.report | grep -Eo '[0-9]+$')
[[ $proven -eq $((total + 12)) ]]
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

# SCHEMA-067. Even when the requested equality is true, the supplied
# specialization must state that exact equality at the same arguments.
sed 's/exact concat_associative(T, reverse(a), b, c)/exact concat_associative(T, a, b, c)/' client.cpp > unmirrored.cpp
refuse unmirrored "instantiated result differs from the requested goal"
sed 's/exact concat_associative(T, a, update(b, i, v), c)/exact concat_associative(T, a, update(b, i + @N(1), v), c)/' \
    client.cpp > other_index.cpp
refuse other_index "instantiated result differs from the requested goal"
sed 's/exact concat_associative(T, reverse(update(a, i, v)), b, c)/exact concat_associative(T, update(reverse(a), i, v), b, c)/' \
    client.cpp > other_order.cpp
refuse other_order "instantiated result differs from the requested goal"
sed 's/exact concat_associative(T, a, b, transform(update(c, i, v), f))/exact concat_associative(T, a, b, transform(update(b, i, v), f))/' \
    client.cpp > other_source.cpp
refuse other_source "instantiated result differs from the requested goal"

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

cat > wrong_order.cpp <<'CPP'
#include <cppl/sequence_algebra.hpp>
law wrong_order(@Type T, @Seq<T> s, @Seq<T> t)
    proves (reverse(concat(s, t)) == concat(reverse(s), reverse(t)));
CPP
refuse wrong_order "mathematical declaration 'wrong_order': typed Law is not proven"
cat > wrong_slice.cpp <<'CPP'
#include <cppl/sequence_algebra.hpp>
law wrong_slice(@Type T, @Seq<T> s, @N b, @N e)
    expects (h : b <= e, g : e <= size(s))
    proves (size(slice(s, b, e)) == e);
CPP
refuse wrong_slice "error [kernel-rejection]: law 'wrong_slice' is not proven"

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

# Change the relative order of two segments and the offset of a read.
sed 's/== concat(s, concat(t, u)))/== concat(s, concat(u, t)))/' "$header" > reordered.hpp
if cmp -s "$header" reordered.hpp; then exit 1; fi
printf '#include "reordered.hpp"\n' > reordered.cpp
refuse reordered "mathematical declaration 'concat_associative': typed Law is not proven"
sed 's/r : b + i < size(s)/r : i < size(s)/; s/== s\[b + i\]/== s[i]/' "$header" > offset.hpp
if cmp -s "$header" offset.hpp; then exit 1; fi
printf '#include "offset.hpp"\n' > offset.cpp
refuse offset "mathematical declaration 'slice_read': typed Law is not proven"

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

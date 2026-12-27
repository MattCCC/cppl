#!/usr/bin/env bash
# SPEC: REFINE-015 REFINE-016 REFINE-066 REFINE-067 DEP-002 DEP-009 ERASE-019 ABI-004
set -euo pipefail
cppl=$1
clang=$4
recheck=$5
mkdir -p "$3"
cd "$(mktemp -d "$3/defaults.XXXXXXXX")"

# Keep the path and declaration locations identical. The only difference
# is how proof text supplies indices.
cat > omitted <<'CPP'
type Low(unsigned k = 5u) = unsigned where (self < k);
type Flag(bool k = true) = bool where (self == k);
type Range(int lo = -3, int hi = 2 + 3) = int where (lo <= self && self < hi);
type Limit(unsigned n, unsigned k = n + 1u) = unsigned where (self < k);
type Cap(unsigned n = static_cast<unsigned>(true ? 9 : 3)) = unsigned where (self < n);
type Byte(unsigned char k = 255) = unsigned char where (self < k);
type Large(unsigned long long k = 18446744073709551615ULL) = unsigned long long where (self == k);
type Letter(char k = 'q') = char where (self == k);
type Level(signed char k = -128) = int where (self >= k);
type Window(unsigned n = 3u, unsigned k = n + 4u, unsigned v = k + n) = unsigned where (self < v);
namespace other {
type Low(unsigned k = 8u) = unsigned where (self < k);
}
law below(Low<> i) proves (i < 5u);
law enabled(Flag<> i) proves (i);
law bounds(Range<> i) proves (-3 <= i && i < 5);
law trailing(unsigned n, Limit<7u> i) proves (i < 8u);
law converted(Cap<> i) proves (i < 9u);
law qualified(other::Low<> i) proves (i < 8u);
law quantified() proves (forall(Low<> i){i < 5u});
law byte(Byte<> i) proves (i < 255);
law large(Large<> i) proves (i == 18446744073709551615ULL);
law letter(Letter<> i) proves (i == 'q');
law level(Level<> i) proves (i >= -128);
law window(Window<> i) proves (i < 10u);
law replaced(Window<9u> i) proves (i < 22u);
verified unsigned keep(Low<> i) ensures (result < 5u) { return i; }
static_assert(__is_same(Low<>, unsigned));
int main() { unsigned (*p)(unsigned) = keep; return p(4u) == 4u ? 0 : 1; }
CPP
sed "/^law / {
    s/other::Low<>/other::Low<8u>/g
    s/Low<>/Low<5u>/g
    s/Flag<>/Flag<true>/g
    s/Range<>/Range<-3,5>/g
    s/Limit<7u>/Limit<7u, 8u>/g
    s/Cap<>/Cap<9u>/g
    s/Byte<>/Byte<255>/g
    s/Large<>/Large<18446744073709551615ULL>/g
    s/Letter<>/Letter<'q'>/g
    s/Level<>/Level<-128>/g
    s/Window<>/Window<3u, 7u, 10u>/g
    s/Window<9u>/Window<9u, 13u, 22u>/g
}" omitted > explicit
if cmp -s omitted explicit; then exit 1; fi
for standard in c++17 c++20 c++23 c++26; do
    for form in omitted explicit; do
        cp "$form" program.cpp
        "$cppl" "-std=$standard" program.cpp -o program --cppl-trust-report \
            --cppl-emit-evidence="$form.ev" --cppl-emit-projection="$form.ii" > report
        grep -Eq '^Laws proven: +13$' report
        grep -Eq '^Trust-dependent claims: +0$' report
        "$recheck" "$form.ev" > checked
        grep -Eq '([1-9][0-9]*) proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of \1 obligations,' checked
        ./program
        # Erasure preserves the width of a blanked Law for diagnostics.
        # Compare every nonblank byte and all line boundaries.
        sed 's/^ *$//' "$form.ii" > "$form.runtime"
    done
    cmp omitted.ev explicit.ev
    cmp omitted.runtime explicit.runtime
    "$clang" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror omitted.ii -o native
    ./native
done

#!/usr/bin/env bash
# SPEC: ERASE-004, ERASE-005, ERASE-010, ERASE-012, ERASE-016, ERASE-017, RUNTIMECHECK-011, RUNTIMECHECK-018, WORD-014.
# Exercise the extracted model on files the driver actually sends to Clang.
set -euo pipefail
[[ $# == 4 ]] || exit 2
root=$1 compiler=$2 checker=$3 work=$4
mkdir -p "$work"
wire="$work/unit.erasure"
printf 'ERASURE-MATCH\n' > "$work/expected"
# Large preprocessed units need the same stack budget for extracted lists
# as check_erasure in the build wrapper. Respect a smaller hard limit.
check_erasure() (
    local stack
    stack=$(ulimit -H -s) || exit 2
    if [[ $stack == unlimited || $stack -gt 1048576 ]]; then stack=1048576; fi
    ulimit -S -s "$stack" || exit 2
    if [[ $# == 3 ]]; then
        exec "$checker" --erasure-program "$1" "$2" "$3"
    fi
    exec "$checker" --erasure "$1" "$2"
)
capture() {
    file=$1
    CPPL_REPLAY_BUILD_ERASURE=1 "$compiler" -std=c++23 -fsyntax-only \
        "--cppl-emit-evidence=$work/unit" "$file"
    check_erasure "$wire" "$file" > "$work/result"
    cmp "$work/expected" "$work/result"
    check_erasure "$wire" "$file" "$work/unit.source" > "$work/result"
    printf 'ERASURE-CERTIFIED\n' | cmp - "$work/result"
}
refuse() {
    local status=0
    check_erasure "$1" "$2" > "$work/result" 2> "$work/error" || status=$?
    [[ $status == 1 && ! -s $work/result && -s $work/error ]] || {
        echo "accepted or crashed on $3 (exit $status)" >&2; exit 1; }
}
change() {
    sed "$2" "$wire" > "$work/bad"
    if cmp -s "$wire" "$work/bad"; then echo "missing erasure test input for $1" >&2; exit 1; fi
    refuse "$work/bad" "$file" "$1"
}
hex() { printf '%s' "$1" | od -An -v -tx1 | tr -d ' \n'; }
reject_program() {
    local status=0
    check_erasure "$1" "$file" "$2" > "$work/result" 2> "$work/error" || status=$?
    [[ $status == 1 && ! -s $work/result && -s $work/error ]] || {
        echo "accepted or crashed on $3 (exit $status)" >&2; exit 1; }
}
change_source() {
    sed "$2" "$work/unit.source" > "$work/different"
    if cmp -s "$work/unit.source" "$work/different"; then echo "missing source test input for $1" >&2; exit 1; fi
    reject_program "$wire" "$work/different" "$1"
}
capture "$root/tests/fixtures/directives/erasure.cpp"
refuse "$wire" "$file.other" 'substituted path'
change_source 'syntax version' 's/ErasureSource (N 3)/ErasureSource (N 4)/'
# The program alone, without the written unit it was made from, is no
# longer an observation. A version 2 record does not say which declaration
# a runtime test resolves to, even in a unit without one.
change_source 'program without its written unit' \
    's/ErasureSource (N 3) \((B x[0-9a-f]*) (B x[0-9a-f]*)\) (L)/ErasureSource (N 1) \1/'
change_source 'earlier syntax version' 's/ErasureSource (N 3)/ErasureSource (N 2)/'
change_source 'omitted directive' 's/(R ByteSpan (N 0) (N [0-9]*))//'
change version 's/ErasureUnit (N 2)/ErasureUnit (N 3)/'
change 'earlier version' 's/ErasureUnit (N 2)/ErasureUnit (N 1)/'
change bounds 's/ByteSpan (N [0-9]*)/ByteSpan (N 99999999)/'
change pragma "s/$(hex 'pack(push, 2)')/$(hex 'pack(push, 4)')/2"
capture "$root/tests/fixtures/case_split.cpp"
change 'decomposition spelling' "s/$(hex 'decompose s')/$(hex 'something s')/"
capture "$root/tests/fixtures/dependent_signatures.cpp"
change_source 'wrong carrier syntax' 's/R IndexedType /R OtherType /'
change unknown 's/R Carrier /R Unknown /'
change arity 's/)) (N 2)) (R Carrier/)) (N 1)) (R Carrier/'
change carrier "s/$(hex 'Window<0, 0>')/$(hex 'Window<0, 1>')/"
# A consistent but incorrect carrier and arity have the original width
# and agree with each other. Only counting the source arguments detects it.
change 'arity and code together' \
    "s/)) (N 2)) (R Carrier/)) (N 1)) (R Carrier/;s/$(hex 'Window<0, 0>')/$(hex 'Window<0>   ')/"
cat > "$work/unit.cpp" <<'SOURCE'
type Percentage = int where (self >= 0 && self <= 100);
verified int checked(int raw)
    ensures (result >= 0 && result <= 100)
{
    ghost int saved = raw;
    if (validate<Percentage>(raw)) {
        Percentage p = raw;
        return p;
    }
    return 0;
}
enum class Mode : unsigned { idle, busy };
verified unsigned status(Mode m)
    ensures (result == static_cast<unsigned>(m))
{
    cases m {
        Mode::idle => {}
        Mode::busy => {}
        unnamed(value) => {}
    }
    return static_cast<unsigned>(m);
}
SOURCE
capture "$work/unit.cpp"
change_source 'omitted annotation' 's/(R GhostDeclaration (R ByteSpan (N [0-9]*) (N [0-9]*)))//'
change_source 'misclassified function' 's/R Verified /R Pure /'
change_source 'missing runtime helper' 's/true)/false)/'
change_source 'declared name' "s/$(hex 'Percentage'))/$(hex 'PercentAge'))/"
change_source 'validation target' \
    "s/\((R Validation (R ByteSpan (N [0-9]*) (N [0-9]*)) (B x\)$(hex 'Percentage'))/\1$(hex 'PercentAge'))/"
change_source 'source alias base' "s/(B x$(hex int))/(B x$(hex long))/"
change_source 'source split omitted' 's/(R PathSplit (R ByteSpan (N [0-9]*) (N [0-9]*)))//'
change alias "s/$(hex 'using Percentage = int')/$(hex 'using Percentage = long')/"
change predicate "s/$(hex 'self <= 100')/$(hex 'self <= 101')/2"
change call "s/$(hex '__cppl_v_Percentage')/$(hex '__cppl_v_OtherValue')/2"
change argument "s/$(hex '(raw)')/$(hex '(100)')/2"
change runtime "s/$(hex 'return p;')/$(hex 'return 1;')/2"
change split 's/(R Split (R ByteSpan (N [0-9]*) (N [0-9]*)))//'
change ghost 's/(R ByteSpan (N [0-9]*) (N 22))//'
# The old byte comparison accepted these edits. Neither the recorded mask
# nor the emitted bytes change. Only the erased syntax can disprove them.
change 'ghost spelling' "s/$(hex 'ghost int saved')/$(hex 'const int saved')/"
change 'runtime specifier' "s/$(hex 'verified int checked')/$(hex 'volatile int checked')/"
change 'split spelling' "s/$(hex 'cases m')/$(hex 'while m')/"
change 'alias spelling' "s/$(hex 'type Percentage')/$(hex 'enum Percentage')/"
# RUNTIMECHECK-018, ERASE-012. Two scopes may each declare a refinement type
# of one name. A runtime test records where the one it resolves to is
# declared, and that declaration alone provides a validator.
cat > "$work/scopes.cpp" <<'SOURCE'
namespace lower {
type Range = int where (self < 0);
verified int below(int raw)
    ensures (result < 0)
{
    if (validate<Range>(raw)) { return raw; }
    return -1;
}
} // namespace lower
namespace upper {
type Range = int where (self > 0);
verified int above(Range raw)
    ensures (result > 0)
{
    return raw;
}
} // namespace upper
SOURCE
capture "$work/scopes.cpp"
[[ $(grep -o "$(hex ' __cppl_v_Range(int self)')" "$wire" | wc -l) == 1 ]]
# The places of the two declarations, in the order they are written.
declared() { grep -o '(R Alias (R ByteSpan (N [0-9]*' "$wire" | awk -v n="$1" 'NR == n { print $NF }'; }
span='(R ByteSpan (N [0-9]*) (N [0-9]*))'
resolved="(R Validate $span (L\\( $span\\)*)"
written="(R Validation $span (B x[0-9a-f]*)"
first=$(declared 1) second=$(declared 2)
[[ -n $first && -n $second && $first != "$second" ]]
change 'a test resolved to the other scope' "s/\\($resolved\\) (N $first))/\\1 (N $second))/"
change 'a test resolved to no declaration' "s/\\($resolved\\) (N $first))/\\1 (N $((first + 1))))/"
change 'a test without its declaration' "s/\\($resolved\\) (N $first))/\\1)/"
change_source 'a written test of the other scope' "s/\\($written\\) (N $first))/\\1 (N $second))/"
# Both observations agree on the other scope, and the program disproves them.
sed "s/\\($resolved\\) (N $first))/\\1 (N $second))/" "$wire" > "$work/other.erasure"
sed "s/\\($written\\) (N $first))/\\1 (N $second))/" "$work/unit.source" > "$work/other.source"
reject_program "$work/other.erasure" "$work/other.source" 'both observations of a test in the other scope'
# Tested in both scopes, each declaration has its own validator.
cat > "$work/both.cpp" <<'SOURCE'
namespace lower {
type Range = int where (self < 0);
verified int below(int raw)
    ensures (result < 0)
{
    if (validate<Range>(raw)) { return raw; }
    return -1;
}
} // namespace lower
namespace upper {
type Range = int where (self > 0);
verified int above(int raw)
    ensures (result > 0)
{
    if (validate<Range>(raw)) { return raw; }
    return 1;
}
} // namespace upper
SOURCE
capture "$work/both.cpp"
[[ $(grep -o "$(hex ' __cppl_v_Range(int self)')" "$wire" | wc -l) == 2 ]]
first=$(declared 1) second=$(declared 2)
change 'one of two tests resolved to the other scope' "s/\\($resolved\\) (N $first))/\\1 (N $second))/"
# The recorded place must hold a declaration of the name the test writes.
# Here the written test and its call both name the other type, and nothing
# else in the unit contradicts that.
cat > "$work/names.cpp" <<'SOURCE'
type Lower = int where (self < 0);
type Upper = int where (self > 0);
verified int above(int raw)
    ensures (result > 0)
{
    if (validate<Upper>(raw)) { return raw; }
    return 1;
}
SOURCE
capture "$work/names.cpp"
change 'a test of another name' \
    "s/$(hex 'validate<Upper>(raw)')/$(hex 'validate<Lower>(raw)')/;s/$(hex '__cppl_v_Upper (raw)')/$(hex '__cppl_v_Lower (raw)')/"
# A consistent mask and blanked output cannot turn an ordinary declaration,
# a second statement or a bare block into a proof.
masked() {
    local original=$1 suffix=${2:-} blank
    printf -v blank '%*s' "${#original}" ''
    printf '(R ErasureUnit (N 2) (B x61) (B x%s) (B x%s) (L (R ByteSpan (N 0) (N %s))) (L) (L))\n' \
        "$(hex "$original$suffix")" "$(hex "$blank$suffix")" "${#original}" > "$work/mask"
}
masked 'proof p() proves(true) { refl; }'
check_erasure "$work/mask" a > "$work/result"
cmp "$work/expected" "$work/result"
masked 'contradiction lemma(x)' ';'
check_erasure "$work/mask" a > "$work/result"
cmp "$work/expected" "$work/result"
masked 'contradiction = side_effect()' ';'
refuse "$work/mask" a 'ordinary assignment to contradiction'
# GRAMMAR 5. A claim cites its evidence by a name or a qualified name.
for text in 'contradiction first::lemma(x)' 'contradiction first :: inner::lemma'; do
    masked "$text" ';'
    check_erasure "$work/mask" a > "$work/result"
    cmp "$work/expected" "$work/result"
done
for text in 'contradiction first::' 'contradiction first::(x)' 'contradiction first: :lemma' \
    'contradiction first::lemma(x)(y)' 'contradiction first::value = 1'; do
    masked "$text" ';'
    refuse "$work/mask" a "$text"
done
# WORD-014. A contextual word before `::` begins a C++ qualified name. To
# erase it alone, or the declaration it begins, would change the program.
for word in verified pure unsafe; do
    masked "$word" ' inner g();'
    check_erasure "$work/mask" a > "$work/result"
    cmp "$work/expected" "$work/result"
    for rest in '::inner g();' ' ::inner g();' $'\n    ::inner g();'; do
        masked "$word" "$rest"
        refuse "$work/mask" a "$word before a scope"
    done
done
for text in 'contradiction::lemma(x)' 'contradiction ::lemma' 'ghost::T g' 'expects::p(x)'; do
    masked "$text" ';'
    refuse "$work/mask" a "$text"
done
# The same past a directive line, which stays in the program.
directive='#pragma x'
for rest in ' inner g();' '::inner g();'; do
    printf '(R ErasureUnit (N 2) (B x61) (B x%s) (B x%s) (L (R ByteSpan (N 0) (N 4))) (L (R ByteSpan (N 5) (N %s))) (L))\n' \
        "$(hex $'pure\n'"$directive"$'\n'"$rest")" "$(hex $'    \n'"$directive"$'\n'"$rest")" \
        "$((${#directive} + 1))" > "$work/mask"
    if [[ $rest == ' '* ]]; then
        check_erasure "$work/mask" a > "$work/result"
        cmp "$work/expected" "$work/result"
    else
        refuse "$work/mask" a 'specifier before a directive line and a scope'
    fi
done
# A split is replaced by `;`, which would drop the value `cases::mode{1}`.
for text in 'cases mode{1}' 'decompose pair{1}' 'cases::mode{1}' 'decompose ::pair{1}'; do
    printf -v blank '%*s' "$((${#text} - 1))" ''
    printf '(R ErasureUnit (N 2) (B x61) (B x%s) (B x%s) (L) (L) (L (R Split (R ByteSpan (N 0) (N %s)))))\n' \
        "$(hex "$text;")" "$(hex "$blank;;")" "${#text}" > "$work/mask"
    if [[ $text == *::* ]]; then
        refuse "$work/mask" a "$text"
    else
        check_erasure "$work/mask" a > "$work/result"
        cmp "$work/expected" "$work/result"
    fi
done
# A raw string has one of five prefixes. After a longer word the quote opens
# an ordinary string, which ends at the next quote.
masked 'law p() expects (LR"(a")") proves (true);'
check_erasure "$work/mask" a > "$work/result"
cmp "$work/expected" "$work/result"
masked 'law p() expects (fooR"(a")") proves (true);'
refuse "$work/mask" a 'a word ending like a raw string prefix'
# CONTRACT-024. Every `expects` clause of a Law precedes its one `proves`.
masked 'law p(int a) expects (a > 0) expects (a < 9) proves (a != 0);'
check_erasure "$work/mask" a > "$work/result"
cmp "$work/expected" "$work/result"
masked 'trusted law p(int a) expects (a > 0) expects (a < 9) expects (a < 8) proves (a != 0);'
check_erasure "$work/mask" a > "$work/result"
cmp "$work/expected" "$work/result"
for text in 'int value;' 'verified static' 'ghost int saved; effect();' \
    'ghost value = side_effect();' 'ghost = value;' 'ghost(value);' \
    'ensures (x) { return x; }' '{ destroy(); }' 'law p() proves(true)' \
    'law p() expects (true) proves (true) expects (true);' 'law p() expects (true) expects (true);' \
    'law p() expects (true) expects (true) proves (true); effect();' \
    'proof p() proves(true) { refl; } { effect(); }' 'invariant ((x])'; do
    masked "$text"
    refuse "$work/mask" a "$text"
done
# The same through the driver: a Law of two premises and a function of two
# preconditions and two postconditions erase, and nothing else does.
cat > "$work/repeated.cpp" <<'SOURCE'
law ordered(int a, int b, int c)
    expects (a < b)
    expects (b < c)
    proves (a < c);
verified int larger(int a, int b)
    expects (a >= 0)
    expects (b > 0)
    ensures (result >= a)
    ensures (result >= b)
{
    if (a > b) {
        return a;
    }
    return b;
}
SOURCE
capture "$work/repeated.cpp"
change 'second premise spelling' "s/$(hex 'expects (b < c)')/$(hex 'exhibit (b < c)')/"
change 'second postcondition spelling' "s/$(hex 'ensures (result >= b)')/$(hex 'ensured (result >= b)')/"
# Claims that cite a proof by a qualified name, alone and in a split, and the
# literals whose quotes and brackets are not code: a number with separators
# after hexadecimal letters, characters with an encoding prefix, raw strings.
capture "$root/tests/fixtures/evidence_scopes.cpp"
change 'qualified evidence' "s/$(hex 'second::same(x);')/$(hex 'second::same= x;')/"
cat > "$work/spellings.cpp" <<'SOURCE'
namespace facts {
proof same(unsigned x)
    proves (x == x)
{
    refl;
}
} // namespace facts
enum class Mode : unsigned { idle, busy };
verified unsigned spelled(unsigned x, char c, Mode m)
    expects (0u < x && x <= 0xFF'FFu)
    expects (c != u8'a' && c != ')')
    expects (m == Mode::idle && sizeof(R"(a)b)") == 4)
    ensures (result == x)
{
    ghost unsigned long width = sizeof(R"x(}")x");
    if (x == 0u) contradiction facts :: same(x);
    cases m {
        Mode::idle => {}
        Mode::busy => { contradiction facts::same(x); }
        unnamed(value) => { contradiction facts::same(x); }
    }
    return x;
}
SOURCE
capture "$work/spellings.cpp"
change 'separator' "s/$(hex "0xFF'FFu")/$(hex "x0FF'FFu")/"
change 'character prefix' "s/$(hex "u8'a'")/$(hex "88'a'")/"
change 'raw string prefix' "s/$(hex 'R"x(}")x"')/$(hex 'S"x(}")x"')/"
change 'raw string delimiter' "s/$(hex '}")x"')/$(hex '}")y"')/"
# Mathematical declarations reach the observation as the user wrote them:
# an inductive type, a definition, a quotient and a lift, Laws over them and
# a typed Law with two premises and a body of `let` forms are each replaced
# whole, and the program is certified from the written unit.
cat > "$work/mathematics.cpp" <<'SOURCE'
@inductive Count {
    Zero;
    Succ(Count);
}
@def twice(@N n) : @N = n + n; int beside = 2;
@quotient Same(@Z x, @Z y) = x == y;
@lift successor(Same x) : @Z = x + @Z(1);
law units() proves (twice(@N(2)) == @N(4));
law same_count(Count c) proves (Succ(c) == Succ(c));
law lift(Same x) proves (successor(x) == successor(x));
law named(@Type T, @Fn<T, T, T> op, T a, T b)
    expects (idem : forall(T x){op(x, x) == x})
    expects (a == b ==> op(a, b) == a)
    proves (op(op(a, b), op(a, b)) == op(a, b))
{
    let s : T = op(a, b);
    let h = idem(s);
    let k : op(s, s) == s = { }
    exact k;
}
int main() {
    return beside - 2;
}
SOURCE
capture "$work/mathematics.cpp"
[[ $(grep -o 'R MathematicalDeclaration ' "$work/unit.source" | wc -l) == 8 ]]
change_source 'runtime beside a definition altered' "s/$(hex 'int beside = 2;')/$(hex 'int beside = 3;')/"
definition=$(grep -o '(R MathematicalDeclaration (R ByteSpan (N [0-9]*) (N [0-9]*))' "$work/unit.source" | sed -n 2p)
offset=${definition#*ByteSpan (N }
offset=${offset%%)*}
size=${definition##*(N }
size=${size%%)*}
change_source 'runtime beside a definition replaced' \
    "s/ByteSpan (N $offset) (N $size))/ByteSpan (N $offset) (N $((size + 16))))/"
change_source 'fragment of ordinary C++ in place of a definition' \
    "s/(R ByteSpan (N $offset) (N $size)) (B x[0-9a-f]*)/(R ByteSpan (N $offset) (N $size)) (B x$(hex 'int z;'))/"
printf 'int main() { return 0; }\n' > "$work/plain.cpp"
capture "$work/plain.cpp"
change ordinary "s/$(hex 'return 0;')/$(hex 'return 1;')/2"

# Simultaneously substitute both byte strings. The byte-only comparison
# still holds. The pre-projection observation must prevent certification.
sed "s/$(hex 'return 0;')/$(hex 'return 1;')/g" "$wire" > "$work/substitute"
check_erasure "$work/substitute" "$file" > "$work/result"
cmp "$work/expected" "$work/result"
reject_program "$work/substitute" "$work/unit.source" 'consistent substitution of runtime and input'
# A contextual word inside a string is ordinary C++. A mask that erases
# only that whole word passes the boundary check and changes runtime data.
file=a
prefix='const char* s = "'
suffix='";'
printf '(R ErasureSource (N 3) (B x61) (B x%s) (L) (L) (L))\n' \
    "$(hex "${prefix}pure${suffix}")" > "$work/string.source"
printf '(R ErasureUnit (N 2) (B x61) (B x%s) (B x%s) (L (R ByteSpan (N %s) (N 4))) (L) (L))\n' \
    "$(hex "${prefix}pure${suffix}")" "$(hex "${prefix}    ${suffix}")" "${#prefix}" > "$work/string.erasure"
check_erasure "$work/string.erasure" "$file" > "$work/result"
cmp "$work/expected" "$work/result"
reject_program "$work/string.erasure" "$work/string.source" 'contextual word inside a literal'
# Conversely, dropping a marker from the plan and preserving its spelling
# everywhere cannot bypass the source-side inventory.
text='pure int value() { return 7; }'
printf '(R ErasureSource (N 3) (B x61) (B x%s) (L) (L) (L (R Pure (R ByteSpan (N 0) (N 4)))))\n' \
    "$(hex "$text")" > "$work/pure.source"
printf '(R ErasureUnit (N 2) (B x61) (B x%s) (B x%s) (L) (L) (L))\n' \
    "$(hex "$text")" "$(hex "$text")" > "$work/pure.erasure"
check_erasure "$work/pure.erasure" "$file" > "$work/result"
cmp "$work/expected" "$work/result"
reject_program "$work/pure.erasure" "$work/pure.source" 'omitted source marker'
# GRAMMAR 3.1. Math mode replaces a whole mathematical declaration of the
# written unit by a fragment. Each observation below is consistent: the
# program is the written unit with the replacement made, and its erasure
# matches. Only the replaced region and the fragment decide.
spliced() {
    local name=$1 written=$2 size=$3 fragment=$4 program=$5 erased=$6 proofs=$7 tree=$8
    printf '(R ErasureSource (N 3) (B x61) (B x%s) (L (R MathematicalDeclaration (R ByteSpan (N 0) (N %s)) (B x%s))) (L) %s)\n' \
        "$(hex "$written")" "$size" "$(hex "$fragment")" "$tree" > "$work/$name.source"
    printf '(R ErasureUnit (N 2) (B x61) (B x%s) (B x%s) %s (L) (L))\n' \
        "$(hex "$program")" "$(hex "$erased")" "$proofs" > "$work/$name.erasure"
    check_erasure "$work/$name.erasure" "$file" > "$work/result"
    cmp "$work/expected" "$work/result"
}
certified_splice() {
    check_erasure "$work/$1.erasure" "$file" "$work/$1.source" > "$work/result"
    printf 'ERASURE-CERTIFIED\n' | cmp - "$work/result"
}
definition='@def one() : @N = 1;'
spliced removed "$definition"$' int x = 2;\nint y;\n' "${#definition}" '' $'  int x = 2;\nint y;\n' \
    $'  int x = 2;\nint y;\n' '(L)' '(L)'
certified_splice removed
spliced beside "$definition"$' int x = 2;\nint y;\n' "$((${#definition} + 11))" '' $' \nint y;\n' \
    $' \nint y;\n' '(L)' '(L)'
reject_program "$work/beside.erasure" "$work/beside.source" 'runtime declaration replaced beside a definition'
quotient='@quotient Same(@Z a, @Z b) = a == b;'
spliced quotient "$quotient"$' int x = 2;\nint y;\n' "$((${#quotient} + 11))" '' $' \nint y;\n' \
    $' \nint y;\n' '(L)' '(L)'
reject_program "$work/quotient.erasure" "$work/quotient.source" 'runtime declaration replaced beside a quotient'
directive=$'@def one() : @N =\n#pragma pack(1)\n1;'
spliced directive "$directive"$'\nint y;\n' "${#directive}" '' $' \n\n\nint y;\n' $' \n\n\nint y;\n' '(L)' '(L)'
reject_program "$work/directive.erasure" "$work/directive.source" 'directive line inside a replaced definition'
law='law one_holds() proves (true);'
printf -v blank '%*s' "${#law}" ''
spliced law "$definition"$'\nint y;\n' "${#definition}" "$law" "$law"$'\nint y;\n' "$blank"$'\nint y;\n' \
    "(L (R ByteSpan (N 0) (N ${#law})))" "(L (R LawDeclaration (R ByteSpan (N 0) (N ${#law}))))"
certified_splice law
spliced runtime "$definition"$'\nint y;\n' "${#definition}" 'int z;' $'int z;\nint y;\n' $'int z;\nint y;\n' \
    '(L)' '(L)'
reject_program "$work/runtime.erasure" "$work/runtime.source" 'fragment of ordinary C++'
# A proof-only construct begun by a fragment cannot reach into the ordinary
# C++ after the declaration.
ghost='ghost int'
statement="$ghost g = 1;"
printf -v blank '%*s' "${#statement}" ''
spliced crossing "$definition g = 1;"$'\nint y;\n' "${#definition}" "$ghost" "$statement"$'\nint y;\n' \
    "$blank"$'\nint y;\n' "(L (R ByteSpan (N 0) (N ${#statement})))" \
    "(L (R GhostDeclaration (R ByteSpan (N 0) (N ${#statement}))))"
reject_program "$work/crossing.erasure" "$work/crossing.source" 'fragment erasing the C++ after it'
# A fragment ending in a Law header cannot take the block after the
# declaration as its body.
header='law p() proves (true)'
body='{ effect(); }'
printf -v blank '%*s' "$((${#header} + ${#body}))" ''
spliced header "$definition$body"$'\n' "${#definition}" "$header" "$header$body"$'\n' "$blank"$'\n' \
    "(L (R ByteSpan (N 0) (N ${#header})) (R ByteSpan (N ${#header}) (N ${#body})))" \
    "(L (R LawDeclaration (R ByteSpan (N 0) (N ${#header}))) (R LawBody (R ByteSpan (N ${#header}) (N ${#body}))))"
reject_program "$work/header.erasure" "$work/header.source" 'fragment taking the next block as its body'

# SPEC: ERASE-003, ERASE-005, ERASE-006, ERASE-016. Exercise ordinary
# exceptional exits, volatile access and destruction in the same unit as
# ghost declarations, a checked call and a named proof.
capture "$root/tests/fixtures/contract_boundaries.cpp"
capture "$root/tests/fixtures/impossible_path.cpp"
capture "$root/tests/fixtures/ghost_state.cpp"
capture "$root/tests/fixtures/unsafe_boundary.cpp"
cat > "$work/effects.cpp" <<'SOURCE'
volatile unsigned trace;
struct Guard {
    ~Guard() { trace = trace * 10u + 2u; }
};
verified unsigned id(unsigned x) ensures (result == x) {
    ghost unsigned old_x = x;
    return x;
}
law equal(unsigned x) proves (x == x) { refl; }
unsigned run(bool fail) {
    Guard guard;
    trace = trace * 10u + 1u;
    if (fail) throw 3u;
    return id(7u);
}
int main() {
    if (run(false) != 7u || trace != 12u) return 1;
    try { run(true); } catch (unsigned x) { trace = trace * 10u + x; }
    return trace != 12123u;
}
SOURCE
file="$work/effects.cpp"
CPPL_REPLAY_BUILD_ERASURE=1 "$compiler" -std=c++23 "--cppl-emit-evidence=$work/unit" "$file" -o "$work/effects"
check_erasure "$wire" "$file" "$work/unit.source" > "$work/result"
printf 'ERASURE-CERTIFIED\n' | cmp - "$work/result"
"$work/effects"
change 'destruction' "s/$(hex '+ 2u;')/$(hex '+ 4u;')/2"
change 'exception' "s/$(hex 'throw 3u')/$(hex 'throw 5u')/2"
change 'volatile access' "s/$(hex 'volatile unsigned')/$(hex '         unsigned')/2"
change_source 'omitted inline proof' 's/(R LawBody (R ByteSpan (N [0-9]*) (N [0-9]*)))//'
change_source 'duplicate syntax node' 's/(R Verified (R ByteSpan (N [0-9]*) (N [0-9]*)))/&&/'
change_source 'invalid offset' 's/Verified (R ByteSpan (N [0-9]*)/Verified (R ByteSpan (N 9999999999999999999)/'
# Failed recompilation withdraws both observations at the same prefix.
printf 'law impossible() proves (1 == 2);\n' > "$file"
if CPPL_REPLAY_BUILD_ERASURE=1 "$compiler" -std=c++23 -fsyntax-only \
   "--cppl-emit-evidence=$work/unit" "$file" > "$work/result" 2> "$work/error"; then exit 1; fi
[[ ! -e $wire && ! -e $work/unit.source ]]

# SPEC: ERASE-017. Change BOTH the observed plan and the output without
# changing their lengths, columns, LF count or even the pragma substring.
# A substring search in the replacement used to accept the displaced line.
cat > "$work/lines.cpp" <<'SOURCE'
type Small = unsigned where
#pragma pack(push, 1)

    (self < 10u);
#pragma pack(pop)
verified int same(int x) ensures (result == x) { return x; }
SOURCE
CPPL_CAPTURE_REFINEMENT=1 "$compiler" -std=c++23 -fsyntax-only \
    "--cppl-emit-evidence=$work/lines" "$work/lines.cpp"
observed="$work/lines.refinement.wire"
"$checker" --observe "$observed" > "$work/result"
grep -qx 'OBSERVATION-MATCH claims=1 proven=1 relative=0 trusted=0' "$work/result"
alias_text=$(hex 'using Small = unsigned;')
pragma=$(hex '#pragma pack(push, 1)')
before="${alias_text}0a${pragma}0a0a"
after="${alias_text}0a0a${pragma}0a"
[[ $(grep -o "$before" "$observed" | wc -l) == 2 ]]
sed "s/$before/$after/g" "$observed" > "$work/moved"
status=0
"$checker" --observe "$work/moved" > "$work/result" 2> "$work/error" || status=$?
[[ $status == 1 && ! -s $work/result && -s $work/error ]]

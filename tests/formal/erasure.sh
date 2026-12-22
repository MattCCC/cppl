#!/usr/bin/env bash
# SPEC: ERASE-004, ERASE-005, ERASE-010, ERASE-012, ERASE-017, RUNTIMECHECK-011.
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
change_source 'syntax version' 's/ErasureSource (N 1)/ErasureSource (N 2)/'
change_source 'omitted directive' 's/(R ByteSpan (N 0) (N [0-9]*))//'
change version 's/ErasureUnit (N 1)/ErasureUnit (N 2)/'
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
change_source 'validation target' "s/$(hex 'Percentage'))/$(hex 'PercentAge'))/"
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
# A consistent mask and blanked output cannot turn an ordinary declaration,
# a second statement or a bare block into a proof.
masked() {
    local original=$1 suffix=${2:-} blank
    printf -v blank '%*s' "${#original}" ''
    printf '(R ErasureUnit (N 1) (B x61) (B x%s) (B x%s) (L (R ByteSpan (N 0) (N %s))) (L) (L))\n' \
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
printf '(R ErasureSource (N 1) (B x61) (B x%s) (L) (L))\n' \
    "$(hex "${prefix}pure${suffix}")" > "$work/string.source"
printf '(R ErasureUnit (N 1) (B x61) (B x%s) (B x%s) (L (R ByteSpan (N %s) (N 4))) (L) (L))\n' \
    "$(hex "${prefix}pure${suffix}")" "$(hex "${prefix}    ${suffix}")" "${#prefix}" > "$work/string.erasure"
check_erasure "$work/string.erasure" "$file" > "$work/result"
cmp "$work/expected" "$work/result"
reject_program "$work/string.erasure" "$work/string.source" 'contextual word inside a literal'
# Conversely, dropping a marker from the plan and preserving its spelling
# everywhere cannot bypass the source-side inventory.
text='pure int value() { return 7; }'
printf '(R ErasureSource (N 1) (B x61) (B x%s) (L) (L (R Pure (R ByteSpan (N 0) (N 4)))))\n' \
    "$(hex "$text")" > "$work/pure.source"
printf '(R ErasureUnit (N 1) (B x61) (B x%s) (B x%s) (L) (L) (L))\n' \
    "$(hex "$text")" "$(hex "$text")" > "$work/pure.erasure"
check_erasure "$work/pure.erasure" "$file" > "$work/result"
cmp "$work/expected" "$work/result"
reject_program "$work/pure.erasure" "$work/pure.source" 'omitted source marker'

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

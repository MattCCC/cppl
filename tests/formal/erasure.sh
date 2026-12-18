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
    exec "$checker" --erasure "$1" "$2"
)
capture() {
    file=$1
    CPPL_REPLAY_BUILD_ERASURE=1 "$compiler" -std=c++23 -fsyntax-only \
        "--cppl-emit-evidence=$work/unit" "$file"
    check_erasure "$wire" "$file" > "$work/result"
    cmp "$work/expected" "$work/result"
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
capture "$root/tests/fixtures/directives/erasure.cpp"
refuse "$wire" "$file.other" 'substituted path'
change version 's/ErasureUnit (N 1)/ErasureUnit (N 2)/'
change bounds 's/ByteSpan (N [0-9]*)/ByteSpan (N 99999999)/'
change pragma "s/$(hex 'pack(push, 2)')/$(hex 'pack(push, 4)')/2"
capture "$root/tests/fixtures/case_split.cpp"
change 'decomposition spelling' "s/$(hex 'decompose s')/$(hex 'something s')/"
capture "$root/tests/fixtures/dependent_signatures.cpp"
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
for text in 'int value;' 'verified static' 'ghost int saved; effect();' \
    'ghost value = side_effect();' 'ghost = value;' 'ghost(value);' \
    'ensures (x) { return x; }' '{ destroy(); }' 'law p() proves(true)' \
    'proof p() proves(true) { refl; } { effect(); }' 'invariant ((x])'; do
    masked "$text"
    refuse "$work/mask" a "$text"
done
printf 'int main() { return 0; }\n' > "$work/plain.cpp"
capture "$work/plain.cpp"
change ordinary "s/$(hex 'return 0;')/$(hex 'return 1;')/2"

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

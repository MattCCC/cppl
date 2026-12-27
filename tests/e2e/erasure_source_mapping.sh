#!/usr/bin/env bash
# SPEC: ERASE-005, ERASE-016, ERASEMATRIX-003
# ARCHITECTURE.md ARCH-ERASE-003; TRUST.md TCB-ERASE-006
#
# Erasure keeps the runtime program where the author wrote it.
#
# `fixtures/erasure_lines.cpp` spans several lines with a law, a trusted law, a
# proof, refinements, a contract, loop clauses and a claim, and after each one
# asks Clang, while it compiles the erased program, which line it stands on.
# Every answer must be the line in the fixture, a Clang warning on a line that
# lost its `verified` specifier must point at the column it was written at, and
# the erased program must have as many lines as the preprocessed source.
#
# Debug information must name the user's source rather than the scratch file
# the runtime program is compiled from, which is gone once the build ends and
# sits in a directory named at random, and two builds of the same source must
# produce the same object.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/erasure-source-mapping.XXXXXX")
fixture="$FIXTURES/erasure_lines.cpp"

# The line after each `unsigned after_...() {` holds its `return __builtin_LINE();`.
expected_lines=""
for probe in after_law after_trusted_law after_proof after_refinements after_contract; do
    line=$(awk -v probe="unsigned $probe() {" 'index($0, probe) == 1 { print NR + 1; exit }' "$fixture")
    test -n "$line"
    expected_lines="$expected_lines$line "
done
expected="${expected_lines}10 3 $fixture"

warning_at=$(awk '/unused_second\)$/ { print NR ":" index($0, "unused_second"); exit }' "$fixture")
test -n "$warning_at"

for standard in c++17 c++20 c++23 c++26; do
    base="$run/lines-$standard"
    "$CPPL" "-std=$standard" -Wunused-parameter "$fixture" -o "$base" --cppl-trust-report \
        "--cppl-emit-projection=$base.runtime.ii" > "$base.report" 2> "$base.err"
    grep -Eq '^Unresolved obligations: +0$' "$base.report"
    grep -Eq '^Impossible paths proven: +1$' "$base.report"

    output=$("$base")
    if [ "$output" != "$expected" ]; then
        printf 'the erased program placed itself at\n%s\ninstead of\n%s\n(%s)\n' "$output" "$expected" "$standard" >&2
        exit 1
    fi

    if ! grep -Fq "$fixture:$warning_at: warning: unused parameter 'unused_second'" "$base.err"; then
        echo "Clang's warning on the erased program is not at $fixture:$warning_at ($standard)" >&2
        cat "$base.err" >&2
        exit 1
    fi

    "$CLANG" "-std=$standard" -E -w "$fixture" -o "$base.preprocessed"
    if [ "$(wc -l < "$base.preprocessed")" -ne "$(wc -l < "$base.runtime.ii")" ]; then
        echo "erasure changed the number of lines in the program ($standard)" >&2
        exit 1
    fi
done

# SPEC: ERASE-017, ERASE-018. Compare the actual preprocessor,
# the re-entered analysis after proof text, and the erased executable.
source_path="$run/zażółć7.cpp"
cat > "$source_path" <<'CPP'
law      path_name(unsigned a) proves (a == a);
#line 42 "m\303\263j\t7\\path\".cpp"
law first(unsigned a) proves (a == a);
static_assert(__builtin_LINE() == 43);
static_assert(__builtin_FILE()[4] == '\t');
verified unsigned here(unsigned a)
    ensures(result == a) { return a; }
extern "C" int puts(const char*);
int main() { return puts(__builtin_FILE()) < 0 || here(7u) != 7u; }
CPP
virtual=$'mój\t7\\path".cpp'
for standard in c++17 c++20 c++23 c++26; do
    base="$run/paths-$standard"
    "$CPPL" "-std=$standard" "$source_path" -o "$base" --cppl-trust-report \
        "--cppl-emit-projection=$base.ii" > "$base.report"
    grep -Fq "law proposition path_name $source_path:1:10" "$base.report"
    grep -Fq "law proposition first $virtual:42:" "$base.report"
    grep -Fq "function contract here $virtual:46:" "$base.report"
    test "$("$base")" = "$virtual"
    "$CLANG" "-std=$standard" "$base.ii" -o "$base.native"
    test "$("$base.native")" = "$virtual"
done

# The path restored after a formal declaration must be the one
# Clang uses in a diagnostic on ordinary C++ as well.
cat >> "$source_path" <<'CPP'
int broken = missing_name;
CPP
if "$CPPL" -std=c++20 -fsyntax-only "$source_path" > "$run/bad.out" 2> "$run/bad.err"; then
    echo 'a missing ordinary C++ name passed analysis' >&2
    exit 1
fi
grep -Fq "$virtual:49:14:" "$run/bad.err"
grep -Fq "missing_name" "$run/bad.err"

# A copied parameter starts after a generated prefix in the analysis
# buffer. Its location is the written token, even with repeated line
# markers, a second copy for the premise and collapsed whitespace.
parameters="$run/parameters.cpp"
printf '%s\n' 'law unknown(unsigned n, Undeclared x) expects (n == n) proves (n == n);' \
    'proof another(unsigned n,    Missing y) proves (n == n) { refl; }' \
    '#line 76 "virtual.cpp"' 'law first(NoType x) proves (true);' \
    '#line 76 "virtual.cpp"' 'law second(Absent x) proves (true);' > "$parameters"
for standard in c++17 c++20 c++23 c++26; do
    if "$CPPL" "-std=$standard" -fsyntax-only "$parameters" > "$run/params.out" 2> "$run/params.err"; then
        echo 'an unknown formal parameter type passed analysis' >&2
        exit 1
    fi
    for location in "$parameters:1:25:Undeclared" "$parameters:2:30:Missing" \
        'virtual.cpp:76:11:NoType' 'virtual.cpp:76:12:Absent'; do
        grep -Fq "${location%:*}: error [cpp-semantic]: unknown type name '${location##*:}'" "$run/params.err" ||
            { cat "$run/params.err" >&2; exit 1; }
    done
done

# Debug information refers to the user's file, and never to the scratch copy
# the runtime program was compiled from.
"$CPPL" -std=c++17 -g -S "$fixture" -o "$run/debug.s"
if grep -Fq '.runtime.' "$run/debug.s"; then
    echo 'debug information names the scratch runtime file instead of the source' >&2
    grep -m 5 -F '.runtime.' "$run/debug.s" >&2
    exit 1
fi
grep -Fq 'erasure_lines.cpp' "$run/debug.s"

# The same source builds the same object, debug information included.
"$CPPL" -std=c++17 -g -c "$fixture" -o "$run/first.o"
"$CPPL" -std=c++17 -g -c "$fixture" -o "$run/second.o"
if ! cmp -s "$run/first.o" "$run/second.o"; then
    echo 'two builds of the same source produced different objects' >&2
    exit 1
fi

echo 'erasure keeps every runtime line and column, and debug information names the source'

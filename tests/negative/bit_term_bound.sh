#!/usr/bin/env bash
# SPEC: ARITH-005, EXPR-010, CONSTRUCT-033, CONSTRUCT-034, CONSTRUCT-035, CONSTRUCT-036, CONSTRUCT-037
#
# The core states `&`, `|` and `^` of unknown values over every bit of their
# operands, and a shift by an unknown count as a selection among every count,
# so each nested operation multiplies its term by the width. Four 64-bit
# operands of `&` once made the compiler allocate without bound: under a cap it
# aborted with std::bad_alloc, and without one a ten-term version exhausted the
# machine running it. The shift and bitwise operations of one value are now
# bounded (`kMaxBitTermNodes`, compiler/obligations/src/bits.cpp), and an
# operation past the bound is refused before its term is built.
#
# Each program here is refused for that bound, under a memory and CPU cap, with
# its diagnostic and never by a crash or a kill; a program within the bound
# still verifies under the same caps. The programs are written here, so that
# the sweeps over every refused fixture (negative/erasure.sh) stay as they were.
set -euo pipefail
CPPL="$1"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/bit-term-bound.XXXXXX")

# 3 GiB of address space and 30 s of CPU: far more than a refusal needs, and far
# less than the unbounded term took. A sanitizer build is given the time its
# instrumentation costs. AddressSanitizer reserves its shadow memory up front
# and cannot start under an address-space cap, and some hosts refuse to set one;
# there the CPU cap alone bounds each compile.
cpu_seconds="${CPPL_TEST_COMPILE_SECONDS:-30}"
memory_kib=3145728
if ! (ulimit -v "$memory_kib" && "$CPPL" --cppl-version > /dev/null 2>&1); then
    memory_kib=
fi

capped() {
    (
        if [ -n "$memory_kib" ]; then
            ulimit -v "$memory_kib"
        fi
        ulimit -t "$cpu_seconds" 2> /dev/null || true
        exec "$@"
    )
}

fail() {
    echo "$1" >&2
    if [ -n "${2:-}" ]; then
        cat "$2" >&2
    fi
    exit 1
}

bound="so the shift and bitwise operations of this value could state more than 65536 nodes, and this one is refused rather than built; a local does not shorten them, since its value is substituted where it is read"
bitwise="is not stated: the core states '&', '|' and '^' over every bit of their operands, restating each operand up to once per bit, $bound"
shift="is not stated: the core states a shift by an unknown count as a selection among every count, restating the count once for each, $bound"

# refuse <name> <standard> <diagnostic>...: the program on standard input is
# refused, as a refusal (status 1, not an abort or a kill), with every
# diagnostic, with no program written and nothing described as proven.
refuse() {
    local name="$1" standard="$2" status=0
    shift 2
    cat > "$run/$name.cpp"
    echo 'int main() { return 0; }' >> "$run/$name.cpp"
    capped "$CPPL" "-std=$standard" --cppl-trust-report "$run/$name.cpp" -o "$run/$name" \
        > "$run/$name.log" 2>&1 || status=$?
    [ "$status" -eq 1 ] || fail "$name ($standard) ended with status $status, which is not a refusal" "$run/$name.log"
    [ ! -e "$run/$name" ] || fail "a program was produced for $name ($standard)"
    if grep -qE 'PROVEN|C\+\+L Trust Report' "$run/$name.log"; then
        fail "$name ($standard) was described as proven" "$run/$name.log"
    fi
    if grep -qE 'bad_alloc|internal error|terminate called' "$run/$name.log"; then
        fail "$name ($standard) crashed rather than being refused" "$run/$name.log"
    fi
    local diagnostic
    for diagnostic in "$@"; do
        grep -qF -- "$diagnostic" "$run/$name.log" ||
            fail "$name ($standard) was not refused with: $diagnostic" "$run/$name.log"
    done
}

# The reproducer: four 64-bit operands of `&` in a verified body.
refuse four_operands_body c++20 \
    "four_operands_body.cpp:4:12: error [unsupported-semantics]: verified function 'f' cannot be stated to the formal core: '(((x & y) & z) & w)' $bitwise" <<'CPP'
verified unsigned long long f(unsigned long long x, unsigned long long y, unsigned long long z, unsigned long long w)
    ensures (true)
{
    return x & y & z & w;
}
CPP

# The same in a law, and at 32 bits, where the term is smaller but still past
# the bound.
refuse four_operands_law c++20 \
    "four_operands_law.cpp:2:36: error [unsupported-semantics]: law 'l' cannot be stated to the formal core: '(((x & y) & z) & w)' $bitwise" <<'CPP'
law l(unsigned long long x, unsigned long long y, unsigned long long z, unsigned long long w)
    proves (Eq<unsigned long long>(x & y & z & w, x & y & z & w));
CPP
refuse four_operands_32 c++17 "'(((x & y) & z) & w)' $bitwise" <<'CPP'
law l(unsigned x, unsigned y, unsigned z, unsigned w)
    proves (Eq<unsigned>(x & y & z & w, x & y & z & w));
CPP

# Three shifts by unknown counts, XORed, in a postcondition: the shifts fit,
# and the second `^` takes their value past the bound.
refuse three_shifts_postcondition c++20 \
    "three_shifts_postcondition.cpp:2:25: error [unsupported-semantics]: verified function 'f' cannot be stated to the formal core: '(((x << (a & 63)) ^ (x << (b & 63))) ^ (x << (c & 63)))' $bitwise" <<'CPP'
verified unsigned long long f(unsigned long long x, unsigned long long a, unsigned long long b, unsigned long long c)
    ensures (result == ((x << (a & 63ull)) ^ (x << (b & 63ull)) ^ (x << (c & 63ull))))
{
    return 0ull;
}
CPP

# The ten-term version that exhausted the machine, refused at its third term.
terms='(x << (k0 & 63ull))'
parameters='unsigned long long x, unsigned long long k0'
for k in 1 2 3 4 5 6 7 8 9; do
    terms="$terms ^ (x << (k$k & 63ull))"
    parameters="$parameters, unsigned long long k$k"
done
refuse ten_shifts c++20 "'(((x << (k0 & 63)) ^ (x << (k1 & 63))) ^ (x << (k2 & 63)))' $bitwise" <<CPP
verified unsigned long long f($parameters)
    ensures (result == ($terms))
{
    return $terms;
}
CPP

# A local does not shorten the term: its value is substituted where it is read.
refuse through_locals c++20 \
    "through_locals.cpp:5:28: error [unsupported-semantics]: verified function 'f' cannot be stated to the formal core: '(t#0 & z)' $bitwise" <<'CPP'
verified unsigned long long f(unsigned long long x, unsigned long long y, unsigned long long z, unsigned long long w)
    ensures (true)
{
    unsigned long long t = x & y;
    unsigned long long u = t & z;
    return u & w;
}
CPP

# A shift by a count that is itself a bitwise value restates that value once
# for each count it selects among.
refuse bitwise_count c++20 "'(x << ((y & z) & 63))' $shift" <<'CPP'
verified unsigned long long f(unsigned long long x, unsigned long long y, unsigned long long z)
    expects (((y & z) & 63ull) < 64ull)
    ensures (true)
{
    return x << ((y & z) & 63ull);
}
CPP

# Before C++20 a signed left shift owes a result its type holds, a condition
# that selects among the counts too: it is refused as written, before its value
# is. From C++20 it owes its count alone, and its value is what is refused.
shifted_by_bitwise_count='verified int f(int x, int y, int z, int w)
    expects (x >= 0 && x < 2)
    ensures (true)
{
    return x << ((y & z) ^ w);
}'
refuse signed_left_shift_condition c++17 \
    "signed_left_shift_condition.cpp:5:12: error [unsupported-semantics]: verified function 'f' cannot be stated to the formal core: 'x << ((y & z) ^ w)' $shift" \
    <<< "$shifted_by_bitwise_count"
refuse signed_left_shift_value c++20 \
    "signed_left_shift_value.cpp:5:12: error [unsupported-semantics]: verified function 'f' cannot be stated to the formal core: '(x << ((y & z) ^ w))' $shift" \
    <<< "$shifted_by_bitwise_count"

# From C++20 a signed right shift rounds down, which restates its operand four
# times, so a chain of them grows by four at each shift.
for standard in c++20 c++23; do
    refuse "signed_right_shifts_${standard//+/}" "$standard" "'(((((x >> a) >> b) >> c) >> d) >> e)' $shift" <<'CPP'
verified int f(int x, int a, int b, int c, int d, int e)
    expects (a >= 0 && a < 32 && b >= 0 && b < 32 && c >= 0 && c < 32 && d >= 0 && d < 32 && e >= 0 && e < 32)
    ensures (true)
{
    return ((((x >> a) >> b) >> c) >> d) >> e;
}
CPP
done

# Within the bound, under the same caps: three 64-bit operands of `^` verify,
# and the program computes what the contract states.
cat > "$run/within.cpp" <<'CPP'
verified unsigned long long f(unsigned long long x, unsigned long long y, unsigned long long z)
    ensures (result == (x ^ y ^ z))
{
    return x ^ y ^ z;
}

int main() {
    return f(1ull, 2ull, 4ull) == 7ull ? 0 : 1;
}
CPP
capped "$CPPL" -std=c++20 --cppl-trust-report "$run/within.cpp" -o "$run/within" > "$run/within.log" 2>&1 ||
    fail "three operands of '^', within the bound, were not verified" "$run/within.log"
grep -Eq '^Function contracts proven: +1$' "$run/within.log" ||
    fail "the contract within the bound is not reported proven" "$run/within.log"
"$run/within" || fail "the program within the bound does not compute what its contract states"

# A false claim of a member shifted by an unknown count, whose divisor the core
# selects among 32 powers of two: the search for a bound on the quotient fails
# under every case of that selection, within the same cap. Before C++20 the claim
# its twin makes verifies; from C++20 the shift rounds down, which the search
# does not carry through a member.
shifted_member() {
    cat <<CPP
struct Sample { unsigned short value; };
verified void f(Sample& sample, int count)
    expects (sample.value == 0u && count == 1)
    ensures (sample.value == $1)
{
    sample.value = static_cast<unsigned short>(sample.value >> count);
}
CPP
}
for standard in c++17 c++20 c++23; do
    refuse "shifted_member_${standard//+/}" "$standard" \
        "error [kernel-rejection]: return path 'f path 1' does not satisfy its contract" < <(shifted_member 1u)
done
shifted_member 0u > "$run/shifted_member_twin.cpp"
capped "$CPPL" -std=c++17 --cppl-trust-report -c "$run/shifted_member_twin.cpp" -o "$run/shifted_member_twin.o" \
    > "$run/shifted_member_twin.log" 2>&1 ||
    fail "a true claim of a shifted member was not verified" "$run/shifted_member_twin.log"
grep -Eq '^Function contracts proven: +1$' "$run/shifted_member_twin.log" ||
    fail "a true claim of a shifted member is not reported proven" "$run/shifted_member_twin.log"

# A false claim of a bit-field shifted left by an unknown count, whose value
# the core masks to 40 bits: each lemma about a product of two bits restates the
# evidence of the bounds it starts from, so the facts of a few of them once grew
# past 50 GB. Evidence past what a document may hold is not built
# (`kMaxKeptEvidence`, compiler/automation/src/evidence_size.hpp).
shifted_bit_field() {
    cat <<CPP
struct Field { unsigned long long value : 40; };
verified void f(Field& field, long count)
    expects (field.value == 0ull && count == 7l)
    ensures (field.value == $1)
{
    field.value <<= count;
}
CPP
}
for standard in c++17 c++20 c++23; do
    refuse "shifted_bit_field_${standard//+/}" "$standard" \
        "error [kernel-rejection]: return path 'f path 1' does not satisfy its contract" \
        < <(shifted_bit_field 1099511627775ull)
    shifted_bit_field 0ull > "$run/shifted_bit_field_twin.cpp"
    capped "$CPPL" "-std=$standard" --cppl-trust-report -c "$run/shifted_bit_field_twin.cpp" \
        -o "$run/shifted_bit_field_twin.o" > "$run/shifted_bit_field_twin.log" 2>&1 ||
        fail "a true claim of a shifted bit-field was not verified ($standard)" "$run/shifted_bit_field_twin.log"
    grep -Eq '^Function contracts proven: +1$' "$run/shifted_bit_field_twin.log" ||
        fail "a true claim of a shifted bit-field is not reported proven ($standard)" "$run/shifted_bit_field_twin.log"
done

echo 'shift and bitwise terms past the bound are refused before they are built, never by a crash'

#!/usr/bin/env bash
# SPEC: FAILCLOSED-004
#
# Casts and byte views in a verified body (SPEC.md T.12, T.17, T.24, Annex Z.22
# to Z.24). None is modeled, so each is refused by name at the cast or the
# call, reached or not, rather than by whatever its result is then used as: a
# pointer formed to another type proves no alignment, provenance or type
# access, removing `const` grants no permission to write, a downcast owes a
# dynamic type no fact states, and an object's bytes are not its value. An
# unsafe block may still do any of them, and the integer, `void` and
# same-class casts verified code uses stay modeled. The subset rows are
# tests/fixtures/negative/subset/x065, x066, x067 and x149.
set -euo pipefail

CPPL="$1"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/casts.XXXXXX")
unit="$run/casts.cpp"

fail() {
    echo "$1" >&2
    exit 1
}

cat > "$unit" <<'CPP'
#include <bit>
#include <cstring>
#include <string.h>

struct Base {
    unsigned tag;
    virtual ~Base() = default;
};
struct Derived : Base {
    unsigned extra;
};
struct Plain {
    unsigned tag;
};
struct Extended : Plain {
    unsigned extra;
};
CPP

# refused <name> <use> <reason>: the verified function <name> follows on
# stdin. It is refused for <reason>, whose `@` is the number of the first of
# its lines that holds <use>.
expected=()
refused() {
    local name="$1" use="$2" reason="$3" first line column
    first=$(($(wc -l < "$unit") + 1))
    cat >> "$unit"
    line=$(awk -v from="$first" -v name=" $name(" 'NR >= from && index($0, name) { print NR; exit }' "$unit")
    column=$(awk -v at="$line" -v name=" $name(" 'NR == at { print index($0, name) + 1 }' "$unit")
    use=$(awk -v from="$first" -v use="$use" 'NR >= from && index($0, use) { print NR; exit }' "$unit")
    expected+=("casts.cpp:$line:$column: error [unsupported-semantics]: verified function '$name' has a body this implementation cannot state as a value: ${reason//@/$use}")
}

pointer="which forms a pointer to, or a value from, storage of another type: it proves no alignment, provenance or type access (SPEC.md DEFINEDBEHAVIOR-012, EDGECASE-023)"
downcast="a downcast: the dynamic type it requires of the object is not modeled (SPEC.md DEFINEDBEHAVIOR-017)"
bytes="an object's bytes are not its value (SPEC.md DEFINEDBEHAVIOR-024, EDGECASE-024)"

# SPEC: DEFINEDBEHAVIOR-012, EDGECASE-023
# A pointer or reference to storage as another type, however it is formed.
refused reinterpreted 'reinterpret_cast' "a reinterpret_cast at line @: the pointer or reference it forms proves no alignment, provenance or type access (SPEC.md DEFINEDBEHAVIOR-012, EDGECASE-023)" <<'CPP'
verified int reinterpreted(const unsigned& x)
    ensures (true)
{
    const int& y = reinterpret_cast<const int&>(x);
    return y;
}

CPP
refused c_style_pointer '(const int*)p' "a cast from 'const unsigned int *' to 'const int *' at line @, $pointer" <<'CPP'
verified unsigned c_style_pointer(const unsigned* p)
    expects (readable(p))
    ensures (true)
{
    const int* q = (const int*)p;
    return *p;
}

CPP
refused from_integer '(const unsigned*)address' "a cast from 'unsigned long' to 'const unsigned int *' at line @, $pointer" <<'CPP'
verified unsigned from_integer(unsigned long address)
    ensures (true)
{
    if (address == 0ul) {
        return 0u;
    }
    const unsigned* p = (const unsigned*)address;
    return 1u;
}

CPP
refused to_integer '(unsigned long)p' "a cast from 'const unsigned int *' to 'unsigned long' at line @, $pointer" <<'CPP'
verified unsigned long to_integer(const unsigned* p)
    ensures (true)
{
    return (unsigned long)p;
}

CPP

# SPEC: EDGECASE-022
# Removing const, even where the object written was never const.
refused unconst 'const_cast' "a const_cast at line @: removing const grants no permission to write the object (SPEC.md EDGECASE-022)" <<'CPP'
verified unsigned unconst(const unsigned& x)
    ensures (true)
{
    unsigned& w = const_cast<unsigned&>(x);
    w = 1u;
    return 0u;
}

CPP

# SPEC: DEFINEDBEHAVIOR-017
# A dynamic type tested or assumed: dynamic_cast, and a downcast by
# static_cast or a C-style cast, of a reference and of a pointer.
refused tested 'dynamic_cast' "a dynamic_cast at line @: the dynamic type it tests is not modeled (SPEC.md DEFINEDBEHAVIOR-017)" <<'CPP'
verified unsigned tested(const Base& base)
    ensures (result <= 1u)
{
    if (dynamic_cast<const Derived*>(&base) != nullptr) {
        return 1u;
    }
    return 0u;
}

CPP
refused narrowed 'static_cast<const Extended&>' "a cast from 'const Plain' to 'const Extended' at line @, $downcast" <<'CPP'
verified unsigned narrowed(const Plain& plain)
    ensures (true)
{
    return static_cast<const Extended&>(plain).extra;
}

CPP
refused narrowed_pointer 'static_cast<const Extended*>' "a cast from 'const Plain *' to 'const Extended *' at line @, $downcast" <<'CPP'
verified unsigned narrowed_pointer(const Plain* plain)
    expects (readable(plain))
    ensures (true)
{
    return static_cast<const Extended*>(plain)->extra;
}

CPP
refused narrowed_c_style '(const Extended&)plain' "a cast from 'const Plain' to 'const Extended' at line @, $downcast" <<'CPP'
verified unsigned narrowed_c_style(const Plain& plain, bool take)
    ensures (true)
{
    if (take) {
        return ((const Extended&)plain).extra;
    }
    return plain.tag;
}

CPP

# SPEC: DEFINEDBEHAVIOR-024, EDGECASE-024
# Bytes copied, compared or reinterpreted, through std, the C library and the
# compiler's builtins.
refused copied 'std::memcpy' "it calls 'memcpy' at line @, which reads or writes an object's bytes: $bytes" <<'CPP'
verified unsigned copied(unsigned x)
    ensures (true)
{
    unsigned y = 0u;
    std::memcpy(&y, &x, sizeof x);
    return y;
}

CPP
refused copied_c '    memmove(' "it calls 'memmove' at line @, which reads or writes an object's bytes: $bytes" <<'CPP'
verified unsigned copied_c(unsigned x)
    ensures (true)
{
    unsigned y = 0u;
    memmove(&y, &x, sizeof x);
    return y;
}

CPP
refused compared_bytes 'std::memcmp' "it calls 'memcmp' at line @, which reads or writes an object's bytes: $bytes" <<'CPP'
verified bool compared_bytes(unsigned x, unsigned y)
    ensures (true)
{
    return std::memcmp(&x, &y, sizeof x) == 0;
}

CPP
refused bits 'std::bit_cast' "it calls 'bit_cast' at line @, which reads or writes an object's bytes: $bytes" <<'CPP'
verified unsigned bits(int x)
    ensures (true)
{
    return std::bit_cast<unsigned>(x);
}

CPP
refused builtin_bits '__builtin_bit_cast' "a bit cast at line @: $bytes" <<'CPP'
verified unsigned builtin_bits(int x)
    ensures (true)
{
    return __builtin_bit_cast(unsigned, x);
}

CPP
refused builtin_copy '__builtin_memcpy' "it calls '__builtin_memcpy' at line @, which reads or writes an object's bytes: $bytes" <<'CPP'
verified unsigned builtin_copy(unsigned x)
    ensures (true)
{
    unsigned y = 0u;
    __builtin_memcpy(&y, &x, sizeof x);
    return y;
}

CPP

echo 'int main() { return 0; }' >> "$unit"
log="$run/casts.log"
status=0
(cd "$run" && "$CPPL" -std=c++20 -c casts.cpp -o casts.o) > "$log" 2>&1 || status=$?
# A refusal is an ordinary failure; a crash or a missing tool is not one.
[ "$status" -eq 1 ] || { cat "$log" >&2; fail "the unit ended with status $status, not a refusal"; }
[ ! -e "$run/casts.o" ] || fail "an object was written for the unit"
if grep -qE 'PROVEN|C\+\+L Trust Report' "$log"; then
    cat "$log" >&2
    fail "the unit was described as proven"
fi
for diagnostic in "${expected[@]}"; do
    grep -qxF -- "$diagnostic" "$log" || { cat "$log" >&2; fail "not refused for the stated reason: $diagnostic"; }
done
errors=$(grep -c 'error \[' "$log")
[ "$errors" -eq "${#expected[@]}" ] || { cat "$log" >&2; fail "$errors errors for ${#expected[@]} refused cases"; }

# The casts verified code uses are modeled, and an unsafe block may cast.
cat > "$run/kept.cpp" <<'CPP'
struct Plain {
    unsigned tag;
};

verified unsigned kept(unsigned short x, Plain p, const unsigned& y)
    expects (x < 100u)
    ensures (result == 2u * x + p.tag)
{
    Plain q = static_cast<Plain&&>(p);
    unsafe {
        const_cast<unsigned&>(y) = 1u;
    }
    return (unsigned char)x + static_cast<unsigned>(x) + q.tag;
}

int main() {
    unsigned y = 0u;
    return kept(2, Plain{3u}, y) == 7u && y == 1u ? 0 : 1;
}
CPP
(cd "$run" && "$CPPL" -std=c++20 kept.cpp -o kept) > "$run/kept.log" 2>&1 || { cat "$run/kept.log" >&2; fail "kept was refused"; }
"$run/kept" || fail "kept did not run to what its contract states"

echo "${#expected[@]} casts and byte views were refused by name, and the casts verified code uses were kept"

#!/usr/bin/env bash
# SPEC: CONTRACT-024 VERIFIED-046
# A pointer parameter read in a clause is the pointer value: the top-level
# const a clause's parameter carries is dropped by the read, as C++ drops it.
# A member read through the pointer in a clause has no modeled value yet and
# is refused by name, never admitted.
set -euo pipefail
CPPL="$1"
WORK="$3"
RECHECK="$5"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/pointer-clauses.XXXXXX")

cat > "$run/tested.cpp" <<'CPP'
struct Cell { int ready; };

verified bool missing(const Cell* p)
    ensures (result == (p == nullptr))
{
    return p == nullptr;
}

verified bool absent(const Cell* const p)
    expects (p != nullptr ==> readable(p))
    ensures (p != nullptr ==> !result)
{
    return p == nullptr;
}

int main() {
    Cell cell{3};
    return missing(&cell) || absent(&cell) || !missing(nullptr) ? 1 : 0;
}
CPP

for standard in c++17 c++20 c++23; do
    if ! "$CPPL" "-std=$standard" "$run/tested.cpp" -o "$run/tested-$standard" \
        "--cppl-emit-evidence=$run/tested-$standard.ev" > "$run/tested-$standard.log" 2>&1; then
        echo "tested.cpp was refused ($standard)" >&2
        cat "$run/tested-$standard.log" >&2
        exit 1
    fi
    "$RECHECK" "$run/tested-$standard.ev" > "$run/tested-$standard.recheck"
    grep -Eq ' 0 rejected of 2 obligations' "$run/tested-$standard.recheck"
    "$run/tested-$standard"
done

cat > "$run/member.cpp" <<'CPP'
struct Cell { int ready; };

verified int peek(const Cell* p)
    expects (p != nullptr ==> readable(p))
    ensures (p != nullptr ==> result == p->ready)
{
    if (p == nullptr) {
        return 0;
    }
    return p->ready;
}

int main() {
    Cell cell{3};
    return peek(&cell) == 3 ? 0 : 1;
}
CPP
if "$CPPL" -std=c++20 "$run/member.cpp" -o "$run/member" > "$run/member.log" 2>&1; then
    echo "a member read through a pointer in a clause was accepted" >&2
    exit 1
fi
grep -Eq "member\.cpp:5:[0-9]+: error .*the postcondition of verified function 'peek' is not modeled by this implementation: member access is not modeled" "$run/member.log"
if grep -Eq "implicit conversion|legacy|migration|deprecated" "$run/member.log"; then
    cat "$run/member.log" >&2
    exit 1
fi
test ! -e "$run/member"

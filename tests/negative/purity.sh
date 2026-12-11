#!/usr/bin/env bash
# What purity admits (SPEC.md 7, Annex V.1 and V.6). A pure function's value is
# a function of its arguments, so a read through a reference parameter is the
# value the argument had at the call, which a body that changes it between two
# calls sees change. A pure function reading through, or comparing, a raw
# pointer, and one whose definition the unit does not hold, is not available
# to reasoning. A `verified pure` function owes both its contract and its
# purity, and a pure member function is refused where it is declared.
set -euo pipefail

CPPL="$1"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/purity.XXXXXX")

fail() {
    echo "$1" >&2
    exit 1
}

# refuse <name> <where> <diagnostic>: the unit <name> follows on stdin. It is
# refused, and its only error is <diagnostic>, at the first place it holds
# <where>.
refuse() {
    local name="$1" where="$2" diagnostic="$3" status=0 location errors
    cat > "$run/$name.cpp"
    location=$(awk -v text="$where" 'index($0, text) { print NR ":" index($0, text); exit }' "$run/$name.cpp")
    (cd "$run" && "$CPPL" -std=c++20 -c "$name.cpp" -o "$name.o") > "$run/$name.log" 2>&1 || status=$?
    [ "$status" -eq 1 ] || { cat "$run/$name.log" >&2; fail "$name ended with status $status, not a refusal"; }
    [ ! -e "$run/$name.o" ] || fail "an object was written for $name"
    grep -qxF -- "$name.cpp:$location: error [$diagnostic" "$run/$name.log" ||
        { cat "$run/$name.log" >&2; fail "$name was not refused for the stated reason: $diagnostic"; }
    errors=$(grep -c 'error \[' "$run/$name.log")
    [ "$errors" -eq 1 ] || { cat "$run/$name.log" >&2; fail "$name: $errors errors, not one"; }
}

# SPEC: PURE-004
# A raw pointer value does not make what is read through it, or the pointer
# itself, a function of the call's arguments.
refuse pointer_read 'deref(p))' "unsupported-semantics]: verified function 'read' cannot be stated to the formal core: 'deref' is not available to the formal core as a definition" <<'CPP'
pure int deref(const int* p)
{
    return *p;
}

verified int read(const int* p)
    expects (readable(p))
    ensures (result == deref(p))
{
    return *p;
}

int main() { return 0; }
CPP
refuse pointer_identity 'same(p, p))' "unsupported-semantics]: verified function 'identical' cannot be stated to the formal core: 'same' is not available to the formal core as a definition" <<'CPP'
pure bool same(const int* p, const int* q)
{
    return p == q;
}

verified bool identical(const int* p)
    ensures (result == same(p, p))
{
    return true;
}

int main() { return 0; }
CPP

# SPEC: PURE-006
# A pure declaration whose definition the unit does not hold is unchecked, so
# it is not reasoned with.
refuse undefined 'hidden(x))' "unsupported-semantics]: verified function 'uses' cannot be stated to the formal core: 'hidden' is not available to the formal core as a definition" <<'CPP'
pure int hidden(int x);

verified int uses(int x)
    ensures (result == hidden(x))
{
    return hidden(x);
}

int main() { return 0; }
CPP

# SPEC: INTERACT-001, INTERACT-002
# A `verified pure` function owes its purity, refused here at the write of
# storage that is not its own, and its contract, refused by the kernel.
refuse impure 'bump(' "unsupported-semantics]: verified function 'bump' has a body this implementation cannot state as a value: 'counter' has static storage and is not a constant: any code with access to it may change it, another thread's included, so no value read from it is stable without a thread model, which is not modeled (SPEC.md E.19, CONCUR-002, CONSTRUCT-108)" <<'CPP'
int counter = 0;

verified pure int bump(int x)
    ensures (result == x)
{
    ++counter;
    return x;
}

int main() { return 0; }
CPP
refuse false_claim 'x + 1;' "kernel-rejection]: return path 'inc path 1' does not satisfy its contract" <<'CPP'
verified pure int inc(int x)
    expects (x < 100)
    ensures (result == x + 2)
{
    return x + 1;
}

int main() { return 0; }
CPP

# SPEC: INTERACT-009
# `const` alone is not purity, and a pure member function is not admitted.
refuse const_member 'pure int get' "unsupported-semantics]: 'pure' is applied outside namespace scope" <<'CPP'
struct Reading {
    int v;
    pure int get() const { return v; }
};

int main() { return 0; }
CPP
refuse const_member_counting 'pure int get' "unsupported-semantics]: 'pure' is applied outside namespace scope" <<'CPP'
struct Reading {
    mutable int calls;
    int v;
    pure int get() const
    {
        ++calls;
        return v;
    }
};

int main() { return 0; }
CPP

# SPEC: PURE-003, INTERACT-001
# A pure function reading through a reference parameter reads the argument's
# value at the call: a body that changes it between two calls is proven to see
# the change. A `verified pure` function is reasoned with through its contract.
cat > "$run/kept.cpp" <<'CPP'
pure int get(const int& r)
{
    return r;
}

verified int step(int x)
    expects (x < 100 && x > -100)
    ensures (result == 1 && get(x) == x)
{
    int y = x;
    int before = get(y);
    y = y + 1;
    int after = get(y);
    return after - before;
}

verified pure int inc(int x)
    expects (x < 100)
    ensures (result == x + 1)
{
    return x + 1;
}

verified int twice_inc(int x)
    expects (x < 50)
    ensures (result == x + 2)
{
    return inc(x) + 1;
}

int main() {
    return step(3) == 1 && twice_inc(1) == 3 ? 0 : 1;
}
CPP
(cd "$run" && "$CPPL" -std=c++20 kept.cpp -o kept --cppl-trust-report) > "$run/kept.log" 2>&1 ||
    { cat "$run/kept.log" >&2; fail "kept was refused"; }
grep -Eq "^Function contracts proven: +3$" "$run/kept.log" || { cat "$run/kept.log" >&2; fail "kept is not proven"; }
"$run/kept" || fail "kept did not run to what its contracts state"

echo "pure functions read only what their arguments fix, and verified pure functions owe both"

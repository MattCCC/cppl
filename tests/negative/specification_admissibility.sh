#!/usr/bin/env bash
# What a specification may say (SPEC.md 4, 49, Annex U). It is evaluated for
# its value alone: an assignment, a compound assignment, an increment or a
# decrement in a contract or a loop clause is refused by name, and a call of a
# function that is not pure is refused where it is stated. A literal means the
# value C++ gives it, and an operation on literals that C++ leaves undefined
# defines no proposition. A global is read only when it is a constant. `self`
# is the refined value only in a refinement predicate; elsewhere it is an
# ordinary name. A proof is erased, so runtime code cannot compare, measure or
# take the address of one.
set -euo pipefail

CPPL="$1"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/specification-admissibility.XXXXXX")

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

effect() {
    echo "it writes '$1' with '$2' at line $3, and evaluating a specification has no side effects (SPEC.md DOMAIN-004)"
}

# SPEC: DOMAIN-004
# A side effect in a precondition, a postcondition and a loop invariant, and a
# call of a function that is not pure.
refuse incremented 'expects' "unsupported-semantics]: the precondition of verified function 'f' is not modeled by this implementation: $(effect x ++ 2)" <<'CPP'
verified int f(int x)
    expects (x++ > 0)
    ensures (true)
{
    return x;
}

int main() { return 0; }
CPP
refuse assigned 'ensures' "unsupported-semantics]: the postcondition of verified function 'f' is not modeled by this implementation: $(effect x = 2)" <<'CPP'
verified int f(int x)
    ensures ((x = 1) > 0)
{
    return x;
}

int main() { return 0; }
CPP
refuse invariant_updated 'count(' "unsupported-semantics]: verified function 'count' has a body this implementation cannot state as a value: $(effect i += 7)" <<'CPP'
verified unsigned count(unsigned n)
    expects (n < 1000u)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant ((i += 0u) <= n)
        decreases (n - i)
    {
        i = i + 1u;
    }
    return i;
}

int main() { return 0; }
CPP
refuse impure_call 'g(x))' "unsupported-semantics]: verified function 'f' cannot be stated to the formal core: 'g' is not available to the formal core as a definition" <<'CPP'
int g(int x) { return x; }

verified int f(int x)
    ensures (result == g(x))
{
    return x;
}

int main() { return 0; }
CPP

# A Law's proposition and a proof's are specifications too: one that would
# write is refused by the write, not left unresolved.
refuse law_assigned 'bumped(' "unsupported-semantics]: the proposition of law 'bumped' is not modeled by this implementation: $(effect x += 1)" <<'CPP'
law bumped(int x) proves ((x += 1) > x);

int main() { return 0; }
CPP
refuse law_set 'setter(' "unsupported-semantics]: the proposition of law 'setter' is not modeled by this implementation: $(effect x = 1)" <<'CPP'
law setter(unsigned x) proves ((x = 1u) == 1u);

int main() { return 0; }
CPP
refuse proof_incremented 'stepped(' "unsupported-semantics]: the proposition of proof 'stepped' is not modeled by this implementation: $(effect x ++ 2)" <<'CPP'
proof stepped(unsigned x)
    proves (x++ >= x)
{
    refl;
}

int main() { return 0; }
CPP

# A quantified proposition is read as the formula it states rather than as a
# C++ condition, and a write inside its body is refused the same way.
refuse law_quantified 'grows(' "unsupported-semantics]: the proposition of law 'grows' is not modeled by this implementation: $(effect y += 2)" <<'CPP'
law grows(unsigned x)
    proves (forall (unsigned y) { (y += x) >= 0u });

int main() { return 0; }
CPP
refuse proof_quantified 'sets(' "unsupported-semantics]: the proposition of proof 'sets' is not modeled by this implementation: $(effect y = 2)" <<'CPP'
proof sets(unsigned x)
    proves (forall (unsigned y) { (y = x) == x })
{
    refl;
}

int main() { return 0; }
CPP

# SPEC: ADMISSIBLE-001
# An operation on literals that overflows defines no proposition, and a literal
# is the value C++ converts it to, not another.
refuse literal_overflow '0;' "proof-failure]: verified function 'f' does not satisfy its contract" <<'CPP'
verified int f()
    ensures (result == 2147483647 + 1)
{
    return 0;
}

int main() { return 0; }
CPP
refuse literal_converted '4294967295u;' "proof-failure]: verified function 'f' does not satisfy its contract" <<'CPP'
verified unsigned f()
    ensures (result == -2)
{
    return 4294967295u;
}

int main() { return 0; }
CPP

# SPEC: ADMISSIBLE-004
# A global that may change has no value a clause can read.
refuse global_read 'limit)' "unsupported-semantics]: the precondition of verified function 'f' is not modeled by this implementation: 'limit' has static storage and is not a constant: any code with access to it may change it, another thread's included, so no value read from it is stable without a thread model, which is not modeled (SPEC.md E.19, CONCUR-002, CONSTRUCT-108)" <<'CPP'
int limit = 10;

verified int f(int x)
    expects (x < limit)
    ensures (result == x)
{
    return x;
}

int main() { return 0; }
CPP

# SPEC: ADMISSIBLE-015, EDGECASE-073
# Outside a refinement predicate, `self` is not the refined value.
refuse self_in_contract 'self ==' "cpp-semantic]: use of undeclared identifier 'self'" <<'CPP'
verified int f(int x)
    ensures (self == x)
{
    return x;
}

int main() { return 0; }
CPP
refuse self_in_law 'self >' "cpp-semantic]: use of undeclared identifier 'self'" <<'CPP'
law positive_self(int x)
    proves (self > 0);

int main() { return 0; }
CPP

# SPEC: IRRELEVANCE-001
# A proof is not runtime state: runtime code cannot take its address, compare
# it or measure it.
proof_used() {
    refuse "$1" "$3" "cpp-semantic]: use of undeclared identifier 'trivially'" <<CPP
law trivially(int x)
    proves (x == x)
{
    exact refl(x);
}

int main() {
    return ($2) ? 0 : 1;
}
CPP
}
proof_used proof_address '&trivially != nullptr' 'trivially !='
proof_used proof_compared 'trivially == 0' 'trivially =='
proof_used proof_measured 'sizeof(trivially) > 0' 'trivially)'

# SPEC: ADMISSIBLE-001, ADMISSIBLE-004, ADMISSIBLE-015
# What is admitted: literals of every type with the value C++ gives them, a
# constant global, and `self` as an ordinary parameter name.
cat > "$run/kept.cpp" <<'CPP'
constexpr int limit = 10;

verified unsigned all_ones()
    ensures (result == -1)
{
    return 4294967295u;
}

verified unsigned long long widest()
    ensures (result == 18446744073709551615ull)
{
    return 18446744073709551615ull;
}

verified long long lowest()
    ensures (result == -9223372036854775807ll - 1ll)
{
    return -9223372036854775807ll - 1ll;
}

verified int bounded(int x)
    expects (x < limit)
    ensures (result < 10)
{
    return x;
}

verified int named(int self)
    ensures (result == self)
{
    return self;
}

int main() {
    return all_ones() == 4294967295u && bounded(1) == 1 && named(2) == 2 && lowest() < 0 && widest() > 0u ? 0 : 1;
}
CPP
(cd "$run" && "$CPPL" -std=c++20 kept.cpp -o kept --cppl-trust-report) > "$run/kept.log" 2>&1 ||
    { cat "$run/kept.log" >&2; fail "kept was refused"; }
grep -Eq "^Function contracts proven: +5$" "$run/kept.log" || { cat "$run/kept.log" >&2; fail "kept is not proven"; }
"$run/kept" || fail "kept did not run to what its contracts state"

echo "specifications are side-effect free, literal-exact, constant-reading and proof-blind at run time"

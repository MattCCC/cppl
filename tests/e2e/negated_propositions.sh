#!/usr/bin/env bash
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/negated-propositions.XXXXXX")
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/negated_propositions.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    grep -Eq '^Laws proven: +7$' "$run/report"
    grep -Eq '^Proof declarations proven: +1$' "$run/report"
    grep -Eq '^Function contracts proven: +4$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    test "$("$run/program")" = '4 1 6'
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    test "$("$run/erased")" = '4 1 6'
done

reject() {
    local name="$1" expected="$2"
    cat > "$run/$name.cpp"
    echo 'int main() { return 0; }' >> "$run/$name.cpp"
    if "$CPPL" -std=c++17 "$run/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1; then
        echo "an invalid negated proposition was accepted: $name" >&2
        exit 1
    fi
    test ! -e "$run/$name"
    if ! grep -qF -- "$expected" "$run/$name.log"; then
        echo "$name was not refused for the reason it fails" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

reject equal_values "law 'wrong' is not proven" <<'CPP'
law wrong(unsigned x, unsigned y) proves (!Eq<unsigned>(x, y));
CPP
reject every_value "law 'wrong' is not proven" <<'CPP'
law wrong(unsigned n) expects (n == 4294967295u) proves (!(forall (unsigned i) { i <= n }));
CPP
reject a_witness "law 'wrong' is not proven" <<'CPP'
law wrong(unsigned n) proves (!(exists (unsigned i) { i < n }));
CPP
reject one_side "law 'wrong' is not proven" <<'CPP'
law wrong(unsigned x) expects (x > 0u) proves (!(Eq<unsigned>(x, 0u) || x == 1u));
CPP
reject a_negated_premise "law 'wrong' is not proven" <<'CPP'
law wrong(unsigned x, unsigned y) expects (!Eq<unsigned>(x, y)) proves (x < y);
CPP
reject a_caller "call-site precondition for 'wrong -> pick' is not proven" <<'CPP'
verified unsigned pick(unsigned a, unsigned b) expects (!Eq<unsigned>(a, b)) ensures (true) { return a; }
verified unsigned wrong(unsigned a) ensures (true) { return pick(a, a); }
CPP
reject a_capability "never under '!' (SPEC.md MEM-028)" <<'CPP'
verified int read(int* p) expects (!readable(p)) ensures (true) { return 0; }
CPP
reject in_an_argument "'Eq<T>(a, b)' stands whole" <<'CPP'
pure unsigned g(unsigned x) { return x; }
law wrong(unsigned x) proves (g(!Eq<unsigned>(x, x)) == x);
CPP
reject no_binder "exists requires at least one binder" <<'CPP'
law wrong(unsigned x) proves (!(exists () { x == x }));
CPP

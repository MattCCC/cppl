#!/usr/bin/env bash
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/applied-proofs.XXXXXX")
for standard in c++17 c++20 c++23; do
    "$CPPL" "-std=$standard" "$FIXTURES/applied_proofs.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    grep -Eq '^Proof declarations proven: +9$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    test "$("$run/program")" = '3 7'
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    test "$("$run/erased")" = '3 7'
done

reject() {
    local name="$1" expected="$2"
    cat > "$run/$name.cpp"
    echo 'int main() { return 0; }' >> "$run/$name.cpp"
    if "$CPPL" -std=c++17 "$run/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1; then
        echo "evidence was applied to a goal it does not conclude: $name" >&2
        exit 1
    fi
    test ! -e "$run/$name"
    if ! grep -qF -- "$expected" "$run/$name.log"; then
        echo "$name was not refused for the reason it fails" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

# A premise alone names `b`, so nothing in the goal decides it.
reject undecided_argument \
    "the conclusion of 'through' cannot be applied to what proof 'wrong' claims: the goal does not decide argument 2 of those left out" <<'CPP'
proof through(unsigned a, unsigned b, unsigned c) proves (a == b -> b == c -> a == c) {
    assume h : a == b;
    assume k : b == c;
    rewrite h;
    exact k;
}
proof wrong(unsigned x, unsigned z) proves (x == z -> x == z) {
    assume h : x == z;
    apply through;
    exact h;
}
CPP
reject another_conclusion "at the arguments the goal decides it concludes" <<'CPP'
pure unsigned identity(unsigned x) { return x; }
proof zero_kept(unsigned x) proves (x == 0u -> identity(x) == 0u) {
    assume h : x == 0u;
    rewrite h;
    refl;
}
proof wrong(unsigned y) proves (y == 0u -> identity(y) == 1u) {
    assume h : y == 0u;
    apply zero_kept;
    exact h;
}
CPP
reject premise_left_open "proof 'wrong' leaves a goal open" <<'CPP'
pure unsigned identity(unsigned x) { return x; }
proof zero_kept(unsigned x) proves (x == 0u -> identity(x) == 0u) {
    assume h : x == 0u;
    rewrite h;
    refl;
}
proof wrong(unsigned y) proves (identity(y) == 0u) {
    apply zero_kept;
}
CPP

echo 'arguments left out of applied evidence are read off the goal'

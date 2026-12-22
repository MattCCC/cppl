#!/usr/bin/env bash
# SPEC: LAW-005, LAW-006, LAW-008, ERASE-005
#
# Laws and proofs declared in a class (`fixtures/class_laws.cpp`): each is
# stated of every object of the class, through `this` and member lookup, and
# erases whole. Each refused program below differs from one that holds in one
# thing.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/class-laws.XXXXXX")
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/class_laws.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    grep -Eq '^Laws proven: +7$' "$run/report"
    grep -Eq '^ +by a written proof: +2$' "$run/report"
    grep -Eq '^Proof declarations proven: +2$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    test "$("$run/program")" = "7 3"
    # No Law, proof or generated member is in the class the program runs.
    if grep -Eq '__cppl_|one_object|reads_again|any_mode' "$run/runtime.cpp"; then
        echo "a class-scope Law reached the runtime program ($standard)" >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    test "$("$run/erased")" = "7 3"
done

reject() {
    local name="$1" expected="$2"
    {
        echo 'pure unsigned kept(unsigned x) { return x; }'
        cat
        echo 'int main() { return 0; }'
    } > "$run/$name.cpp"
    if "$CPPL" -std=c++17 "$run/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1; then
        echo "a class-scope Law was accepted: $name" >&2
        exit 1
    fi
    test ! -e "$run/$name"
    if ! grep -qF -- "$expected" "$run/$name.log"; then
        echo "$name was not refused for the reason it fails" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

# Stated of every object, so one object of the class refutes it.
reject some_object "law 'wrong' is not proven" <<'CPP'
struct Gauge {
    unsigned reading;
    law wrong() proves (kept(reading) == 0u);
};
CPP
# Applying a law states what it claims of this object, and grants nothing.
reject another_member "law 'wrong' is not proven" <<'CPP'
struct Gauge {
    unsigned reading;
    unsigned limit;
    law is_zero(unsigned x) expects (x == 0u) proves (kept(x) == 0u);
    law wrong() proves (reading == 0u ==> limit == 0u);
};
CPP
reject applies_itself "it applies law 'loop', which is not stated to the formal core before it" <<'CPP'
struct Gauge {
    unsigned reading;
    law loop() proves (reading == 0u ==> loop());
};
CPP
# A class is complete in its members' bodies, where C++ finds a later member:
# a law declared later is found by neither.
reject through_another_law "use of undeclared identifier 'second'" <<'CPP'
struct Gauge {
    unsigned reading;
    law first() proves (second());
    law second() proves (first());
};
CPP
reject object_of_another_class "proof 'is_kept' is stated of an object of class 'Gauge'" <<'CPP'
struct Gauge {
    unsigned reading;
    proof is_kept() proves (kept(reading) == reading) { refl; }
};
struct Other {
    unsigned reading;
    proof taken() proves (kept(reading) == reading) { exact is_kept(); }
};
CPP
reject no_object "proof 'is_kept' is stated of an object of class 'Gauge'" <<'CPP'
struct Gauge {
    unsigned reading;
    proof is_kept() proves (kept(reading) == reading) { refl; }
};
proof taken(unsigned reading) proves (kept(reading) == reading) { exact is_kept(); }
CPP
reject writes_the_object "evaluating a specification has no side effects" <<'CPP'
struct Gauge {
    unsigned reading;
    law wrong() proves (++(const_cast<Gauge*>(this)->reading) == 1u);
};
CPP
reject found_by_ordinary_lookup "no member named 'own' in 'Gauge'" <<'CPP'
struct Gauge {
    unsigned reading;
    law own() proves (reading == reading);
};
bool asked(const Gauge& gauge) { return gauge.own(); }
CPP
reject both_uses "'own' names a law of this class, and is written here both as an application and as a value" <<'CPP'
struct Gauge {
    unsigned reading;
    law own(unsigned x) proves (x == x);
    law wrong(unsigned own) proves (own == own && own(0u));
};
CPP
reject class_template "law 'own' is declared in a class template" <<'CPP'
template <class T> struct Gauge {
    T reading;
    law own() proves (reading == reading);
};
CPP
reject in_a_block "law 'own' is declared outside namespace scope and class scope" <<'CPP'
void block() {
    struct Gauge {
        unsigned reading;
        law own() proves (reading == reading);
    };
}
CPP

echo 'laws declared in a class checked'

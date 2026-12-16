#!/usr/bin/env bash
# SPEC: LAW-002, LAW-003, PROOFSRC-005, PROOFSRC-007, TRUSTED-007, TRUSTED-009
#
# A law named as evidence is evidence only where something proves it, only for
# what it states, and only where the name denotes one thing.
set -euo pipefail

CPPL="$1"
WORK="$3"

# shellcheck source=../support/parallel.sh
source "$(dirname "$0")/../support/parallel.sh"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/named-laws.XXXXXX")

# refused <name> <message>: the unit <name>.cpp is refused with <message>, leaves
# no object and describes nothing as proven.
refused() {
    local name="$1" expected="$2"
    if "$CPPL" -std=c++20 -c "$run/$name.cpp" -o "$run/$name.o" --cppl-trust-report > "$run/$name.log" 2>&1; then
        echo "$name was accepted" >&2
        exit 1
    fi
    if [ -e "$run/$name.o" ]; then
        echo "$name left an object" >&2
        exit 1
    fi
    if ! grep -Fq -- "$expected" "$run/$name.log"; then
        echo "$name was not refused for the reason it fails" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

# reject <name> <message>: the unit on standard input, after the function every
# one of them is about.
reject() {
    {
        echo 'pure unsigned reading(unsigned x) { return x; }'
        cat
    } > "$run/$1.cpp"
    case_run refused "$1" "$2"
}

cases_begin "$run/cases"

# Stating a law proves nothing, whichever statement names it.
reject unproven_exact "law 'seven' is not proven, so proof 'uses' has no evidence" <<'CPP'
law seven(unsigned x) proves (reading(x) == 7u);
proof uses(unsigned y) proves (reading(y) == 7u) { exact seven(y); }
CPP
reject unproven_rewrite "law 'seven' is not proven, so proof 'uses' has no evidence" <<'CPP'
law seven(unsigned x) proves (reading(x) == 7u);
proof uses(unsigned y) proves (reading(y) + 1u == 8u) { rewrite seven(y); refl; }
CPP
reject unproven_contradiction "law 'seven' is not proven, so proof 'uses' has no evidence" <<'CPP'
law seven(unsigned x) proves (reading(x) == 7u);
proof uses(unsigned y) proves (y == 4u) { contradiction seven(3u); }
CPP
reject unproven_let "law 'seven' is not proven, so proof 'uses' has no evidence" <<'CPP'
law seven(unsigned x) proves (reading(x) == 7u);
proof uses(unsigned y) proves (reading(y) == 7u) { let h : reading(y) == 7u = seven(y); exact h; }
CPP
# A trusted law states nothing for a law it does not prove: naming the law is not
# naming the assumption.
reject assumption_not_supplied "law 'seven' is not proven, so proof 'uses' has no evidence" <<'CPP'
trusted law assumed(unsigned x) proves (reading(x) == 7u);
law seven(unsigned x) proves (reading(x) == 7u);
proof uses(unsigned y) proves (reading(y) == 7u) { exact seven(y); }
CPP
# The proof of one instance is no proof of the law.
reject instance_for_the_law "law 'zero_only' is not proven, so proof 'uses' has no evidence" <<'CPP'
law zero_only(unsigned x) proves (reading(x) == 0u);
proof at_zero() proves (zero_only(0u)) { refl; }
proof uses(unsigned y) proves (reading(y) == 0u) { exact zero_only(y); }
CPP
# A proof that fails leaves its law, and whatever names it, without evidence.
reject refused_proof "law 'seven' is not proven, so proof 'uses' has no evidence" <<'CPP'
law seven(unsigned x) proves (reading(x) == 7u);
proof wrong(unsigned x) proves (seven(x)) { exact missing(x); }
proof uses(unsigned y) proves (reading(y) == 7u) { exact seven(y); }
CPP

# Nothing is evidence of itself, alone, through a proof or through another law.
reject itself "law 'seven' is not proven, so proof 'closes' has no evidence" <<'CPP'
law seven(unsigned x) proves (reading(x) == 7u);
proof closes(unsigned x) proves (seven(x)) { exact seven(x); }
CPP
reject itself_through_a_proof "depends on itself through the proofs it uses" <<'CPP'
law seven(unsigned x) proves (reading(x) == 7u);
proof closes(unsigned x) proves (seven(x)) { exact between(x); }
proof between(unsigned x) proves (reading(x) == 7u) { exact seven(x); }
CPP
reject each_other "depends on itself through the proofs it uses" <<'CPP'
law seven(unsigned x) proves (reading(x) == 7u);
law again(unsigned x) proves (reading(x) == 7u);
proof one(unsigned x) proves (seven(x)) { exact again(x); }
proof two(unsigned x) proves (again(x)) { exact seven(x); }
CPP

# A proven law is evidence for what it states and for nothing stronger, and its
# premise is owed where it is applied.
reject stronger "'kept' does not prove what proof 'uses' claims" <<'CPP'
law kept(unsigned x) proves (reading(x) == x);
proof uses(unsigned y) proves (reading(y) == 0u) { exact kept(y); }
CPP
reject premise_owed "proof 'uses' does not establish what it claims" <<'CPP'
law bounded(unsigned x) expects (x == 3u) proves (reading(x) + 1u == 4u);
proof uses(unsigned y) proves (reading(y) + 1u == 4u) { apply bounded(y); refl; }
CPP

# A name that denotes more than one thing is never resolved by preference.
reject law_and_proof "'shared' names more than one proof or law" <<'CPP'
law shared(unsigned x) proves (reading(x) == x);
proof shared(unsigned x, unsigned y) proves (x + y == y + x) { refl; }
proof uses(unsigned z) proves (reading(z) == z) { exact shared(z); }
CPP
reject two_laws "'shared' names more than one proof or law" <<'CPP'
namespace first { law shared(unsigned x) proves (reading(x) == x); }
namespace second { law shared(unsigned x) proves (x + 0u == x); }
proof uses(unsigned z) proves (reading(z) == z) { exact shared(z); }
CPP
reject law_and_trusted_law "'shared' names more than one proof or law" <<'CPP'
namespace first { law shared(unsigned x) proves (reading(x) == x); }
namespace second { trusted law shared(unsigned x) proves (reading(x) == 7u); }
proof uses(unsigned z) proves (reading(z) == z) { exact shared(z); }
CPP

cases_end

echo 'a law is evidence only where it is proven, for what it states, under one name'

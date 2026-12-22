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

# refused <name> <message>...: the unit <name>.cpp is refused with each
# <message>, leaves no object and describes nothing as proven.
refused() {
    local name="$1" expected
    shift
    if "$CPPL" -std=c++20 -c "$run/$name.cpp" -o "$run/$name.o" --cppl-trust-report > "$run/$name.log" 2>&1; then
        echo "$name was accepted" >&2
        exit 1
    fi
    if [ -e "$run/$name.o" ]; then
        echo "$name left an object" >&2
        exit 1
    fi
    for expected in "$@"; do
        if ! grep -Fq -- "$expected" "$run/$name.log"; then
            echo "$name was not refused for the reason it fails: $expected" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
    done
}

# reject <name> <message>...: the unit on standard input, after the function
# every one of them is about.
reject() {
    {
        echo 'pure unsigned reading(unsigned x) { return x; }'
        cat
    } > "$run/$1.cpp"
    case_run refused "$@"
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

# SPEC: LAW-001, LAW-002, PROOFSRC-006, PROOFSRC-007
# Evidence that was refused establishes nothing. What names it says which it
# was, as its author declared it, so a law proved by its own body is called a
# law and never a proof.
reject refused_law_named "law 'first' was not admitted, so law 'second' has no evidence" <<'CPP'
law first(unsigned x) proves (reading(x) == 7u) { assume h : x == 7u; refl; }
law second(unsigned y) proves (reading(y) == 7u) { exact first(y); }
CPP
reject refused_proof_named "proof 'first' was not admitted, so proof 'second' has no evidence" <<'CPP'
proof first(unsigned x) proves (reading(x) == 7u) { assume h : x == 7u; refl; }
proof second(unsigned y) proves (reading(y) == 7u) { exact first(y); }
CPP
reject laws_in_a_cycle "law 'first' depends on itself through the proofs it uses" \
    "the cycle: law 'first' uses law 'second' uses law 'first'; circular evidence is not evidence" <<'CPP'
law first(unsigned x) proves (reading(x) == 7u) { exact second(x); }
law second(unsigned x) proves (reading(x) == 7u) { exact first(x); }
CPP
# What waits for a cycle is not on it, and is told which evidence is.
reject behind_a_cycle "law 'first' depends on itself through the proofs it uses" \
    "proof 'waits' depends on law 'first', which depends on itself through the proofs it uses" <<'CPP'
law first(unsigned x) proves (reading(x) == 7u) { exact second(x); }
law second(unsigned x) proves (reading(x) == 7u) { exact first(x); }
proof waits(unsigned x) proves (reading(x) == 7u) { exact first(x); }
CPP
reject law_over_applied "law 'kept' is instantiated at more arguments than it quantifies over" <<'CPP'
law kept(unsigned x) proves (reading(x) == x) { refl; }
proof uses(unsigned y) proves (reading(y) == y) { exact kept(y, y); }
CPP
reject proof_over_applied "proof 'kept' is instantiated at more arguments than it quantifies over" <<'CPP'
proof kept(unsigned x) proves (reading(x) == x) { refl; }
proof uses(unsigned y) proves (reading(y) == y) { exact kept(y, y); }
CPP
reject law_closed_twice "law 'closed' has already closed every goal it states" <<'CPP'
law closed(unsigned x) proves (reading(x) == x) { refl; refl; }
CPP
# The law here is not stated, so its proof has no goal. What names that proof
# has no evidence and does not wait for it, which would call it circular.
reject proof_without_a_goal "law 'unstated' cannot be stated to the formal core" \
    "'unstated_holds' was not admitted, so proof 'uses' has no evidence" <<'CPP'
unsigned seen(unsigned x) { return x; }
law unstated(unsigned x) proves (seen(x) == seen(x));
proof unstated_holds(unsigned x) proves (unstated(x)) { refl; }
proof uses(unsigned y) proves (reading(y) == y) { exact unstated_holds(y); }
CPP
# A law and the body that proves it are one declaration: refused, it is
# reported once, where it is declared, and its body is left unread.
reject refused_once "the proposition of law 'written' is not modeled by this implementation" \
    "law 'written' was not given formal meaning" <<'CPP'
law written(unsigned x) proves ((x = 1u) == 1u) { refl; }
proof uses(unsigned y) proves (reading(y) == y) { exact written(y); }
CPP
reject law_body_and_proof "proof 'shared' is declared more than once" \
    "law 'shared' already has this name in this formal scope" <<'CPP'
law shared(unsigned x) proves (reading(x) == x) { refl; }
proof shared(unsigned x, unsigned y) proves (x + y == y + x) { refl; }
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

# SPEC: WORD-006, WORD-014. A contextual word followed by :: is a
# nested-name-specifier. No proof command starts there.
reject scope_word "cannot begin a proof statement" <<'CPP'
namespace first { proof same(unsigned x) proves (x == x) { refl; } }
proof take(unsigned x) proves (x == x) { exact ::first::same(x); }
CPP
reject keyword_name "C++ keyword 'false' cannot be a formal identifier" <<'CPP'
proof false(unsigned x) proves (x == x) { refl; }
proof take(unsigned x) proves (x == x) { exact false(x); }
CPP
reject keyword_binding "C++ keyword 'return' cannot be a formal identifier" <<'CPP'
proof bad(unsigned x) proves ((x == x) ==> (x == x)) { assume return : x == x; exact return; }
CPP
reject keyword_20 "C++ keyword 'concept' cannot be a formal identifier" <<'CPP'
proof concept(unsigned x) proves (x == x) { refl; }
CPP

# SPEC: SCOPE-001, TRUSTED-009, LAW-008. The sole declaration of a
# spelling in the file need not be visible where a proof uses that name.
reject hidden_proof "no proof or assumed premise named 'p'" <<'CPP'
namespace hidden { proof p(int x) proves (x == x) { refl; } }
proof picks(int x) proves (x == x) { exact p(x); }
CPP
reject hidden_trust "no proof or assumed premise named 'p'" <<'CPP'
namespace hidden { trusted law p(int x) proves (x == 0); }
proof picks(int x) proves (x == 0) { exact p(x); }
CPP
reject qualified_trust "no proof named 'hidden::p' is in scope here" <<'CPP'
namespace hidden { trusted law p(int x) proves (x == 0); }
proof picks(int x) proves (x == 0) { exact hidden::p(x); }
CPP
reject wrong_scope "no proof named 'a::p' is in scope here" <<'CPP'
namespace a { proof p(int x) proves (x == x) { refl; } }
namespace nested {
namespace a {}
proof picks(int x) proves (x == x) { exact a::p(x); }
}
CPP
reject shadowed_premise "no proof named 'nope::h' is in scope here" <<'CPP'
proof picks(int x) proves ((x == x) ==> (x == x)) { assume h : x == x; exact nope::h; }
CPP
# A qualified name names no law, so the refusal keeps the qualifier and says
# why, at the statement that names it.
reject qualified_law "qualified_law.cpp:6:5: error [elaboration]: no proof named 'laws::base' is in scope here" <<'CPP'
namespace laws { law base(unsigned x) proves (reading(x) == x); }
proof uses(unsigned y)
    proves (reading(y) == y)
{
    exact laws::base(y);
}
CPP
reject qualified_law_rule "qualified_law_rule.cpp:3:51: note: a qualified name names a proof declaration and never a law (SPEC.md LAW-008)" <<'CPP'
namespace laws { law base(unsigned x) proves (reading(x) == x); }
proof uses(unsigned y) proves (reading(y) == y) { exact laws::base(y); }
CPP
reject qualified_law_binding "no proof named 'laws::base' is in scope here" <<'CPP'
namespace laws { law base(unsigned x) proves (reading(x) == x); }
proof uses(unsigned y) proves (reading(y) == y) { let h = laws::base(y); exact h; }
CPP
reject hidden_path "no proof named 'p'" <<'CPP'
namespace inner { proof p(int x) proves (x == x) { refl; } }
verified void picks(int x) expects (x > 0) { if (x < 0) { contradiction p(x); } }
CPP
reject ambiguous_proofs "'p' names more than one proof" <<'CPP'
inline namespace first { proof p(int x) proves (x == x) { refl; } }
inline namespace second { proof p(int x) proves (x == x) { refl; } }
proof picks(int x) proves (x == x) { exact p(x); }
CPP

cases_end

if [ "$(grep -c 'is not modeled by this implementation' "$run/refused_once.log")" != 1 ]; then
    echo 'a refused law was reported again for the body that proves it' >&2
    cat "$run/refused_once.log" >&2
    exit 1
fi
if grep -q 'depends on itself' "$run/proof_without_a_goal.log"; then
    echo 'a proof naming one without a goal was called circular' >&2
    cat "$run/proof_without_a_goal.log" >&2
    exit 1
fi

echo 'a law is evidence only where it is proven, for what it states, under one name'

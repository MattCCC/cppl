#!/usr/bin/env bash
# SPEC: CXXTYPE-006 CONTRACT-024
# The members of a mathematical collection in a concrete Law or a contract,
# `s.size()`, `s[i]`, `s.at(i)`, `s.contains(x)`, `m[k]` and `m.at(k)`, are
# the observations `size`, `at` and `contains` name: the same check, the same
# certificate. Any other member is refused by name.
set -euo pipefail
CPPL="$1"
WORK="$3"
RECHECK="$5"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/collection-members.XXXXXX")

proven() {
    local name="$1"
    shift
    if ! "$CPPL" "$@" > "$run/$name.log" 2>&1; then
        echo "$name was refused" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

reject() {
    local name="$1"
    shift
    cat > "$run/$name.cpp"
    if "$CPPL" -std=c++20 -fsyntax-only "$run/$name.cpp" > "$run/$name.log" 2>&1; then
        echo "$name was accepted" >&2
        exit 1
    fi
    for expected in "$@"; do
        if ! grep -Eq -- "$expected" "$run/$name.log"; then
            echo "$name was not refused for the reason it fails: $expected" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
    done
}

cat > "$run/members.cpp" <<'CPP'
law length(@Seq<@Z> s) proves (s.size() == size(s));

law index(@Seq<@Z> s, @N i)
    expects (i < s.size())
    proves (s[i] == at(s, i) && s.at(i) == at(s, i));

law member(@Set<@Z> a, @Z x)
    expects (a.contains(x))
    proves (contains(a, x));

law lookup(@Map<@N, @Z> m, @N k)
    expects (m.contains(k))
    proves (m[k] == at(m, k) && m.at(k) == at(m, k) && m.contains(3) == contains(m, 3));

verified bool sequences()
    ensures (forall(@Seq<@Z> s, @N i){ i < s.size() ==> s[i] == at(s, i) })
{
    return true;
}

verified bool maps()
    ensures (forall(@Set<@N> s, @Map<@N, @Z> m){ s.contains(1) ==> contains(s, 1) && (m.contains(2) ==> m[2] == m.at(2)) })
{
    return true;
}

int main() { return sequences() && maps() ? 0 : 1; }
CPP

for standard in c++17 c++20 c++23; do
    proven "members-$standard" "-std=$standard" "$run/members.cpp" -o "$run/members-$standard" \
        "--cppl-emit-evidence=$run/members-$standard.ev"
    "$RECHECK" "$run/members-$standard.ev" > "$run/members-$standard.recheck"
    grep -Eq ' 0 rejected of 8 obligations' "$run/members-$standard.recheck"
    "$run/members-$standard"
done

# One operation, one certificate: the member spelling yields the evidence of
# the functional spelling byte for byte.
mkdir -p "$run/member" "$run/functional"
cat > "$run/member/same.cpp" <<'CPP'
law same(@Seq<@Z> s, @N i, @Map<@Z, @N> m)
    expects (i < s.size())
    expects (m.contains(s[i]))
    proves (s[i] == s.at(i) && m[s[i]] == m.at(at(s, i)));
CPP
cat > "$run/functional/same.cpp" <<'CPP'
law same(@Seq<@Z> s, @N i, @Map<@Z, @N> m)
    expects (i < size(s))
    expects (contains(m, at(s, i)))
    proves (at(s, i) == at(s, i) && at(m, at(s, i)) == at(m, at(s, i)));
CPP
for spelling in member functional; do
    (cd "$run/$spelling" && proven "same-$spelling" -std=c++20 -fsyntax-only same.cpp "--cppl-emit-evidence=same.ev")
    "$RECHECK" "$run/$spelling/same.ev" > "$run/$spelling/recheck"
    grep -Eq ' 0 rejected of 2 obligations' "$run/$spelling/recheck"
done
cmp "$run/member/same.ev" "$run/functional/same.ev"

# A read owes its bound in a conclusion as `at` does, and in a premise from
# the clauses before it (SPEC.md CONTRACT-024).
reject unguarded_index "law 'unguarded' is not proven" "to prove: .*i < size\(s\)" <<'CPP'
law unguarded(@Seq<@Z> s, @N i)
    proves (s[i] == s[i]);
CPP
reject unguarded_premise "each 'expects' clause of law 'early' must be well defined under the clauses before it" <<'CPP'
law early(@Seq<@Z> s, @N i, @Z x)
    expects (s[i] == x)
    expects (i < s.size())
    proves (true);
CPP

# A machine integer is no index of a mathematical sequence, and a member that
# names no observation is refused by name.
reject machine_index "there is no implicit conversion between a machine integer and a mathematical domain" <<'CPP'
law machine(@Seq<@Z> s, int i)
    expects (0 < s.size())
    proves (s[i] == s[i]);
CPP
reject assignment_member "this is not a mathematical collection intrinsic \(CXXTYPE-006\)" <<'CPP'
law assigned(@Seq<@Z> s)
    proves (s.operator=(s).size() == size(s));
CPP
reject unknown_member "no member named 'length'" <<'CPP'
law unknown(@Seq<@Z> s)
    proves (s.length() == size(s));
CPP

#!/usr/bin/env bash
# SPEC: CXXTYPE-006 CXXTYPE-016 CONTRACT-024 EQ-007 FORALL-001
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

# Both directions of membership are needed at the same arbitrary key.
# A map also owes the values at every present key.
cat > "$run/equal.cpp" <<'CPP'
law sets_equal(@Set<@Z> a, @Set<@Z> b)
    expects (forall (@Z x) { b.contains(x) <==> a.contains(x) })
    proves (Eq<@Set<@Z>>(a, b));

law maps_equal(@Map<@Z, int> a, @Map<@Z, int> b)
    expects (forall (@Z k) { a.contains(k) <==> b.contains(k) })
    expects (forall (@Z k) { a.contains(k) ==> a[k] == b[k] })
    proves (Eq<@Map<@Z, int>>(a, b));
CPP
for std in c++17 c++20 c++23 c++26; do
    proven "equal-$std" -std="$std" -fsyntax-only "$run/equal.cpp" "--cppl-emit-evidence=$run/equal-$std.ev"
    "$RECHECK" "$run/equal-$std.ev" > "$run/equal-$std.log"
    grep -Fq '3 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 3 obligations' \
        "$run/equal-$std.log"
done
reject subset "law 'subset' is not proven" <<'CPP'
law subset(@Set<@Z> a, @Set<@Z> b)
    expects (forall (@Z x) { a.contains(x) ==> b.contains(x) })
    proves (Eq<@Set<@Z>>(a, b));
CPP
reject keys_only "law 'keys_only' is not proven" <<'CPP'
law keys_only(@Map<@Z, int> a, @Map<@Z, int> b)
    expects (forall (@Z k) { a.contains(k) <==> b.contains(k) })
    proves (Eq<@Map<@Z, int>>(a, b));
CPP

# Different observations force different indices only on the same sequence.
cat > "$run/distinct.cpp" <<'CPP'
law distinct(@Seq<@Z> s, @N i, @N j)
    expects (i < s.size() && j < s.size() && s[i] != s[j])
    proves (i != j);
CPP
for std in c++17 c++20 c++23 c++26; do
    proven "distinct-$std" -std="$std" -fsyntax-only "$run/distinct.cpp" "--cppl-emit-evidence=$run/distinct-$std.ev"
    "$RECHECK" "$run/distinct-$std.ev" > "$run/distinct-$std.log"
    grep -Fq '2 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 2 obligations' \
        "$run/distinct-$std.log"
done
reject other_table "law 'other_table' is not proven" <<'CPP'
law other_table(@Seq<@Z> s, @Seq<@Z> t, @N i, @N j)
    expects (i < s.size() && j < t.size() && s[i] != t[j])
    proves (i != j);
CPP
reject repeated "law 'repeated' is not proven" <<'CPP'
law repeated(@Seq<@Z> s, @N i, @N j)
    expects (i < s.size() && j < s.size() && i != j)
    proves (s[i] != s[j]);
CPP

# A point may complete a universally guarded range. It cannot cover a gap.
cat > "$run/point.cpp" <<'CPP'
law join_point(@Seq<@Z> a, @Seq<@Z> b, @N n)
    expects (size(a) == size(b) && n + 1 == size(a))
    expects (forall (@N i) { i < n ==> a[i] == b[i] })
    expects (a[n] == b[n])
    proves (Eq<@Seq<@Z>>(a, b));
CPP
for std in c++17 c++20 c++23 c++26; do
    proven "point-$std" -std="$std" -fsyntax-only "$run/point.cpp" "--cppl-emit-evidence=$run/point-$std.ev"
    "$RECHECK" "$run/point-$std.ev" > "$run/point-$std.log"
    grep -Fq '2 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 2 obligations' \
        "$run/point-$std.log"
done
sed 's/n + 1/n + 2/' "$run/point.cpp" | reject gap "law 'join_point' is not proven"
sed 's/a\[n\] == b\[n\]/a[n] == a[n]/' "$run/point.cpp" | reject other "law 'join_point' is not proven"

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

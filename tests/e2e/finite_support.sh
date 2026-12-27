#!/usr/bin/env bash
# SPEC: CXXTYPE-006 CXXTYPE-015 INDUCT-005 EXISTS-004 SCHEMA-014 SCHEMA-028 SCHEMA-031 SCHEMA-085
set -euo pipefail
cppl=$1
recheck=$5
mkdir -p "$3"
cd "$(mktemp -d "$3/support.XXXXXXXX")"

cat > outside.cpp <<'CPP'
law outside(@Set<@Z> s)
    proves (exists (@Z x) { !contains(s, x) });

law missing(@Map<@Z, int> m)
    proves (exists (@Z k) { !m.contains(k) });
CPP

cat > bounded.cpp <<'CPP'
law set_bounded(@Set<@N> a)
    proves (exists (@N b) { forall (@N x) { contains(a, x) ==> x <= b } });
law map_bounded(@Map<@N, int> m)
    proves (exists (@N b) { forall (@N k) { m.contains(k) ==> k < b } });
law signed_bounded(@Set<@Z> s)
    proves (exists (@N b) { forall (@Z x) { s.contains(x) ==> x < @Z(b) } });
CPP

# The witnesses here come from inclusion and disequality. Finiteness
# alone cannot supply either of them.
cat > pair.cpp <<'CPP'
law pair_included(@Set<@Z> s, @Z a, @Z b)
    expects (a != b && forall (@Z k) { !(k == a || k == b) || contains(s, k) })
    proves (exists (@Z x) { exists (@Z y) { contains(s, x) && contains(s, y) && x != y } });
CPP

cat > listed.cpp <<'CPP'
law set_listed(@Set<@Z> a)
    proves (exists (@Seq<@Z> s) { forall (@Z x) { contains(a, x) ==>
        exists (@N i) { i < size(s) && at(s, i) == x } } });
law map_listed(@Map<@Z, @Z> m)
    proves (exists (@Seq<@Z> s) { forall (@Z k) { m.contains(k) ==>
        exists (@N i) { i < size(s) && at(s, i) == k } } });
law naturals(@Set<@N> a)
    proves (exists (@Seq<@N> s) { forall (@N x) { contains(a, x) ==>
        exists (@N i) { i < size(s) && at(s, i) == x } } });
law members(@Set<@Z> a)
    proves (exists (@Seq<@Z> s) { forall (@N i) { i < size(s) ==> contains(a, at(s, i)) } });
law listed_under_binder()
    proves (forall (@Set<@Z> a) { exists (@Seq<@Z> s) { forall (@Z x) { contains(a, x) ==>
        exists (@N i) { i < size(s) && at(s, i) == x } } } });
law finite_keys(@Map<int, @Z> a)
    proves (exists (@Seq<int> s) { forall (int x) { contains(a, x) ==>
        exists (@N i) { i < size(s) && at(s, i) == x } } });
CPP

cat > typed.cpp <<'CPP'
law typed_listed(@Type T, @Set<T> a)
    expects (t : true)
    proves (exists (@Seq<T> s) { forall (T x) { contains(a, x) ==>
        exists (@N i) { i < size(s) && at(s, i) == x } } });
law symmetric(@Type T, @Set<T> a)
    proves (exists (@Seq<T> s) { forall (T x) { contains(a, x) ==>
        exists (@N i) { i < size(s) && x == at(s, i) } } });
law keys_listed(@Type T, @Map<@N, @Z> a)
    proves (exists (@Seq<@N> s) { forall (@N x) { contains(a, x) ==>
        exists (@N i) { i < size(s) && at(s, i) == x } } });
CPP

cat > rigid.cpp <<'CPP'
@def same_key(@Type T, @Fn<T, T, bool> cmp) : @Prop =
    forall (T a, T b) { holds(cmp(a, b)) <==> (a == b) };
law rigid_keys(@Type T, @Fn<T, T, bool> d, @Map<T, @N> m)
    expects (e : same_key(T, d))
    proves (exists (@Seq<T> s) { forall (T k) { contains(m, k) ==>
        exists (@N i) { i < size(s) && at(s, i) == k } } });
law inline_keys(@Type K, @Fn<K, K, bool> cmp, @Map<K, @N> m)
    expects (e : forall (K x, K y) { holds(cmp(x, y)) <==> (x == y) })
    proves (exists (@Seq<K> s) { forall (K k) { contains(m, k) ==>
        exists (@N i) { i < size(s) && k == at(s, i) } } });
law with_decision(@Type T, @Prop p, @Prop q, @Fn<T, T, bool> d, @Map<T, @N> m)
    expects (premise : p)
    expects (e : same_key(T, d))
    expects (last : q && p)
    proves (exists (@Seq<T> s) { forall (T k) { contains(m, k) ==>
        exists (@N i) { i < size(s) && at(s, i) == k } } });
law before_conditions(@Type K, @Prop p, @Fn<K, K, bool> cmp, @Map<K, @N> m)
    expects (e : forall (K x, K y) { holds(cmp(x, y)) <==> (x == y) })
    expects (condition : p)
    proves (exists (@Seq<K> s) { forall (K k) { contains(m, k) ==>
        exists (@N i) { i < size(s) && k == at(s, i) } } });
CPP

cat > undecided.cpp <<'CPP'
law undecided_keys(@Type T, @Fn<T, T, bool> d, @Map<T, @N> m)
    proves (exists (@Seq<T> s) { forall (T k) { contains(m, k) ==>
        exists (@N i) { i < size(s) && at(s, i) == k } } });
CPP

cat > conditional.cpp <<'CPP'
law conditional(@Type T, @Prop p, @Prop q, @Set<T> a)
    expects (guard : p && (p ==> q))
    proves (exists (@Seq<T> s) { forall (T x) { contains(a, x) ==>
        exists (@N i) { i < size(s) && at(s, i) == x } } });
law either_key(@Type T, @Prop p, @Prop q, @Map<@N, @Z> a)
    expects (guard : p || q)
    proves (exists (@Seq<@N> s) { forall (@N x) { contains(a, x) ==>
        exists (@N i) { i < size(s) && x == at(s, i) } } });
CPP

# CXXTYPE-006, CXXTYPE-015. A witness length belongs to the sequence.
cat > length.cpp <<'CPP'
law seq_size(@Seq<@Z> s) proves (size(s) >= @N(0));
CPP
cat > set_size.cpp <<'CPP'
law set_size(@Set<@Z> a) proves (size(a) >= @N(0));
CPP
cat > map_size.cpp <<'CPP'
law map_size(@Map<@Z, @Z> m) proves (size(m) >= @N(0));
CPP
cat > typed_full.cpp <<'CPP'
law typed_full(@Type T, T d)
    expects (t : true)
    proves (exists (@Set<T> a) { forall (T x) { contains(a, x) } });
CPP

# Finiteness provides neither a particular absent key nor an inhabitant.
# A finite key domain may itself be covered.
cat > invalid.cpp <<'CPP'
law fixed(@Set<@Z> s) proves (!s.contains(0));
law all_integers(@Set<@Z> a) proves (forall (@Z x) { contains(a, x) });
law full_set(@N n) proves (exists (@Set<@N> a) { forall (@N x) { contains(a, x) } });
law full_seq(@N n)
    proves (exists (@Seq<@N> s) { forall (@N x) { exists (@N i) { i < size(s) && at(s, i) == x } } });
law repeated(@Set<@Z> s, @Z a, @Z b)
    expects (forall (@Z k) { !(k == a || k == b) || contains(s, k) })
    proves (exists (@Z x) { exists (@Z y) { contains(s, x) && contains(s, y) && x != y } });
law present(@Map<@Z, int> m) proves (exists (@Z k) { m.contains(k) });
law inhabited(@Set<@Z> s) proves (exists (@Z x) { s.contains(x) });
law finite(@Set<bool> s) proves (exists (bool x) { !s.contains(x) });
law capped(@Set<@N> s) proves (forall (@N x) { s.contains(x) ==> x <= @N(10) });
law unguarded(@Set<@N> s) proves (exists (@N b) { forall (@N x) { x <= b } });
law maximum(@Map<@N, int> m)
    proves (exists (@N b) { m.contains(b) && forall (@N x) { m.contains(x) ==> x <= b } });
law wrong_domain(@Set<@Z> a)
    proves (exists (@Seq<@N> s) { forall (@Z x) { contains(a, x) ==>
        exists (@N i) { i < size(s) && @Z(at(s, i)) == x } } });
law too_short(@Map<@Z, int> m)
    proves (exists (@Seq<@Z> s) { size(s) == @N(0) && forall (@Z k) { m.contains(k) ==>
        exists (@N i) { i < size(s) && at(s, i) == k } } });
law all_keys(@Set<@Z> a)
    proves (exists (@Seq<@Z> s) { forall (@Z x) { exists (@N i) { i < size(s) && at(s, i) == x } } });
law past_end(@Set<@Z> a)
    proves (exists (@Seq<@Z> s) { forall (@Z x) { contains(a, x) ==> at(s, size(s)) == x } });
CPP

for std in c++17 c++20 c++23 c++26; do
    "$cppl" -std="$std" -fsyntax-only length.cpp --cppl-emit-evidence=length.ev
    "$recheck" length.ev > checked
    grep -Fq '1 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 1 obligations' checked
    for domain in set_size map_size typed_full; do
        cp length.ev stale.ev
        if "$cppl" -std="$std" -fsyntax-only "$domain.cpp" --cppl-emit-evidence=stale.ev > error 2>&1 || test -e stale.ev; then
            exit 1
        fi
        case "$domain" in
            typed_full) grep -Fq "mathematical declaration 'typed_full': typed Law is not proven" error ;;
            *) grep -Fq "no matching function for call to 'size'" error ;;
        esac
    done
    "$cppl" -std="$std" -fsyntax-only outside.cpp --cppl-emit-evidence=outside.ev
    "$recheck" outside.ev > checked
    grep -Fq '2 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 2 obligations' checked
    "$cppl" -std="$std" -fsyntax-only bounded.cpp --cppl-emit-evidence=bounded.ev
    "$recheck" bounded.ev > checked
    grep -Fq '3 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 3 obligations' checked
    "$cppl" -std="$std" -fsyntax-only pair.cpp --cppl-emit-evidence=pair.ev
    "$recheck" pair.ev > checked
    grep -Fq '1 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 1 obligations' checked
    "$cppl" -std="$std" -fsyntax-only listed.cpp --cppl-emit-evidence=listed.ev
    "$recheck" listed.ev > checked
    grep -Fq '6 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 6 obligations' checked
    "$cppl" -std="$std" -fsyntax-only typed.cpp --cppl-emit-evidence=typed.ev
    "$recheck" typed.ev > checked
    grep -Fq '3 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 3 obligations' checked
    "$cppl" -std="$std" -fsyntax-only rigid.cpp --cppl-emit-evidence=rigid.ev
    "$recheck" rigid.ev > checked
    grep -Fq '4 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 4 obligations' checked
    cp rigid.ev stale.ev
    if "$cppl" -std="$std" -fsyntax-only undecided.cpp --cppl-emit-evidence=stale.ev > error 2>&1 || test -e stale.ev; then
        exit 1
    fi
    grep -Fq 'missing reflected key equality' error
    "$cppl" -std="$std" -fsyntax-only conditional.cpp --cppl-emit-evidence=conditional.ev
    "$recheck" conditional.ev > checked
    grep -Fq '2 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 2 obligations' checked
    cp outside.ev stale.ev
    if "$cppl" -std="$std" -fsyntax-only invalid.cpp --cppl-emit-evidence=stale.ev > error 2>&1 || test -s stale.ev; then
        exit 1
    fi
    for name in fixed repeated present inhabited finite capped unguarded maximum wrong_domain too_short all_keys past_end \
                all_integers full_set full_seq; do
        grep -Fq "law '$name' is not proven" error || { cat error >&2; exit 1; }
    done
    # EXISTS-003. The nested search can use all attempts before reaching
    # a candidate. The integer domain still has closed terms.
    grep -Eq 'search limit left [1-9][0-9]* candidates? untried' error || { cat error >&2; exit 1; }
    if grep -Fq 'no witness of type z was tried: the kernel calculus has no closed term' error; then
        cat error >&2
        exit 1
    fi
done

for name in unrelated unrestricted wrong_sequence; do
    case "$name" in
        unrelated) sed 's/Set<T> a)/Set<T> a, T y)/;s/contains(a, x)/contains(a, y)/' typed.cpp ;;
        unrestricted) sed 's/contains(a, x) ==>//' typed.cpp ;;
        wrong_sequence) sed 's/Set<T> a)/Set<T> a, @Seq<T> y)/;s/size(s)/size(y)/;s/at(s, i)/at(y, i)/' typed.cpp ;;
    esac | sed '/^law symmetric/,$d' > "$name.cpp"
    if "$cppl" -std=c++26 -fsyntax-only "$name.cpp" --cppl-emit-evidence=bad.ev > error 2>&1 || test -s bad.ev; then
        exit 1
    fi
    grep -Fq "mathematical declaration 'typed_listed': typed Law is not proven" error || { cat error >&2; exit 1; }
done

# Keep the statement intact but subtract one from the newly observed
# entry instead of taking its successor in the induction step.
sed 's/(exists_intro (int 0 s) (prim add_wrap/(exists_intro (int 0 s) (prim sub_wrap/' \
    outside.ev > changed.ev
if cmp -s outside.ev changed.ev || "$recheck" changed.ev > rejected 2>&1; then
    exit 1
fi
grep -Fq '2 rejected' rejected || { cat rejected >&2; exit 1; }

#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "${1:?scratch directory}"
run=$(mktemp -d "${1:?scratch directory}/decls.XXXXXXXX")
cp "$here/extract.ml" "$run/"
cd "$run"
export CPPL_DECLS="$PWD/declarations"
ocamlfind ocamlopt -rectypes -thread -package rocq-runtime.vernac -shared extract.ml -o extract.cmxs
mkdir cppl_math
cp extract.cmxs cppl_math/
printf '%s\n' 'plugin(native) = "extract.cmxs"' > cppl_math/META
export OCAMLPATH="$PWD:${OCAMLPATH:-}"
awk -F '\t' -v mode="${2:-}" '
    $2=="rocq" && (mode=="mathcomp" || $3~/^Stdlib\./) {
        if ($3 !~ /^[A-Za-z0-9_]+(\.[A-Za-z0-9_]+)+$/) exit 2
        # Recheck the carrier erased to x:sort by the environment dump.
        if ($3~/^(Stdlib\.Lists\.List|mathcomp\.boot\.seq)\./) {
            n=$5~/^p:[^ ]+ i:Corelib\.Init\.Datatypes\.nat:0 /
            if (n) printf "Check (fun i : nat => @%s i Z). ",$3
            else printf "Check (@%s Z). ",$3
        }
        print "Print Assumptions " $3 "."
    }' "$here/library.ir" > audit
{
    echo 'From Stdlib Require Import ZArith PeanoNat List Sorting.Permutation.'
    if [[ ${2:-} == mathcomp ]]; then
        echo 'From mathcomp Require Import all_boot.'
        echo 'Check (fun (n : nat) (s : seq Z) => @Logic.eq_refl (seq Z) (rot n s) : rot n s = cat (drop n s) (take n s)).'
        echo 'Check (fun (s : seq Z) (x : Z) => @Logic.eq_refl Z x : nth x [::] 0 = x).'
    fi
    # Check the zero branches of the truncation adapter in the pinned
    # environment. Local checks are outside the extracted namespaces.
    echo 'Lemma cppl_nat_zero : forall a, Nat.div a 0 = 0 /\ Nat.modulo a 0 = a.'
    echo 'Proof. intro a. split. apply Nat.div_0_r. apply Nat.mod_0_r. Qed.'
    echo 'Lemma cppl_z_zero : forall a, Z.quot a 0 = 0%Z /\ Z.rem a 0 = a.'
    echo 'Proof. intros [|p|p]; split; reflexivity. Qed.'
    echo 'Print Assumptions cppl_nat_zero. Print Assumptions cppl_z_zero.'
    cat audit
    echo 'Declare ML Module "cppl_math".'
} | rocq top -quiet -I . > log 2>&1
if grep -q 'Error:' log || [[ ! -s declarations ]]; then tail -20 log >&2; exit 1; fi
[[ $(grep -c 'Closed under the global context' log) -eq $(($(wc -l < audit)+2)) ]]
if [[ ${3:-} == --replay ]]; then
    [[ ${2:-} == mathcomp ]]
    rocqchk -o Stdlib.ZArith.ZArith Stdlib.Arith.PeanoNat Stdlib.Lists.List \
        Stdlib.Sorting.Permutation mathcomp.boot.all_boot > checker.log 2>&1 ||
        { tail -12 checker.log >&2; exit 1; }
    bash "$here/check-rocq-coverage.sh" declarations checker.log >&2
elif [[ -n ${3:-} ]]; then
    exit 2
fi
cat declarations

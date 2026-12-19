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
        print "Print Assumptions " $3 "."
    }' "$here/library.ir" > audit
{
    echo 'From Stdlib Require Import ZArith PeanoNat List Sorting.Permutation.'
    if [[ ${2:-} == mathcomp ]]; then echo 'From mathcomp Require Import all_boot.'; fi
    cat audit
    echo 'Declare ML Module "cppl_math".'
} | rocq top -quiet -I . > log 2>&1
if grep -q 'Error:' log || [[ ! -s declarations ]]; then tail -20 log >&2; exit 1; fi
[[ $(grep -c 'Closed under the global context' log) -eq $(wc -l < audit) ]]
cat declarations

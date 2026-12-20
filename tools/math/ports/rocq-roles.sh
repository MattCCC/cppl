#!/usr/bin/env bash
# Run in the pinned MathComp image with the same imports as math-boot.ir.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
run=$(mktemp -d "${1:?scratch directory}/roles.XXXXXXXX")
cp "$here/roles.ml" "$here/../extract.ml" "$run/"
unset CPPL_DECLS
cd "$run"
mkdir cppl_roles
ocamlfind ocamlopt -rectypes -thread -package rocq-runtime.vernac -shared extract.ml roles.ml -o cppl_roles/roles.cmxs
printf '%s\n' 'plugin(native) = "roles.cmxs"' > cppl_roles/META
export OCAMLPATH="$PWD:${OCAMLPATH:-}" CPPL_ROLES="$PWD/output"
printf '%s\n' 'From Stdlib Require Import ZArith PeanoNat List Sorting.Permutation.' \
    'From mathcomp Require Import all_boot.' 'Declare ML Module "cppl_roles".' |
    rocq top -quiet -I . > log 2>&1
if grep -q 'Error:' log || [[ ! -s output ]]; then tail -12 log >&2; exit 1; fi
cat output

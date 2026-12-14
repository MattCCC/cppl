#!/bin/sh
# Smoke the installed toolchain in its destination OS, including the actual
# extraction and OCaml/Zarith link path used by the independent checker.
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
. "$here/rocq-versions.sh"
version=$(rocq -v)
printf '%s\n' "$version"
printf '%s\n' "$version" | awk -v v="$CPPL_ROCQ_VERSION" '/Rocq/ { for (i=1;i<NF;i++) if ($i=="version" && $(i+1)==v) ok=1 } END { exit !ok }'
[ "$(ocamlc -version)" = "$CPPL_ROCQ_OCAML_VERSION" ]
ocamlfind query zarith
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
cd "$work"
cat > Smoke.v <<'PROOF'
From Corelib Require Import Extraction.
From Stdlib Require Import ZArith Lia ExtrOcamlZBigInt.
Open Scope Z_scope.
Theorem smoke : forall a : Z, a + 0 = a.
Proof. intros; lia. Qed.
Print Assumptions smoke.
Definition smoke_value : Z := 41 + 1.
Extraction Language OCaml.
Extraction "smoke.ml" smoke_value.
PROOF
rocq dep -Q . CppL Smoke.v > dependencies.txt 2> dependencies.err
if [ -s dependencies.err ]; then cat dependencies.err >&2; exit 1; fi
rocq compile -q -Q . CppL Smoke.v > audit.txt
[ -s Smoke.vo ]
grep -Fxq 'Closed under the global context' audit.txt
printf '%s\n' 'let () = if not (Big_int_Z.eq_big_int Smoke.smoke_value (Big_int_Z.big_int_of_int 42)) then exit 1' > main.ml
ocamlfind ocamlopt -package zarith -linkpkg smoke.mli smoke.ml main.ml -o smoke
./smoke
printf 'Rocq %s proof, extraction and native Zarith link smoke passed.\n' "$CPPL_ROCQ_VERSION"

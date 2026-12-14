#!/bin/sh
# Shared bootstrap for isolated Linux CI and Docker. No system Coq is used.
# Usage: install-rocq.sh /absolute/path/to/dedicated/opam-root
set -eu
[ "$#" -eq 1 ] || { echo "usage: $0 OPAM_ROOT" >&2; exit 2; }
case "$1" in /*) ;; *) echo 'An absolute dedicated OPAM_ROOT is required' >&2; exit 2 ;; esac
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
. "$here/rocq-versions.sh"
export OPAMROOT="$1" OPAMYES=1
export OPAMJOBS="${CPPL_ROCQ_INSTALL_JOBS:-4}"
case "$OPAMJOBS" in ''|0*|*[!0-9]*) echo 'Invalid CPPL_ROCQ_INSTALL_JOBS' >&2; exit 2 ;; esac
switch=cppl-rocq
# These isolated builders already supply the OS-level boundary. Do not edit
# the developer's opam root or shell startup files.
case "${CPPL_ROCQ_ISOLATED:-0}" in
    0) opam init --bare --no-setup --yes ;;
    1) opam init --bare --no-setup --disable-sandboxing --yes ;;
    *) echo "CPPL_ROCQ_ISOLATED must be 0 or 1" >&2; exit 2 ;;
esac
if ! opam switch list --short | grep -Fxq "$switch"; then
    opam switch create "$switch" "ocaml-base-compiler.$CPPL_ROCQ_OCAML_VERSION" --yes
fi
# The standard library has a separately versioned release. coq-core here is
# ONLY the upstream compatibility command package, not the old proof engine.
opam install --switch="$switch" --yes \
    "ocaml-base-compiler=$CPPL_ROCQ_OCAML_VERSION" \
    "rocq-runtime=$CPPL_ROCQ_VERSION" "rocq-core=$CPPL_ROCQ_VERSION" \
    "rocq-stdlib=$CPPL_ROCQ_STDLIB_VERSION" "coq-core=$CPPL_ROCQ_VERSION" \
    ocamlfind zarith
# Test the installed binaries without relying on the caller's opam environment.
export PATH="$OPAMROOT/$switch/bin:$PATH"
version=$(rocq -v)
printf '%s\n' "$version" | tee "$OPAMROOT/cppl-rocq-version.txt"
awk -v v="$CPPL_ROCQ_VERSION" '/Rocq/ { for (i=1;i<NF;i++) if ($i=="version" && $(i+1)==v) ok=1 } END { exit !ok }' "$OPAMROOT/cppl-rocq-version.txt"
ocamlc -version
ocamlfind query zarith
# Exercise the exact legacy library namespace still used by the proof corpus,
# the native CLI, full proof compilation and assumption output. Do not accept
# a successful install if the imported modules or dependency scanner fail.
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
cd "$work"
cat > Smoke.v <<'PROOF'
From Stdlib Require Import ZArith Lia Extraction ExtrOcamlZBigInt.
Open Scope Z_scope.
Theorem smoke : forall a : Z, a + 0 = a.
Proof. intros; lia. Qed.
Print Assumptions smoke.
PROOF
rocq dep -Q . CppL Smoke.v > dependencies.txt 2> dependencies.err
if [ -s dependencies.err ]; then cat dependencies.err >&2; exit 1; fi
rocq compile -q -Q . CppL Smoke.v > audit.txt
[ -s Smoke.vo ]
grep -Fxq 'Closed under the global context' audit.txt
printf 'Rocq %s / Stdlib %s installation smoke passed.\n' "$CPPL_ROCQ_VERSION" "$CPPL_ROCQ_STDLIB_VERSION"

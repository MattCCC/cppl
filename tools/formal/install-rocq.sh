#!/bin/sh
# Optional source installation for developers. Docker and hosted CI use binaries.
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
rocq -v > "$OPAMROOT/cppl-rocq-version.txt"
sh "$here/check-rocq-toolchain.sh"

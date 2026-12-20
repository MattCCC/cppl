#!/usr/bin/env bash
# Native proof-assistant audit. No output of this script is admission
# evidence for C++L. Always start with fresh native checkers.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
checkout=$(cd "${1:?compiled Mathlib checkout}" && pwd)
scratch=$(cd "${2:?scratch directory}" && pwd)
run=$(mktemp -d "$scratch/native.XXXXXXXX")
echo "$run" >&2
cd "$run"
image=docker.io/mathcomp/mathcomp@sha256:e69323c9dbd2f5354f6e7b631381bc8fba2b5c50c985c11df4793efadeba9a09
podman run --rm --network none -v "$here:/math:ro" "$image" \
    bash -lc 'eval "$(opam env)" && bash /math/rocq.sh /tmp mathcomp --replay' \
    > math-boot.ir 2> rocq.log
awk -F '\t' '$3~/^Stdlib\./' math-boot.ir > math-rocq.ir
(
    cd "$checkout"
    bash "$here/lean.sh" "$run" --replay
) > math-public.ir 2> lean.log
bash "$here/check-upstream.sh" "$run"

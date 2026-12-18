#!/usr/bin/env bash
# One digest of everything the result of a native gate depends on: the kernel,
# the model, the probes, the reference and the tools. Evidence carries it, so
# that a result is taken for the tree it was got from only. The locks and the
# lists of mutations change no result they would be evidence for.
set -euo pipefail
export LC_ALL=C
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
cd "$root"
find kernel/src kernel/include formal/rocq tools/formal tests/formal/semantics tests/kernel/check_edges.tsv \
    tests/formal/obligations/RowsCheck.v tests/formal/native_* tests/formal/checked_substitution_native.cpp \
    -type f ! -name '*.md' ! -name '*.lock' ! -name 'mutations.tsv' -print | sort | xargs sha256sum | sha256sum | cut -d' ' -f1

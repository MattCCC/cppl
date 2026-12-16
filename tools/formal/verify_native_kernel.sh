#!/usr/bin/env bash
# Every recurring check of the native kernel, in the order in which one uses the evidence of
# another (docs/CI.md, native kernel refinement checks). The completion gate,
# verify_native_obligations.sh --complete, is separate.
set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
cd "$root"
if [ "$#" -ne 0 ]; then echo "usage: $0" >&2; exit 2; fi
for check in verify_native_source verify_native_semantics verify_native_obligations \
    test_native_semantics test_native_obligations; do
    echo "== $check"
    bash "tools/formal/$check.sh"
done

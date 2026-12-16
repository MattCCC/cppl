#!/bin/sh
# Developer-only frontend. Full release/replay CI still uses run-preset.sh.
set -eu
root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root"
action=${1:-}
case "$action:$#" in
    coq:1|coq-clean:1|coq-profile:1|native-kernel:1) ;;
    coq-module:2)
        case "$2" in ''|*[!A-Za-z0-9_]*) echo 'coq-module requires MODULE=Name' >&2; exit 2 ;; esac ;;
    *) echo "invalid Coq developer action: $action" >&2; exit 2 ;;
esac
case "${CPPL_COQ_DOCKER:-0}" in
    1) exec sh tools/ci/linux.sh "$action" "${CPPL_COQ_JOBS:-4}" "${2:-}" ;;
    0) ;;
    *) echo 'COQ_DOCKER must be 0 or 1' >&2; exit 2 ;;
esac
out=${CPPL_COQ_BUILD_DIR:-build/formal}
case "$action" in
    coq) exec sh tools/formal/check.sh "$out" ;;
    coq-clean) CPPL_COQ_CLEAN=1 exec sh tools/formal/check.sh "$out" ;;
    coq-module) exec sh tools/formal/check.sh "$out" --module "$2" ;;
    coq-profile)
        CPPL_COQ_CLEAN=1 CPPL_COQ_PROFILE=1 exec sh tools/formal/check.sh "${CPPL_COQ_PROFILE_DIR:-build/formal-profile}" ;;
    native-kernel) exec bash tools/formal/verify_native_kernel.sh ;;
esac

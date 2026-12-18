#!/bin/sh
# Keep the existing scheduler's single-executable compiler interface.
set -eu
case "${1:-}" in
    --version|-v) exec "${ROCQ:-rocq}" -v ;;
esac
# Bound each compiler process separately. Dependency discovery and independent
# branches of the build can still finish when a proof exceeds either budget.
case "${CPPL_COQ_BOUNDED:-0}" in
    0) ;;
    1)
        ulimit -c 0
        ulimit -s 262144
        ulimit -v 2000000
        ulimit -t 60
        exec timeout 60s "${ROCQ:-rocq}" compile "$@" ;;
    *) echo 'CPPL_COQ_BOUNDED must be 0 or 1' >&2; exit 2 ;;
esac
exec "${ROCQ:-rocq}" compile "$@"

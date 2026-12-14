#!/bin/sh
# Keep the existing scheduler's single-executable compiler interface.
set -eu
case "${1:-}" in
    --version|-v) exec "${ROCQ:-rocq}" -v ;;
esac
exec "${ROCQ:-rocq}" compile "$@"

#!/usr/bin/env bash
# SPEC: CLASS-007, EXPR-024, MEM-007
set -euo pipefail
exec bash "$(dirname "$0")/../e2e/safety_subset.sh" "$1" "$2" "$3" --boundaries-only

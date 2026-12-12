#!/usr/bin/env bash
# Runs a test in a work directory of its own: `scratch.sh <directory> command [args...]`.
#
# Every script test makes a fresh directory under the work directory it is given
# and leaves it there, so a build's tests/work once grew by gigabytes on every
# run. The directory given here is the test's alone: it is emptied before the
# test starts and removed once the test passes. A failing test's files stay to
# be read, until that test runs again.
set -euo pipefail

directory="$1"
shift
rm -rf "$directory"
mkdir -p "$directory"
status=0
"$@" || status=$?
if [ "$status" -eq 0 ]; then
    rm -rf "$directory"
fi
exit "$status"

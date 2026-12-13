#!/usr/bin/env bash
set -euo pipefail
[[ $# == 5 ]] || exit 2
root=$1 compiler=$2 emitter=$3 checker=$4 work=$5
mkdir -p "$work"
mkdir "$work/records"
export CPPL_REPLAY_CAPTURE_DIR="$work/records"
# These invocations do not ask for --cppl-emit-evidence. Observation must
# still see their final candidate judgments, including a refused law.
"$compiler" -std=c++20 -fsyntax-only "$root/tests/fixtures/identity_law.cpp"
cat > "$work/refused.cpp" <<'SOURCE'
law impossible(unsigned x) proves (x == x + 1u);
SOURCE
if "$compiler" -std=c++20 -fsyntax-only "$work/refused.cpp"; then
    echo 'negative law unexpectedly accepted' >&2; exit 1
fi
"$compiler" -std=c++20 -fsyntax-only "$root/tests/fixtures/trust_closure.cpp"
unset CPPL_REPLAY_CAPTURE_DIR
"$root/tools/formal/check-capture.sh" "$work/records" "$emitter" "$checker" > "$work/result"
grep -Eq '^M5 COMPLETE calls=([3-9]|[1-9][0-9]+) ' "$work/result"
grep -Eq 'checked=[1-9][0-9]* trusted=[1-9][0-9]* ' "$work/result"
# Refused candidates must not be silently omitted, nor accepted as assumptions.
grep -q '^REJECTED ' "$work"/records/*/*.expected
# A missing completion record is a hard failure, even for an expected failed compile.
mkdir "$work/records/incomplete"
if "$root/tools/formal/check-capture.sh" "$work/records" "$emitter" "$checker"; then exit 1; fi
cat "$work/result"

#!/bin/sh
# For deliberately damaged executables only. Production builds and the
# green control and restoration must run the full model assumption audit.
set -eu
root=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd -P)
build=$(CDPATH= cd -- "$1" && pwd -P)
run=$(dirname "$build")
[ "$root" = "$run/source" ] && [ "$build" = "$run/build" ] &&
    [ -s "$run/baseline.log" ] && [ ! -e "$root/.git" ] ||
    { echo 'expected a disposable mutation run with a control' >&2; exit 1; }
work="$build/tools/cppl-coq-replay"
checker="$build/bin/cppl-coq-checker"
refinement="$build/bin/cppl-refinement-checker"
rm -f "$checker" "$refinement"
. "$root/tools/formal/rocq-env.sh"
. "$root/tools/formal/extract-checkers.sh"
find=$(command -v "${OCAMLFIND:-ocamlfind}")

# Build the transitive closure of both extractions and the replay audit
# together, using the same dependency scheduler and full proof objects.
# An unrelated theorem about the original program cannot kill a mutant.
inputs="$root/formal/rocq/ReplayMutationInputs.v"
set -C
: > "$inputs"
set +C
trap 'rm -f "$inputs" "$checker.tmp" "$refinement.tmp"' EXIT
trap 'exit 1' HUP INT TERM
awk '/^From CppL Require / {
    if ($0 !~ /[.]$/) exit 1
    print
    found[FILENAME] = 1
}
END { for (i = 1; i < ARGC; ++i) if (!(ARGV[i] in found)) exit 1 }' \
    "$root/tools/formal/ReplayAudit.v" "$root/tools/formal/ExtractReplay.v" \
    "$root/tools/formal/ExtractRefinement.v" > "$inputs"
"$root/tools/formal/check.sh" "$work/extracted/model" --module ReplayMutationInputs
extract_replay "$work/extracted" "$checker"
extract_refinement "$work/refinement" "$refinement" "$work/extracted/model"

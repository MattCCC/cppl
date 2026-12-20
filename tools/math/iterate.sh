#!/usr/bin/env bash
# Development-only work list. No evidence is imported or published here.
# Each restricted declaration is a closed goal. D1 proof edges describe
# upstream provenance and never introduce assumptions into other C++L goals.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
cache=${CPPL_MATH_ITERATIONS:-$root/tmp/math-iterations}
mkdir -p "$cache"
cache=$(cd "$cache" && pwd)
work=$(mktemp -d "$cache/run.XXXXXXXX")
echo "$work" >&2
jobs=${CPPL_MATH_JOBS:-4}
[[ $jobs =~ ^[1-8]$ ]] || exit 2
preview=false
if [[ ${1:-} == --plan ]]; then preview=true; shift; fi
if [[ ${1:-} == --against ]]; then
    # Explicit, one-off comparison with a prior rendered work directory.
    # This never marks that baseline as proven.
    sort "$2/laws" > "$work/previous"
    shift 2
fi
(( $# <= 1 )) || exit 2
library=${1:-$here/library.ir}
identity() {
    # Never key on paths, timestamps or a user-supplied version string.
    {
        printf 'math-iteration-v1\n'
        uname -sm
        (cd "$root/build/dev/bin" && sha256sum cppl cppl-recheck)
        (cd "$here" && sha256sum iterate.sh reconstruct.sh parallel.sh combine.sh header.awk)
    } | sha256sum | cut -d' ' -f1
}
toolchain=$(identity)
if [[ ! -f $work/previous ]]; then
    if [[ -f $cache/last ]]; then
        cp "$cache/last" "$work/state"
        read -r version tools checksum extra < "$work/state"
        [[ $version == math-iteration-v1 && $tools =~ ^[a-f0-9]{64}$ &&
           $checksum =~ ^[a-f0-9]{64}$ && -z $extra ]] || exit 2
        tail -n +2 "$work/state" > "$work/previous"
        [[ $(sha256sum < "$work/previous" | cut -d' ' -f1) == "$checksum" ]] || exit 2
        if [[ $tools != "$toolchain" ]]; then
            echo "Toolchain changed. Scheduling all declarations." >&2
            : > "$work/previous"
        fi
    else
        : > "$work/previous"
    fi
fi
sort -cu "$work/previous"
bash "$here/render.sh" "$library" "$work"
cd "$work"
sort laws > current
comm -13 previous current > changed
comm -23 previous current > removed
awk -F'[ (]' '{print "iteration\t" $2 "\t" $0}' changed > candidates
total=$(wc -l < current)
delta=$(wc -l < candidates)
echo "Iteration only. Changed $delta, skipped $((total-delta)), removed or replaced $(wc -l < removed)." >&2
if [[ $preview == true ]]; then echo "$work/candidates"; exit 0; fi
if ((delta)); then
    if ((jobs > delta)); then jobs=$delta; fi
    if ((jobs > 1)); then
        replay=$(bash "$here/parallel.sh" "$work" "$jobs")
    else
        bash "$root/tests/support/bounded.sh" bash "$here/reconstruct.sh" "$work" > log
        replay=$(head -1 log)
    fi
    echo "$replay" > replay-path
    if [[ -s $replay/rejected ]]; then
        cut -f1-3 "$replay/rejected" >&2
        exit 1
    fi
    sort "$replay/review" | cmp - <(sort candidates)
    [[ $(identity) == "$toolchain" ]] || exit 2
fi
{
    echo "math-iteration-v1 $toolchain $(sha256sum < current | cut -d' ' -f1)"
    cat current
} > next
mv -T next "$cache/last"
echo "Independently replayed $delta changed laws. Full release check still required."

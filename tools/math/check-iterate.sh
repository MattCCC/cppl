#!/usr/bin/env bash
# Mutate only a private copy. No full-library proof runs in these tests.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
work=$(mktemp -d "${1:-$root/tmp}/iteration-test.XXXXXXXX")
work=$(cd "$work" && pwd)
echo "$work" >&2
mkdir -p "$work/tools" "$work/build/dev" "$work/base"
cp -R "$here" "$work/tools/math"
ln -s "$root/build/dev/bin" "$work/build/dev/bin"
ln -s "$root/tests" "$work/tests"
cd "$work"
export CPPL_MATH_ITERATIONS="$work/cache"
run() { bash tools/math/iterate.sh "$@" > log 2> details; }
expect_delta() {
    run "$@" || { tail -5 details >&2; exit 1; }
    grep -Fq "Independently replayed $expected changed laws." log
}
bash tools/math/render.sh tools/math/library.ir base
# Tampering with a role must invalidate rendering before the iteration
# cache can classify the unchanged C++L text as a hit.
sed -i '1s/\tv/\tvh/' tools/math/ports/release.tsv
if run --plan; then exit 2; fi
cp "$here/ports/release.tsv" tools/math/ports/release.tsv
expected=0
expect_delta --against base
cp cache/last good
expect_delta
cmp good cache/last
# Exercise a real additional standalone goal and change only its premise.
echo 'law math_iteration_test(@Z x) expects ((x >= 13)) proves (((x + 7) >= 20));' >> tools/math/local.txt
expected=1
expect_delta
sed -i '/^law math_iteration_test(/s/>= 13/>= 14/' tools/math/local.txt
expect_delta
expected=0
expect_delta
cp cache/last stable
sed -i '/^law math_iteration_test(/s/>= 14/>= 12/' tools/math/local.txt
if run; then exit 2; fi
grep -q 'kernel-rejection.*math_iteration_test' details
cmp stable cache/last
sed -i '/^law math_iteration_test(/s/^law /trusted law /' tools/math/local.txt
if run; then exit 2; fi
grep -q 'unexpected declaration' details
cmp stable cache/last
cp "$here/local.txt" tools/math/local.txt
expect_delta
cmp good cache/last
sed -i '1s/v1/v0/' cache/last
if run; then exit 2; fi
cp good cache/last
echo 'corrupt' >> cache/last
if run; then exit 2; fi
# A different checker must schedule every goal. Inspect the work list only.
cp good cache/last
sed -i '1s/ [0-9a-f]\{64\} / 0000000000000000000000000000000000000000000000000000000000000000 /' cache/last
run --plan
cut -f3 "$(cat log)" | cmp - <(sort base/laws)
echo "Iteration checks passed"

#!/usr/bin/env bash
# Compare exact archived C++L replays with elaborated upstream theorem types.
# Replaying the target evidence is a separate step (general-evidence.sh).
set -euo pipefail
export LC_ALL=C
[[ $# == 4 || $# == 5 ]] || {
    echo 'correspond.sh OPEN INPUT_DIR MATHLIB OUT [ID_FILE]' >&2
    exit 2
}
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
checks=$root/tools/math/backlog/general/checks
src=$(realpath -e "$1")
input=$(realpath -e "$2")
lib=$(realpath -e "$3")
jobs=${CPPL_MATH_BUILD_JOBS:-2}
[[ $jobs =~ ^[1-9][0-9]?$ ]]
if [[ $# == 5 ]]; then ids=$(realpath -e "$5"); fi
mkdir "$4"
out=$(realpath -e "$4")

(cd "$checks" && sha256sum --quiet -c results.sha256)
cmp "$checks/inputs.sha256" "$src/snapshot.sha256"
(cd "$src" && sha256sum --quiet -c snapshot.sha256)
awk '$2=="math-public.ir"' "$root/tools/math/environments.sha256" > "$out/upstream.sha256"
(cd "$input" && sha256sum --quiet -c "$out/upstream.sha256")
(
    cd "$root"
    sha256sum tools/math/{environments.sha256,Extract.lean,native/correspond.cpp} \
        tools/math/ports/{Correspond.lean,CorrespondModels.lean,GeneralModels.lean,SchemaBridges.lean,correspond.sh} \
        compiler/driver/src/{math_parser.cpp,math_schema.hpp} tools/math/backlog/general/checks/results.sha256
) > "$out/inputs.sha256"
bash "$root/tools/math/native.sh" correspond "$src" "$input/math-public.ir" "$checks" "$out"
if [[ $# == 5 ]]; then
    mv "$out/pairs.tsv" "$out/all.tsv"
    awk -F '\t' 'FILENAME==ARGV[1] {
        if(NF!=1 || !$1 || wanted[$1]++)exit 2
        n++
        next
    }
    $1 in wanted {print; delete wanted[$1]}
    END {if(!n || length(wanted))exit 2}' "$ids" "$out/all.tsv" > "$out/pairs.tsv"
fi

cp "$root/tools/math/Extract.lean" "$here"/{GeneralModels,SchemaBridges,CorrespondModels,Correspond}.lean "$out/"
cd "$lib"
[[ $(git rev-parse HEAD) == f897ebcf72cd16f89ab4577d0c826cd14afaafc7 ]]
git diff --quiet HEAD -- Mathlib Mathlib.lean lean-toolchain lake-manifest.json
[[ $(lean --githash) == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$path"
cd "$out"
# Load Mathlib once. Only concatenate local proof modules, in dependency
# order, with isolated options. Refuse any change of the import headers.
lean -j "$jobs" -o Extract.olean Extract.lean
cp Correspond.lean Pass.lean
for name in GeneralModels SchemaBridges; do
    printf 'import Mathlib\n' | cmp - <(head -1 "$name.lean")
done
printf 'import GeneralModels\n' | cmp - <(head -1 CorrespondModels.lean)
printf 'import %s\n' Mathlib Extract CorrespondModels SchemaBridges | cmp - <(head -4 Pass.lean)
{
    printf 'import Mathlib\nimport Extract\n'
    for name in GeneralModels SchemaBridges CorrespondModels; do
        printf '\nsection\n'
        tail -n +2 "$name.lean"
        printf '\nend\n'
    done
    tail -n +5 Pass.lean
} > Correspond.lean
export CPPL_PAIRS="$out/pairs.tsv" CPPL_COMPARE="$out/outcomes.tsv"
lean -j "$jobs" Correspond.lean > replay.log 2>&1 || {
    tail -12 replay.log >&2
    exit 1
}
grep '^CPPLGeneral\.' replay.log | cmp - "$here/general-bridges.tsv"
cut -f1-5 pairs.tsv | cmp - <(cut -f1-5 outcomes.tsv)
awk -F '\t' 'NF!=7 || seen[$1]++ {exit 2}
    $6=="defeq" || $6=="transport" {if($7=="-")exit 2; n++}
    {counts[$3 "\t" $6]++}
    END {
        if(!NR)exit 2
        for(i in counts) print i "\t" counts[i]
        print "total\tcompared\t" NR
        print "total\tconfirmed\t" n+0
    }' outcomes.tsv | sort > totals.tsv
count=$(awk -F '\t' '$2=="confirmed"{print $3}' totals.tsv)
grep -Fxq "Replayed $count correspondence certificates" replay.log
grep '^axiom ' replay.log | sort > lean-axioms
gzip -n -9 -c outcomes.tsv > outcomes.tsv.gz
(cd "$root" && sha256sum --quiet -c "$out/inputs.sha256")
(cd "$input" && sha256sum --quiet -c "$out/upstream.sha256")
sha256sum inputs.sha256 lean-axioms outcomes.tsv.gz totals.tsv > comparison.sha256
cat totals.tsv

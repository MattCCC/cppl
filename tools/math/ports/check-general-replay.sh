#!/usr/bin/env bash
# Synthetic regression data only. No entry here is a library candidate.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
bin=$(realpath -e "${1:?directory containing cppl and cppl-recheck}")
out=$(mktemp -d "${2:?scratch directory}/general-test.XXXXXXXX")
cd "$out"
mkdir run
printf '%s\t%s\n' \
    positive 'law math_Lean_positive(@Prop x0, @Prop x1) proves (((x0 && x1) ==> x0));' \
    negative 'law math_Lean_negative(@Prop x0, @Prop x1) proves (((x0 && x1) ==> (!x0)));' \
    missing 'law math_Lean_missing(@N x0) proves (LeanUnknown(x0));' > run/laws.tsv
printf 'missing\tLeanUnknown\tc:Unknown\tdefinition\n' > run/references.tsv
awk -F '\t' 'BEGIN{OFS=FS} {m=($1=="missing"); print $1,m?"requires-model":"native-syntax",m+0,"-",p+0,length($0)+1,"-";p+=length($0)+1}' run/laws.tsv > run/index.tsv
(cd run && sha256sum index.tsv laws.tsv references.tsv > snapshot.sha256)
bash "$here/general-replay.sh" run "$bin" first
printf 'positive\n' | cmp - <(cut -f1 first/replayed)
printf 'negative\n' | cmp - <(cut -f2 first/rejected)
printf 'missing\trequires-model\n' | cmp - first/models.tsv
CPPL_MATH_BATCH_SIZE=1 CPPL_MATH_REPLAY_JOBS=2 bash "$here/general-replay.sh" run "$bin" parallel
cmp first/replayed parallel/replayed
cmp first/rejected parallel/rejected
mkdir partial
touch partial/partitioned
cp -r parallel/part-000000.work partial/
bash "$here/general-replay.sh" run "$bin" resumed partial
cmp first/replayed resumed/skipped
cmp first/rejected resumed/rejected
mkdir bad-bin
cp "$bin/cppl" bad-bin/
ln -s /bin/false bad-bin/cppl-recheck
if CPPL_MATH_BATCH_SIZE=1 bash "$here/general-replay.sh" run bad-bin failed; then exit 1; fi
test ! -f failed/completed.sha256
# Exercise the same inventory check as full archives on synthetic evidence.
mkdir proofs
for part in first/*.work; do
    [[ -s $part/replay ]] || continue
    batch=proofs/$(sha256sum "$part/batch.ev" | cut -d' ' -f1)
    mkdir "$batch"
    cp "$part/batch.ev" "$part/names" "$batch/"
done
bash "$here/recheck-batches.sh" proofs "$bin/cppl-recheck"
expect_batch_rejection() {
    if bash "$here/recheck-batches.sh" proofs "$bin/cppl-recheck" > rejected-batch.log 2>&1; then
        echo 'accepted a mismatched batch' >&2
        exit 1
    fi
}
cp "$batch/names" expected
printf '%s\n' math_Lean_negative > "$batch/names"
expect_batch_rejection
cat expected expected > "$batch/names"
expect_batch_rejection
cp expected "$batch/names"
printf '%s\n' truncated > "$batch/batch.ev"
expect_batch_rejection
bash "$here/general-replay.sh" run "$bin" delta first
cmp first/all delta/skipped
test ! -s delta/replayed
test ! -s delta/queue
printf 'negative\n' > ids
bash "$here/general-replay.sh" run "$bin" subset ids
cmp ids <(cut -f2 subset/rejected)
test ! -s subset/replayed
printf 'missing\n' > ids
if bash "$here/general-replay.sh" run "$bin" unresolved ids; then exit 1; fi
printf 'positive\npositive\n' > ids
if bash "$here/general-replay.sh" run "$bin" duplicate ids; then exit 1; fi
# A changed proposition with the same name must be scheduled again.
sed -i 's/==> x0/==> (!x1)/' run/laws.tsv
awk -F '\t' 'BEGIN{OFS=FS} NR==FNR{bytes[$1]=length($0)+1;next} {$5=p+0;$6=bytes[$1];p+=$6;print}' \
    run/laws.tsv run/index.tsv > indices
mv indices run/index.tsv
(cd run && sha256sum index.tsv laws.tsv references.tsv > snapshot.sha256)
bash "$here/general-replay.sh" run "$bin" changed first
printf 'positive\n' | cmp - <(cut -f2 changed/rejected)
test ! -s changed/replayed
: > run/references.tsv
(cd run && sha256sum index.tsv laws.tsv references.tsv > snapshot.sha256)
if bash "$here/general-replay.sh" run "$bin" inconsistent; then exit 1; fi
test ! -f inconsistent/completed.sha256
echo 'general replay regression checks passed'

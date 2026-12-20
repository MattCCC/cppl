#!/usr/bin/env bash
# Reconstruct the public text. No prover, downloaded files or trust decisions.
# Optional pinned environments also check every D1 record and binder role.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
math=$(dirname "$here")
if (( $# != 1 && $# != 3 && $# != 4 )); then
    echo "usage: check-release.sh SCRATCH [PORT_RUN INPUT [NEW_IDS]]" >&2
    exit 2
fi
work=$(mktemp -d "${1:?scratch directory}/release.XXXXXXXX")
echo "$work"
source_ir=$math/library.ir
cut -f1 "$here/release.tsv" > "$work/ids"
if (( $# == 4 )); then
    cp "$4" "$work/ids"
fi
test -s "$work/ids"
sort -cu "$work/ids"
subset() {
    awk -F '\t' -v column="$1" '
        NR==FNR {if (NF!=1 || $1!~/^(Stdlib|mathcomp)\./) exit 2; wanted[$1]; next}
        $column in wanted {
            if (seen[$column]++ || (column==3 && ($1!="D1" || $2!="rocq")) ||
                (column==1 && ($2!~/^[vh]+$/ || $3!="prop"))) exit 2
            print
        }
        END {if (length(seen)!=length(wanted)) exit 2}
    ' "$work/ids" "$2" | sort
}
if (( $# >= 3 )); then
    awk '$2=="math-boot.ir"' "$math/environments.sha256" | (cd "$3" && sha256sum -c -)
    awk '$2=="rocq.roles"' "$here/roles.sha256" | (cd "$2/roles" && sha256sum -c -)
    source_ir=$3/math-boot.ir
    subset 1 "$2/roles/rocq.roles" > "$work/roles"
else
    awk -F '\t' '{print $1 "\t" $2 "\tprop"}' "$here/release.tsv" > "$work/roles"
fi
subset 3 "$source_ir" > "$work/schema.ir"
awk -f "$math/dependencies.awk" "$work/schema.ir" > "$work/order"
bash "$math/native.sh" release-units "$work/schema.ir" "$work/roles" > "$work/units"
bash "$math/native.sh" lower "$work/errors" < "$work/units" > "$work/release.tsv"
test ! -s "$work/errors"
cut -f1 "$work/release.tsv" | cmp - "$work/ids"
cat "$work/schema.ir" "$work/release.tsv" | sha256sum > "$work/release.sha256"
if (( $# != 4 )); then
    subset 3 "$math/library.ir" | cmp - "$work/schema.ir"
    cmp "$here/release.tsv" "$work/release.tsv"
    cmp "$here/release.sha256" "$work/release.sha256"
    # Check the selection against the other released declarations and
    # itself, using both the pre-presentation and published statements.
    mkdir "$work/render"
    bash "$math/render.sh" "$math/library.ir" "$work/render"
    awk -F '\t' 'BEGIN{OFS=FS}
        {print ($1~/^Stdlib[.]/?"stdlib":"mathcomp"),$1,$3}
    ' "$work/release.tsv" > "$work/candidates"
    for form in original translated; do
        # Reproduce the original review before later typed imports.
        awk -v schema=1 -f "$here/release-view.awk" "$here"/{recovered,accepted}.tsv \
            "$work/render/$form" > "$work/base"
        bash "$math/native.sh" shortlist "$work/base" "$work/candidates" "$math/local.txt" \
            > "$work/$form.accepted"
        cut -f2 "$work/$form.accepted" | cmp - "$work/ids"
        # Also compare with the current library. Reject duplicate statements,
        # missing rows and any change to the reviewed strict-premise matches.
        awk -F '\t' '$2!~/^law math_Rocq_/' "$work/render/$form" > "$work/current"
        bash "$math/native.sh" shortlist "$work/current" "$work/candidates" "$math/local.txt" \
            --decisions > "$work/$form.decisions"
        cut -f2 "$work/$form.decisions" | cmp - "$work/ids"
        awk -F '\t' '$3=="restricted"{print $2 FS $4; next} $3!="review"{exit 2}' \
            "$work/$form.decisions" | cmp - "$here/typed-generalizations.tsv"
    done
fi
# Never publish output from a failed conversion.
for mode in missing sort; do
    awk -F '\t' -v mode="$mode" 'BEGIN{OFS=FS}
        NR==1 {if (mode=="missing") next; $3="type"} {print}
    ' "$work/roles" > "$work/mutated"
    if bash "$math/native.sh" release-units "$work/schema.ir" "$work/mutated" > "$work/mutation" 2> "$work/error"; then
        echo "accepted role mutation $mode" >&2
        exit 1
    fi
    grep -Eq 'missing roles|empty selection|invalid selected role' "$work/error"
done
wc -l "$work/release.tsv"

#!/usr/bin/env bash
# Non-destructive selection. Read tab-separated source and short ID pairs.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
replay=$(cd "${1:?replay directory}" && pwd)
input=$(dirname "$replay")
run=$(mktemp -d "$replay/selection.XXXXXXXX")
awk -F '\t' -f "$here/direct.awk" -f - "${2:?selection TSV}" "$replay/review" \
    "$input/stdlib.ir" "$input/mathcomp.ir" "$input/lean.ir" \
    "$input/finset.ir" "$input/bitvec.ir" "$input/list.ir" "$input/fin.ir" "$input/set.ir" \
    "$input/binary.ir" "$input/interval.ir" "$input/boolean.ir" "$input/lattice.ir" "$input/maps.ir" \
    "$input/dictionary.ir" "$input/multiset.ir" "$input/vector.ir" > "$run/additions" <<'AWK'
    FILENAME==ARGV[1] {
        if(NF!=2 || requested[$1,$2]++) exit 2
        next
    }
    FILENAME==ARGV[2] {
        if (($1,$2) in requested) {
            id=$2
            if ($1=="lean" && id~/^Generic(Int|Nat|Bool|Set)\.ext_/) {
                sub(/^Generic/,"Nested",id);sub(/\.ext_/,".",id)
                gsub(/_d/,".",id);gsub(/_p/,"\047",id)
                gsub(/_a/,"@",id);gsub(/_u/,"_",id)
            } else if (($1=="lean" || $1=="stdlib") && sub(/^(Nat|Bool|Z|Pos|BN)\.ext_/,"",id)) {
                gsub(/_d/,".",id);gsub(/_p/,"\047",id)
                gsub(/_a/,"@",id);gsub(/_u/,"_",id)
            } else if ($1=="lean") sub(/^Z\./,"Int.",id)
            if ($1=="mathcomp") sub(/^MC\./,"mathcomp.boot.ssrnat.",id)
            if ($1=="mathcomp") sub(/^List\.rocq_mc_/,"mathcomp.boot.seq.",id)
            if ($1=="stdlib") sub(/^List\.rocq_std_/,"Stdlib.Lists.List.",id)
            if ($1=="stdlib") {
                if (id~/^(Nat2Z|Z2Nat|Zabs2Nat)\./) id="Stdlib.ZArith.Znat." id
                sub(/^Bool\./,"Stdlib.Bool.Bool.",id)
                sub(/^BN\./,"Stdlib.NArith.BinNat.N.",id)
                sub(/^Pos\./,"Stdlib.PArith.BinPos.Pos.",id)
                sub(/^Omega\./,"Stdlib.omega.OmegaLemmas.",id)
                sub(/^Z\./,"Stdlib.ZArith.BinInt.Z.",id)
                sub(/^Nat\./,"Stdlib.Arith.PeanoNat.Nat.",id)
            }
            wanted[($1=="lean"?"lean":"rocq"),id]=1
            delete requested[$1,$2]
        }
        next
    }
    {
        lookup=directID~/(\.qualified_|^List\.(natural|array|vector|multiset)_|^Option\.std_|^GenericBool\.logic_|^Generic(Int|Nat|Bool)\.(unfold|rewrite)_)/?directID:$3
        if(($2,lookup) in wanted){print; delete wanted[$2,lookup]; selected++}
    }
    END {
        if (!selected) exit 3
        for (k in requested) exit 4
        for (k in wanted) exit 5
    }
AWK
awk -F '\t' 'FILENAME==ARGV[1]{keep[$1,$2]=1;next} ($1,$2) in keep' \
    "$2" "$replay/review" > "$run/selected.tsv"
probe=$(bash "$here/premises.sh" "$run" "$run/selected.tsv")
if [[ -s $probe/contradicted ]]; then
    echo "Contradictory premises, see $probe/contradicted" >&2
    exit 2
fi
sort -u "$run/additions" "$here/library.ir" > "$run/library.ir"
awk -f "$here/dependencies.awk" "$run/library.ir" > "$run/dependency-order"
# A different view can become identical after rendering. Audit the full
# candidate library before handing its path to a publishing command.
mkdir "$run/stage"
bash "$here/render.sh" "$run/library.ir" "$run/stage"
for view in original translated; do
    bash "$here/native.sh" shortlist "$run/stage/$view" /dev/null "$here/local.txt" --audit \
        > /dev/null 2> "$run/$view.audit"
    if grep -m1 '^same-form' "$run/$view.audit" >&2; then exit 2; fi
done
echo "$run/library.ir"

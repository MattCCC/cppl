#!/usr/bin/env bash
# Stage 2. Require the exact complete environment dumps, even for a small selection.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
src=$(cd "${1:?directory with math-rocq.ir, math-boot.ir and math-public.ir}" && pwd)
run=$(mktemp -d "$src/discovery.XXXXXXXX")
echo "$run"
cd "$src"
sha256sum -c "$here/environments.sha256" >&2
cd "$run"
# Keep the full input on disk. Discard out-of-domain types before tokenization.
# All selected records including proof dependency lists must match byte for byte.
awk -F '\t' '
    NR==FNR {wanted[$2,$3]=$0; next}
    NF!=7 || $1!="D1" {exit 2}
    $2=="rocq" && FILENAME==ARGV[3] && index($3,"mathcomp.")!=1 {next}
    {
        if (($2,$3) in wanted) {
            if ($0!=wanted[$2,$3] || seen[$2,$3]++) exit 3
            print $0 > "matched"
        }
        if ($2=="lean") source="lean"
        else if (index($3,"mathcomp.")==1) source="mathcomp"
        else source="stdlib"
        if (indexed[$2,$3]++) exit 4
        if (FILENAME==ARGV[13] || FILENAME==ARGV[14]) {
            split($3,path,".")
            view=FILENAME==ARGV[13]?"Exposed":"Rewritten"
            carrier=substr(path[1],length(view)+1)
            if ($2!="lean" || carrier!~/^(Int|Nat|Bool)$/ ||
                $3!=view carrier "." $7 || !($7 in modules) ||
                modules[$7]!=$4 || $5!~("^[phs]:[^ ]+ c:" carrier " "))exit 12
            print $0 > "lean.ir"
            next
        }
        if (FILENAME==ARGV[12]) {
            if ($2!="lean" || $3!="LogicBool." $7 || !($7 in modules) ||
                modules[$7]!=$4 || $5!~/^p:a c:Bool p:b c:Bool /)exit 11
            print $0 > "lean.ir"
            next
        }
        if (FILENAME==ARGV[9] || FILENAME==ARGV[10] || FILENAME==ARGV[11]) {
            origin=$3
            if (FILENAME==ARGV[9] && $3!~/^Nested(Int|Nat)\./)exit 9
            if (FILENAME==ARGV[10] && $3!~/^NestedBool\./)exit 9
            if (FILENAME==ARGV[11] && $3!~/^NestedSet\./)exit 9
            if ($2!="lean" || !sub(/^Nested(Int|Nat|Bool|Set)\./,"",origin) ||
                origin!=$7 || !(origin in modules) || modules[origin]!=$4) exit 9
            if($3~/^Nested(Nat\.Set|(Nat|Int)\.Finset)\./ && $5~/c:(Set|Finset)\.u?I[coi][coi]@/)
                print $0 > "interval.ir"
            else print $0 > (FILENAME==ARGV[11]?"lattice.ir":($3~/^NestedNat\.(List|Array)\./?"list.ir":"lean.ir"))
            next
        }
        if (FILENAME==ARGV[5]) {
            # Derived applications do not increase the upstream inventory.
            origin=$3
            if ($2!="lean" || !sub(/^Generic(Int|Nat)\./,"",origin) ||
                origin!=$7 || modules[origin]!=$4) exit 5
            print $0 > "lean.ir"
            next
        }
        if (FILENAME==ARGV[8]) {
            origin=$3
            if ($2!="lean" || !sub(/^GenericSet\./,"",origin) ||
                origin!=$7 || modules[origin]!=$4) exit 8
            print $0 > "lattice.ir"
            next
        }
        if (FILENAME==ARGV[7]) {
            origin=$3
            if ($2!="lean" || !sub(/^GenericBool\./,"",origin) ||
                origin!=$7 || modules[origin]!=$4) exit 7
            print $0 > "boolean.ir"
            next
        }
        if (FILENAME==ARGV[6]) {
            origin=$3
            if ($2!="lean" || !sub(/^IntervalInt\./,"Set.",origin) ||
                origin!=$7 || modules[origin]!=$4) exit 6
            print $0 > "interval.ir"
            next
        }
        if ($2=="lean") modules[$3]=$4
        declarations++
        if (source=="lean" && index($4,"Mathlib.")==1) mathlib++
        if ($6!="-") types+=split($6,refs,",")
        if ($7!="-") bodies+=split($7,refs,",")
        if ($2=="rocq" && $3~/^Stdlib\.(omega\.OmegaLemmas|NArith\.BinNat\.N|PArith\.BinPos\.Pos)\.[a-zA-Z0-9_]+$/) {
            print $0 > "binary.ir"
            next
        }
        if ($2=="rocq" && $3~/^(Stdlib\.Lists\.List|mathcomp\.boot\.seq)\.[a-zA-Z0-9_]+$/) {
            print $0 > "list.ir"
            next
        }
        if ($2=="lean" && $3~/^Std\.(Ext)?(Tree|Hash)(Map|Set)\./){
            print $0 > "dictionary.ir"
            next
        }
        if ($2=="lean" && $3~/^(Option|Function)\./ && $5~/^[phs]:[^ ]+ u:[^ ]+ /){
            if($3~/^(Function|Option)\.qualified_[a-zA-Z0-9_]*$/)exit 10
            print $0 > "maps.ir"
            next
        }
        if ($2=="lean" && $3~/^List\.(rocq|natural|array|multiset|vector)_/)exit 13
        if ($2=="lean" && $3~/^(Multiset|Vector)\./){
            print $0 > ($3~/^Multiset\./?"multiset.ir":"vector.ir")
            next
        }
        if ($2=="lean" && $3~/^Array\./) {
            print $0 > "list.ir"
            next
        }
        if ($2=="lean" && $3~/^U?Int(8|16|32|64)\./) {print > "bitvec.ir"; next}
        if ($2=="lean" && $3~/^(Finset|BitVec|List|Fin|Set)\./) {
            if ($3~/^[A-Za-z0-9]+\.qualified_[a-zA-Z0-9_]*$/)exit 10
            split($3,path,".")
            print $0 > (tolower(path[1]) ".ir")
            next
        }
        if ($3~/^(Nat|Int|Bool|Stdlib\.Bool\.Bool|Stdlib\.Arith\.PeanoNat\.Nat|Stdlib\.ZArith\.Znat\.(Z2Nat|Zabs2Nat|Nat2Z)|Stdlib\.ZArith\.BinInt\.Z|mathcomp\.boot\.ssrnat)\.[a-zA-Z0-9_]+$/)
            print $0 > (source ".ir")
        else if((source=="lean" && $5~/^[phs]:[^ ]+ c:(Nat|Bool|Int) /) || source=="stdlib")
            print $0 > "scalars.d1"
        else print source, $3, "namespace" > "other"
    }
    END {
        print "declarations",declarations > "counts"
        print "mathlib",mathlib > "counts"
        print "type_references",types > "counts"
        print "body_references",bodies > "counts"
    }' "$here/library.ir" "$src/math-rocq.ir" "$src/math-boot.ir" "$src/math-public.ir" "$src/math-special.ir" "$src/math-interval.ir" "$src/math-boolean.ir" "$src/math-lattice.ir" "$src/math-nested.ir" "$src/math-nested-bool.ir" "$src/math-nested-set.ir" "$src/math-logic.ir" "$src/math-exposed.ir" "$src/math-rewritten.ir"
sort matched | cmp - "$here/library.ir"
awk -F '\t' -v dispatch=1 -f "$here/direct.awk" scalars.d1
awk -f "$here/dependencies.awk" "$here/library.ir" > dependency-order
if [[ ${2:-} == --partitions ]]; then exit 0; fi
bash "$here/propose.sh"
wc -l other *.unsupported *.refused aliases candidates >&2

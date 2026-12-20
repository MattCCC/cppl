#!/usr/bin/env bash
# SPEC CXXTYPE-006, CXXTYPE-012, CXXTYPE-015, CXXTYPE-016
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../.." && pwd)
mkdir -p "$root/tmp/families"
work=$(mktemp -d "$root/tmp/families/test-m.XXXXXXXX")
echo "$work"
export CPPL_MATH_INPUT=$work
cp "${1:?complete Multiset.ir}" "$work/math-public.ir"
cd "$work"
bash "$here/run.sh" math-public.ir out
[[ $(wc -l < out/origins.tsv) -eq $(wc -l < out/candidates.tsv) ]]
cut -f3 math-public.ir | sort > names
{ cut -f2 out/origins.tsv; cut -f1 out/rejected.tsv; } | sort | cmp - names
grep -F 'law math_List_multiset_add_5fcomm(' out/candidates.tsv | grep -qF '@Map<@Z,@N>'
grep -F 'law math_List_multiset_count_5ferase_5fself(' out/candidates.tsv | grep -qF ' - @N(1)'
grep -F 'law math_List_multiset_cons_5fle_5fcons(' out/candidates.tsv | grep -qF ' <= '
grep -F 'law math_List_multiset_cons_5fsubset_5fcons(' out/candidates.tsv | grep -qF ' -> '
grep -F 'law math_List_multiset_card_5fcons(' out/candidates.tsv | grep -qF 'exists (@Seq<@N>'
grep -F 'law math_List_multiset_mem_5fIco(' out/candidates.tsv | grep -qF '(e4 <= e6) && (e6 < e5)'
grep -F 'law math_List_multiset_map_5fcons(' out/candidates.tsv | grep -qF '(at(tally2, j) + '
grep -F 'law math_List_multiset_prod_5fmap_5fmul(' out/candidates.tsv | grep -qF 'at(acc1, @N(0)) == @Z(1)'
grep -F 'law math_List_multiset_sum_5fmap_5fadd(' out/candidates.tsv | grep -qF 'at(acc1, @N(0)) == @Z(0)'
grep -F 'law math_List_multiset_range_5fadd(' out/candidates.tsv | grep -qF '(key1 < n1) ? @N(0)'
grep -F 'law math_List_multiset_card_5ftoFinset(' out/candidates.tsv | grep -qF 'exists (@Seq<@N> ones'
grep -F 'law math_List_multiset_sup_5fcons(' out/candidates.tsv | grep -qF 'value1 <= peak1'
grep -F 'law math_List_multiset_filterMap_5fcons_5fsome(' out/candidates.tsv |
    grep -qF 'contains(partial3, at(m5, j)) && (at(partial3, at(m5, j)) == point2)'
grep -F 'law math_List_multiset_pmap_5fcons(' out/candidates.tsv | grep -qF 'contains(p3, e'
grep -F 'law math_List_multiset_foldr_5fcons(' out/candidates.tsv | grep -qF 'contains(weight3, at(m7, j))'
awk -F '\t' 'BEGIN {OFS=FS}
    $3=="Multiset.mem_cons"{print}
    $3=="Multiset.foldr_cons"{if(!sub(/LeftCommutative/,"RightCommutative",$5))exit 2;print}
    $3=="Multiset.pmap_cons"{if(!sub(/Multiset.mem_cons_self/,"Unknown",$5))exit 2;print}
    $3=="Multiset.filterMap_cons_none"{if(!sub(/Option.none/,"Option.some",$5))exit 2;print}
    $3=="Multiset.mem_Ico"{if(!sub(/Multiset.Ico/,"Multiset.Ioc",$5))exit 2;print}
    $3=="Multiset.prod_cons"{if(!sub(/CommMonoid.toMonoid/,"Bad.toMonoid",$5))exit 2;print}
    $3=="Multiset.map_cons"{if(!sub(/Multiset.map/,"Multiset.filter",$5))exit 2;print}
    $3=="Multiset.sup_cons"{if(!sub(/OrderBot/,"OrderTop",$5))exit 2;print}
    $3=="Multiset.coe_ndinter"{if(!sub(/List.instInter/,"List.instUnion",$5))exit 2;print}
    $3=="Multiset.add_comm"{sub("Multiset.instAdd","Bogus.instAdd",$5);print}
    $3=="Multiset.count_cons"{sub("c:Nat","c:Int",$5);print}
    $3=="Multiset.count_erase_self"{sub(" v:2 "," v:99 ",$5);print}
    $3=="Multiset.add_assoc"{$5=$5 " v:0";print}
    $3=="Multiset.count_zero"{$7="-";print}
    $3=="Multiset.ndunion_le"{$5=substr($5,1,length($5)-1);print}
    $3=="Multiset.mem_add"{$5="a:999999999 c:Eq";print}
    $3=="Multiset.add_zero"{$5="";print}' math-public.ir > mutations
bash "$here/run.sh" mutations negative
[[ $(wc -l < negative/rejected.tsv) == 16 && $(wc -l < negative/origins.tsv) == 1 ]]
grep -Fxq $'List.multiset_mem_5fcons\tMultiset.mem_cons' negative/origins.tsv
: > empty
bash "$here/run.sh" empty none
[[ ! -s none/candidates.tsv && ! -s none/rejected.tsv && ! -s none/origins.tsv ]]
cat mutations mutations > duplicate
if bash "$here/run.sh" duplicate bad; then exit 1; fi

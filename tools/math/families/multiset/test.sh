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
grep -F 'law math_List_multiset_add_5fcomm(' out/candidates.tsv | { grep -qF '@Map<@Z,@N>' && cat > /dev/null; }
grep -F 'law math_List_multiset_count_5ferase_5fself(' out/candidates.tsv | { grep -qF ' - @N(1)' && cat > /dev/null; }
grep -F 'law math_List_multiset_cons_5fle_5fcons(' out/candidates.tsv | { grep -qF ' <= ' && cat > /dev/null; }
grep -F 'law math_List_multiset_cons_5fsubset_5fcons(' out/candidates.tsv | { grep -qF ' ==> ' && cat > /dev/null; }
grep -F 'law math_List_multiset_card_5fcons(' out/candidates.tsv | { grep -qF 'exists (@Seq<@N>' && cat > /dev/null; }
grep -F 'law math_List_multiset_mem_5fIco(' out/candidates.tsv | { grep -qF '(e4 <= e6) && (e6 < e5)' && cat > /dev/null; }
grep -F 'law math_List_multiset_map_5fcons(' out/candidates.tsv | { grep -qF '(at(tally2, j) + ' && cat > /dev/null; }
grep -F 'law math_List_multiset_prod_5fmap_5fmul(' out/candidates.tsv | { grep -qF 'at(acc1, @N(0)) == @Z(1)' && cat > /dev/null; }
grep -F 'law math_List_multiset_sum_5fmap_5fadd(' out/candidates.tsv | { grep -qF 'at(acc1, @N(0)) == @Z(0)' && cat > /dev/null; }
grep -F 'law math_List_multiset_range_5fadd(' out/candidates.tsv | { grep -qF '(key1 < n1) ? @N(0)' && cat > /dev/null; }
grep -F 'law math_List_multiset_card_5ftoFinset(' out/candidates.tsv | { grep -qF 'exists (@Seq<@N> ones' && cat > /dev/null; }
grep -F 'law math_List_multiset_sup_5fcons(' out/candidates.tsv | { grep -qF 'value1 <= peak1' && cat > /dev/null; }
grep -F 'law math_List_multiset_filterMap_5fcons_5fsome(' out/candidates.tsv |
    { grep -qF 'contains(partial3, at(m5, j)) && (at(partial3, at(m5, j)) == point2)' && cat > /dev/null; }
grep -F 'law math_List_multiset_pmap_5fcons(' out/candidates.tsv | { grep -qF 'contains(p3, e' && cat > /dev/null; }
grep -F 'law math_List_multiset_foldr_5fcons(' out/candidates.tsv | { grep -qF 'contains(weight3, at(m7, j))' && cat > /dev/null; }
grep -F 'law math_List_multiset_gcd_5fcons(' out/candidates.tsv |
    { grep -qF '(probe1 == @N(0)) ? value2 : (value2 % probe1)' && cat > /dev/null; }
grep -F 'law math_List_multiset_lcm_5fcons(' out/candidates.tsv |
    { grep -qF '(value2 == @N(0)) ? probe1 : (probe1 % value2)' && cat > /dev/null; }
grep -F 'law math_List_multiset_pair_5fcomm(' out/candidates.tsv |
    { grep -qF '((key1 == e3) ? @N(1) : @N(0)) + ((key1 == e2)' && cat > /dev/null; }
grep -F 'law math_List_multiset_cons_5fproduct(' out/candidates.tsv |
    { grep -qF '* (contains(m5, second1)' && cat > /dev/null; }
grep -F 'law math_List_multiset_join_5fcons(' out/candidates.tsv |
    { grep -qF 'contains(at(bags3, j), point3)' && cat > /dev/null; }
grep -F 'law math_List_multiset_mem_5fbind(' out/candidates.tsv |
    { grep -qF 'at(total1, j) + (contains(kernelMap5, at(m4, j))' && cat > /dev/null; }
grep -F 'law math_List_multiset_mem_5fdisjSum(' out/candidates.tsv |
    { grep -qF '(isRight5 ? (contains(m4, tagged5) ? at(m4, tagged5) : @N(0)) : (contains(m3, tagged5)' && cat > /dev/null; }
grep -F 'law math_List_multiset_map_5fdisjSum(' out/candidates.tsv |
    { grep -qF '@Map<@Z,@Z> rightFn6, @Map<@Z,@Z> sumFn6' && cat > /dev/null; }
grep -F 'law math_List_multiset_disjSum_5fstrictMono_5fleft(' out/candidates.tsv |
    { grep -qF '(!(forall (@Z item) { (((contains(larger, item)' && cat > /dev/null; }
grep -F 'law math_List_multiset_length_5fndinsert_5fof_5fmem(' out/candidates.tsv |
    { grep -qF '? @N(0) : @N(1))) == size(items4)' && cat > /dev/null; }
grep -F 'law math_List_multiset_prod_5ftoList(' out/candidates.tsv |
    { grep -qF '(at(acc1, j) * at(m3, j))' && cat > /dev/null; }
grep -F 'law math_List_multiset_attach_5fmap_5fval(' out/candidates.tsv |
    { grep -qF '(at(m2, j) == point2)' && cat > /dev/null; }
grep -F 'law math_List_multiset_Nat_2eantidiagonal_5fsucc_5fsucc_27(' out/candidates.tsv |
    { grep -qF '((@N(0) < first1) && (@N(0) < second1))' && cat > /dev/null; }
grep -F 'law math_List_multiset_Nat_2emem_5fantidiagonal(' out/candidates.tsv |
    { grep -qF '((tuple2 + snd2) == n1) ? @N(1) : @N(0)' && cat > /dev/null; }
grep -F 'law math_List_multiset_Nat_2emap_5fswap_5fantidiagonal(' out/candidates.tsv |
    { grep -qF '((second1 + first1) == n1)' && cat > /dev/null; }
grep -F 'law math_List_multiset_prod_5feq_5ffoldr(' out/candidates.tsv |
    { grep -qF '(@Z(1) * at(acc1, size(m3)))' && cat > /dev/null; }
grep -F 'law math_List_multiset_sum_5feq_5ffoldl(' out/candidates.tsv |
    { grep -qF '(@Z(0) + at(acc1, size(m3)))' && cat > /dev/null; }
grep -F 'law math_List_multiset_foldr_5fswap(' out/candidates.tsv |
    { grep -qF 'contains(weight3, at(m6, j))' && cat > /dev/null; }
grep -F 'law math_List_multiset_inf_5fcoe(' out/candidates.tsv |
    { grep -qF '@Seq<@N> list4, @Map<@N,@N> hist1, @N peak2' && cat > /dev/null; }
grep -F 'law math_List_multiset_map_5ferase(' out/candidates.tsv |
    { grep -qF '(contains(hist4, e7) ? at(hist4, e7) : @N(0))) && (key2 == (contains(f5, e7)' && cat > /dev/null; }
grep -F 'law math_List_multiset_sum_5ferase(' out/candidates.tsv |
    { grep -qF '((at(m3, j) == e4) && (at(seen2, j) == @N(0))) ? @Z(0) : at(m3, j)' && cat > /dev/null; }
grep -F 'law math_List_multiset_prod_5fmap_5ferase(' out/candidates.tsv |
    { grep -qF '((at(m4, j) == e7) && (at(seen2, j) == @N(0))) ? @Z(1) : (contains(f5, at(m4, j))' && cat > /dev/null; }
awk -F '\t' 'BEGIN {OFS=FS}
    $3=="Multiset.map_erase"{if(!sub(/Function.Injective/,"Function.Surjective",$5))exit 2;print}
    $3=="Multiset.prod_erase"{if(!sub(/DecidableEq/,"Unknown",$5))exit 2;print}
    $3=="Multiset.sum_map_erase"{if(!sub(/Multiset.erase/,"Multiset.dedup",$5))exit 2;print}
    $3=="Multiset.foldl_swap"{if(!sub(/instLeftCommutativeOfRightCommutative/,"Unknown",$5))exit 2;print}
    $3=="Multiset.foldr_swap"{if(!sub(/v:5 v:0 v:1/,"v:5 v:1 v:0",$5))exit 2;print}
    $3=="Multiset.prod_eq_foldl"{if(!sub(/CommMagma.to_isCommutative/,"Unknown",$5))exit 2;print}
    $3=="Multiset.prod_eq_foldr"{if(!sub(/One.toOfNat1/,"Zero.toOfNat0",$5))exit 2;print}
    $3=="Multiset.sum_eq_foldr"{if(!sub(/AddSemigroup.to_isAssociative/,"Unknown",$5))exit 2;print}
    $3=="Multiset.inf_coe"{if(!sub(/SemilatticeInf.toMin/,"SemilatticeSup.toMax",$5))exit 2;print}
    $3=="Multiset.sup.eq_1"{if(!sub(/instAssociativeMax_mathlib/,"Unknown",$5))exit 2;print}
    $3=="Multiset.mem_cons"{print}
    $3=="Multiset.Nat.antidiagonal_succ"{if(!sub(/Nat\.succ/,"Nat.pred",$5))exit 2;print}
    $3=="Multiset.Nat.antidiagonal_zero"{if(!sub(/Multiset\.instSingleton/,"Unknown",$5))exit 2;print}
    $3=="Multiset.Nat.mem_antidiagonal"{if(!sub(/c:Nat /,"c:Int ",$5))exit 2;print}
    $3=="Multiset.Nat.map_swap_antidiagonal"{if(!sub(/Prod\.swap/,"Prod.fst",$5))exit 2;print}
    $3=="Multiset.mem_disjSum"{if(!sub(/Sum\.inl/,"Sum.inr",$5))exit 2;print}
    $3=="Multiset.disjSum_mono"{if(!sub(/Multiset\.instPartialOrder/,"Unknown",$5))exit 2;print}
    $3=="Multiset.length_ndinsert_of_mem"{if(!sub(/DecidableEq/,"Unknown",$5))exit 2;print}
    $3=="Multiset.prod_toList"{if(!sub(/CommMonoid\.toMonoid/,"Unknown",$5))exit 2;print}
    $3=="Multiset.attach_map_val"{if(!sub(/Subtype\.val/,"Unknown",$5))exit 2;print}
    $3=="Multiset.pair_comm"{if(!sub(/Multiset.instInsert/,"Finset.instInsert",$5))exit 2;print}
    $3=="Multiset.mem_powersetCard"{if(!sub(/Multiset.powersetCard/,"Multiset.powerset",$5))exit 2;print}
    $3=="Multiset.dvd_gcd"{if(!sub(/semigroupDvd/,"Unknown",$5))exit 2;print}
    $3=="Multiset.lcm_cons"{if(!sub(/GCDMonoid.lcm/,"GCDMonoid.gcd",$5))exit 2;print}
    $3=="Multiset.gcd_singleton"{if(!sub(/MonoidWithZeroHom.funLike/,"Unknown",$5))exit 2;print}
    $3=="Multiset.cons_product"{if(!sub(/Multiset.instSProd/,"List.instSProd",$5))exit 2;print}
    $3=="Multiset.bind_cons"{if(!sub(/Multiset.bind/,"Multiset.join",$5))exit 2;print}
    $3=="Multiset.join_add"{if(!sub(/Multiset.instAdd/,"Unknown",$5))exit 2;print}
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
[[ $(wc -l < negative/rejected.tsv) == 43 && $(wc -l < negative/origins.tsv) == 1 ]]
grep -Fxq $'List.multiset_mem_5fcons\tMultiset.mem_cons' negative/origins.tsv
: > empty
bash "$here/run.sh" empty none
[[ ! -s none/candidates.tsv && ! -s none/rejected.tsv && ! -s none/origins.tsv ]]
cat mutations mutations > duplicate
if bash "$here/run.sh" duplicate bad; then exit 1; fi

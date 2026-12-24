#!/usr/bin/env bash
# SPEC CXXTYPE-006, CXXTYPE-012, CXXTYPE-015, CXXTYPE-016
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../.." && pwd)
mkdir -p "$root/tmp/families"
work=$(mktemp -d "$root/tmp/families/test-v.XXXXXXXX")
echo "$work"
export CPPL_MATH_INPUT=$work
cp "$1" "$work/math-public.ir"
cd "$work"
bash "$here/run.sh" math-public.ir out
[[ $(wc -l < out/origins.tsv) -eq $(wc -l < out/candidates.tsv) ]]
cut -f3 math-public.ir | sort > names
{ cut -f2 out/origins.tsv; cut -f1 out/rejected.tsv; } | sort | cmp - names
grep -Fq $'List.vector_mem_5frange_27\tVector.mem_range\047' out/origins.tsv
grep -Fq $'List.vector_mem_5fiff_5fgetElem_3f\tVector.mem_iff_getElem?' out/origins.tsv
grep -F 'law math_List_vector_lex_5ftoArray(' out/candidates.tsv |
    { grep -qF '(pre1 < lex1) ==> contains(cmp3, at(s5, pre1))' && cat > /dev/null; }
grep -F 'law math_List_vector_any_5fbeq_27(' out/candidates.tsv |
    { grep -qF 'contains(at(cmp4, second1), third1))) ==> contains(cmp4, first1)' && cat > /dev/null; }
grep -F 'law math_List_vector_getD_5fmk(' out/candidates.tsv |
    { grep -qF '(n5 < n2) ? at(s3, n5) : e6' && cat > /dev/null; }
grep -F 'law math_List_vector_map_5finj(' out/candidates.tsv |
    { grep -qF 'forall (@Seq<@Z> input1) { ((size(input1) == n1) ==>' && cat > /dev/null; }
grep -F 'law math_List_vector_get_5ffind_3f_5fmem(' out/candidates.tsv |
    { grep -qF '&& (hit2 < n2))) proves' && cat > /dev/null; }
grep -F 'law math_List_vector_count_5fattach(' out/candidates.tsv |
    { grep -qF '(pos1 < n2) && (at(s4, pos1) == e5)' && cat > /dev/null; }
grep -F 'law math_List_vector_idRun_5ffoldrM(' out/candidates.tsv |
    { grep -qF 'at(fold1, @N(0)) == e5' && cat > /dev/null; }
grep -F 'law math_List_vector_finRange_5fsucc(' out/candidates.tsv |
    { grep -qF '(pos1 < (n1 + @N(1))) ==>' && cat > /dev/null; }
grep -F 'law math_List_vector_findM_3f_5ftoList(' out/candidates.tsv |
    { grep -qF 'contains(failed6, at(s7, hit2)) || contains(truth6, at(s7, hit2))' && cat > /dev/null; }
grep -F 'law math_List_vector_findSomeM_3f_5ftoArray(' out/candidates.tsv |
    { grep -qF '(!((hit2 < n4) && contains(failed6, at(s7, hit2))))' && cat > /dev/null; }
grep -F 'law math_List_vector_findSomeRevM_3f_5fmk(' out/candidates.tsv |
    { grep -qF 'contains(failed8, at(s6, (n3 - (hit2 + @N(1)))))' && cat > /dev/null; }
grep -F 'law math_List_vector_foldlM_5fpush(' out/candidates.tsv |
    { grep -qF '(contains(state3, n3) && (contains(transition9, at(state3, n3))' && cat > /dev/null; }
grep -F 'law math_List_vector_foldlM_5fappend(' out/candidates.tsv |
    { grep -qF 'contains(state3, n4) ? (contains(state4, @N(0)) && (at(state4, @N(0)) == at(state3, n4))) : (!contains(state4, @N(0)))' && cat > /dev/null; }
grep -F 'law math_List_vector_foldrM_5fmk(' out/candidates.tsv |
    { grep -qF '(contains(state1, j) && (contains(transition6, at(s8, (n4 - (j + @N(1)))))' && cat > /dev/null; }
grep -F 'law math_List_vector_foldlM_5fattachWith(' out/candidates.tsv |
    { grep -qF '(at(s6, pos1) == e8)) }) ==> contains(p7, e8))' && cat > /dev/null; }
grep -Fq $'Vector.foldrM_append\tdecode\tsize' out/rejected.tsv
grep -F 'law math_List_vector_contains_5fpush(' out/candidates.tsv |
    { grep -qF 'contains(at(cmp3, e6), at(s4, pos2))' && cat > /dev/null; }
grep -F 'law math_List_vector_count_5fpush(' out/candidates.tsv |
    { grep -qF 'contains(at(cmp2, at(s6, j)), e4)' && cat > /dev/null; }
grep -F 'law math_List_vector_count_5feq_5fzero(' out/candidates.tsv |
    { grep -qF '(at(s6, j) == e5)' && cat > /dev/null; }
grep -F 'law math_List_vector_count_5fflatten(' out/candidates.tsv |
    { grep -qF 'contains(at(cmp2, at(at(rows6, row2), j)), e5)' && cat > /dev/null; }
grep -F 'law math_List_vector_contains_5fflatten(' out/candidates.tsv |
    { grep -qF 'contains(at(cmp4, e6), at(at(rows5, pos2), pos3))' && cat > /dev/null; }
grep -F 'law math_List_vector_getElem_5fmapFinIdx(' out/candidates.tsv | { grep -qF '(n6 < n2)' && cat > /dev/null; }
grep -F 'law math_List_vector_getElem_5fflatten(' out/candidates.tsv | { grep -qF 'size(at(rows4, row4)) == n2' && cat > /dev/null; }
grep -F 'law math_List_vector_mem_5fzipIdx(' out/candidates.tsv | { grep -qF '(at(s5, pairPos1) == e3) && ((n6 + pairPos1) == n4)' && cat > /dev/null; }
grep -F 'law math_List_vector_unattach_5fpush(' out/candidates.tsv | { grep -qF 'contains(p3, at(s5, sub5))' && cat > /dev/null; }
grep -F 'law math_List_vector_find_3f_5fpush(' out/candidates.tsv | { grep -qF '(j < hit2) ==> (!contains(' && cat > /dev/null; }
grep -F 'law math_List_vector_foldl_5fpush(' out/candidates.tsv | { grep -qF 'at(fold1, @N(0)) == e5' && cat > /dev/null; }
grep -F 'law math_List_vector_lt_5ftrans(' out/candidates.tsv | { grep -qF '(pre1 < lex1) ==> ' && cat > /dev/null; }
grep -F 'law math_List_vector_isEqv_5fiff_5frel(' out/candidates.tsv |
    { grep -qF 'contains(rel5, at(s3, pos1)) && contains(at(rel5, at(s3, pos1)), at(s4, pos1))' && cat > /dev/null; }
grep -F 'law math_List_vector_getElem_5fhmul(' out/candidates.tsv | { grep -qF '(e6 * at(s7, n8))' && cat > /dev/null; }
grep -F 'law math_List_vector_sum_5fappend_5fnat(' out/candidates.tsv | { grep -qF 'at(sum1, @N(0)) == @N(0)' && cat > /dev/null; }
grep -F 'law math_List_vector_get_5fcast(' out/candidates.tsv |
    { grep -qF '(size(s4) == n2) && (n2 == n3)) && (i6 < n3)' && cat > /dev/null; }
grep -F 'law math_List_vector_getElem_5fappend(' out/candidates.tsv |
    { grep -qF '(size(s5) == n2) && (size(s6) == n3)) && (n4 < (n2 + n3))' && cat > /dev/null; }
grep -F 'law math_List_vector_getElem_5fset(' out/candidates.tsv |
    { grep -qF '(n4 < n2)) && (n7 < n2)' && cat > /dev/null; }
grep -F 'law math_List_vector_getElem_5fextract(' out/candidates.tsv |
    { grep -qF 'at(s4, (n5 + n3))' && cat > /dev/null; }
grep -F 'law math_List_vector_push_5finj_5fright(' out/candidates.tsv |
    { grep -qF '(forall (@N pos1) { ((pos1 < n2)' && cat > /dev/null; }
grep -F 'law math_List_vector_mem_5fofFn(' out/candidates.tsv |
    { grep -qF '((i5 < n2) && (at(s3, i5) == e4))' && cat > /dev/null; }
grep -F 'law math_List_vector_toArray_5fswapIfInBounds(' out/candidates.tsv |
    { grep -qF '((n4 < n2) && (n5 < n2)) ?' && cat > /dev/null; }
grep -F 'law math_List_vector_toList_5finsertIdx_21(' out/candidates.tsv |
    { grep -qF '(n4 <= n2))) proves (((pos1 < (n2 + @N(1)))' && cat > /dev/null; }
grep -F 'law math_List_vector_toList_5feraseIdx_21(' out/candidates.tsv |
    { grep -qF 'at(s3, (pos1 + @N(1)))' && cat > /dev/null; }
grep -F 'law math_List_vector_contains_5ffilterMap(' out/candidates.tsv |
    { grep -qF '(contains(partial7, at(s5, pos1)) && (contains(cmp4, e6)' && cat > /dev/null; }
grep -F 'law math_List_vector_foldl_5ffilterMap(' out/candidates.tsv |
    { grep -qF '(contains(partial5, at(s7, j)) ?' && cat > /dev/null; }
grep -F 'law math_List_vector_mapFinIdx_5fappend(' out/candidates.tsv |
    { grep -qF '((pos1 - n2) + n2)' && cat > /dev/null; }
grep -F 'law math_List_vector_mapIdx_5fmapIdx(' out/candidates.tsv |
    { grep -qF 'at(idx' && cat > /dev/null; }
grep -F 'law math_List_vector_get_5fpush_5fcastSucc(' out/candidates.tsv |
    { grep -qF '(i5 < n2))) proves ((((i5 < n2) ? at(s3, i5) : e4) == at(s3, i5)))' && cat > /dev/null; }
grep -F 'law math_List_vector_get_5ftail(' out/candidates.tsv |
    { grep -qF '((size(s3) == (n2 + @N(1))) && (i4 < n2))' && cat > /dev/null; }
grep -F 'law math_List_vector_swapAt_21_5fmk(' out/candidates.tsv |
    { grep -qF '((n5 < n2) ? at(s3, n5) : e6)' && cat > /dev/null; }
grep -F 'law math_List_vector_toArray_5fswapAt(' out/candidates.tsv |
    { grep -qF '(n4 < n2))) proves' && cat > /dev/null; }
grep -F 'law math_List_vector_leftpad_5fmk(' out/candidates.tsv |
    { grep -qF '(pos1 < ((n3 < n2) ? @N(0) : (n3 - n2)))' && cat > /dev/null; }
grep -F 'law math_List_vector_shrink_2eeq_5f1(' out/candidates.tsv |
    { grep -qF '(pos1 < ((n4 < n2) ? n4 : n2))' && cat > /dev/null; }
grep -F 'law math_List_vector_isPrefixOf_2eeq_5f1(' out/candidates.tsv |
    { grep -qF 'contains(at(cmp4, at(s5, pos1)), at(s6, pos1))' && cat > /dev/null; }
grep -F 'law math_List_vector_decide_5fexists_5fmem(' out/candidates.tsv |
    { grep -qF '((pos2 < n2) && contains(p4, at(s3, pos2)))' && cat > /dev/null; }
grep -F 'law math_List_vector_flatten_2eeq_5f1(' out/candidates.tsv |
    { grep -qF '(pos1 < (n3 * n2)) ==> (at(at(rows4, ((n2 == @N(0)) ? @N(0) : (pos1 / n2)))' && cat > /dev/null; }
grep -F 'law math_List_vector_flatMap_5fmk(' out/candidates.tsv |
    { grep -qF 'contains(blocks5, key5) ==> (size(at(blocks5, key5)) == n3)' && cat > /dev/null; }
grep -F 'law math_List_vector_compareLex_5feq_5fcompareLex_5ftoArray(' out/candidates.tsv |
    { grep -qF '(hit1 <= n2)) && ((hit1 < n2) ==> ((contains(cmpFn3, at(s4, hit1))' && cat > /dev/null; }
grep -F 'law math_List_vector_compare_5feq_5fcompare_5ftoList(' out/candidates.tsv |
    { grep -qF 'at(at(cmpOrd3, left3), right3) : @N(0)) : @N(0)) < @N(3)' && cat > /dev/null; }
grep -F 'law math_List_vector_instReflOrd(' out/candidates.tsv |
    { grep -qF 'at(at(cmpOrd2, self3), self3) : @N(0)) : @N(0)) == @N(0)' && cat > /dev/null; }
awk -F '\t' 'BEGIN {OFS=FS}
    $3=="Vector.compareLex_eq_compareLex_toArray"{if(!sub(/c:Ordering/,"c:Bool",$5))exit 2;print}
    $3=="Vector.compare_eq_compare_toList"{if(!sub(/List.instOrd/,"Array.instOrd",$5))exit 2;print}
    $3=="Vector.instReflOrd"{if(!sub(/Std.ReflOrd/,"Unknown",$5))exit 2;print}
    $3=="Vector.instReflCmpCompareLex"{if(!sub(/Vector.compareLex/,"Vector.lex",$5))exit 2;print}
    $3=="Vector.foldlM_push"{if(!sub(/Monad.toBind/,"Unknown",$5))exit 2;print}
    $3=="Vector.foldrM_push"{if(!sub(/Bind.bind/,"Functor.map",$5))exit 2;print}
    $3=="Vector.foldlM_append"{if(!sub(/LawfulMonad/,"Unknown",$5))exit 2;print}
    $3=="Vector.foldrM_mk"{if(!sub(/Array.size/,"Array.capacity",$5))exit 2;print}
    $3=="Vector.foldlM_pure"{if(!sub(/Applicative.toPure/,"Unknown",$5))exit 2;print}
    $3=="Vector.foldrM_attachWith"{if(!sub(/Subtype.property/,"Subtype.val",$5))exit 2;print}
    $3=="Vector.decide_forall_mem"{if(!sub(/c:DecidablePred/,"c:DecidableEq",$5))exit 2;print}
    $3=="Vector.decide_exists_mem"{if(!sub(/a:1 v:1 v:0$/,"a:1 v:1 v:2",$5))exit 2;print}
    $3=="Vector.isPrefixOf.eq_1"{if(!sub(/Array.isPrefixOf/,"Array.isSuffixOf",$5))exit 2;print}
    $3=="Vector.flatten.eq_1"{if(!sub(/c:Array.map/,"c:Array.filterMap",$5))exit 2;print}
    $3=="Vector.flatMap_toArray"{if(!sub(/a:1 v:1 v:0/,"a:1 v:1 v:1",$5))exit 2;print}
    $3=="Vector.flatten_singleton"{if(!sub(/List.nil/,"List.cons",$5))exit 2;print}
    $3=="Vector.get_reverse"{if(!sub(/Fin.rev/,"Fin.succ",$5))exit 2;print}
    $3=="Vector.get_push_castSucc"{if(!sub(/Fin.castSucc/,"Fin.succ",$5))exit 2;print}
    $3=="Vector.toArray_swapAt"{if(!sub(/_proof_1/,"_proof_2",$5))exit 2;print}
    $3=="Vector.toArray_swapAt!"{if(!sub(/Array.swapAt!/,"Array.swapAt",$5))exit 2;print}
    $3=="Vector.leftpad_mk"{if(!sub(/Array.leftpad/,"Array.rightpad",$5))exit 2;print}
    $3=="Vector.shrink.eq_1"{if(!sub(/instMinNat/,"Nat.instMax",$5))exit 2;print}
    $3=="Vector.toArray_set!"{if(!sub(/c:Nat/,"c:Int",$5))exit 2;print}
    $3=="Vector.mem_append"{print}
    $3=="Vector.mapFinIdx_append"{if(!sub(/_proof_4/,"_proof_2",$5))exit 2;print}
    $3=="Vector.toList_insertIdx!"{if(!sub(/instLENat/,"instLTNat",$5))exit 2;print}
    $3=="Vector.toList_eraseIdx!"{if(!sub(/instLTNat/,"instLENat",$5))exit 2;print}
    $3=="Vector.contains_filterMap"{if(!sub(/Option.any/,"Option.all",$5))exit 2;print}
    $3=="Vector.any_filter"{if(!sub(/Array.size/,"Array.capacity",$5))exit 2;print}
    $3=="Vector.findM?_toList"{if(!sub(/LawfulMonad/,"Unknown",$5))exit 2;print}
    $3=="Vector.findSomeM?_mk"{if(!sub(/c:Option/,"c:Bool",$5))exit 2;print}
    $3=="Vector.findSomeRevM?_mk"{if(!sub(/findSomeRevM/,"findSomeM",$5))exit 2;print}
    $3=="Vector.anyM_pure"{if(!sub(/Monad.toApplicative/,"Unknown",$5))exit 2;print}
    $3=="Vector.allM_eq_not_anyM_not"{if(!sub(/Applicative.toFunctor/,"Unknown",$5))exit 2;print}
    $3=="Vector.any_beq\047"{if(!sub(/PartialEquivBEq/,"ReflBEq",$5))exit 2;print}
    $3=="Vector.beq_toArray"{if(!sub(/Array.instBEq/,"Unknown",$5))exit 2;print}
    $3=="Vector.lex_toList"{if(!sub(/List.lex/,"List.contains",$5))exit 2;print}
    $3=="Vector.finRange_succ"{if(!sub(/Fin.instOfNat/,"Unknown",$5))exit 2;print}
    $3=="Vector.count_attach"{if(!sub(/Subtype.instBEq/,"Unknown",$5))exit 2;print}
    $3=="Vector.idRun_foldrM"{if(!sub(/Id.instMonad/,"Unknown",$5))exit 2;print}
    $3=="Vector.get_find?_mem"{if(!sub(/Option.isSome/,"Option.isNone",$5))exit 2;print}
    $3=="Vector.foldl_eq_foldlM"{if(!sub(/Applicative.toPure/,"Unknown",$5))exit 2;print}
    $3=="Vector.contains_push"{if(!sub(/BEq.beq/,"Unknown.beq",$5))exit 2;print}
    $3=="Vector.count_push"{if(!sub(/c:BEq@/,"c:Unknown@",$5))exit 2;print}
    $3=="Vector.count_flatten"{if(!sub(/instAddNat/,"instMulNat",$5))exit 2;print}
    $3=="Vector.getElem_mul"{if(!sub(/Vector.instMul/,"Vector.instHMul",$5))exit 2;print}
    $3=="Vector.all_eq"{if(!sub(/Nat.decidableBallLT/,"Unknown",$5))exit 2;print}
    $3=="Vector.sum_append_nat"{if(!sub(/instAddNat/,"instMulNat",$5))exit 2;print}
    $3=="Vector.getElem_mapFinIdx"{if(!sub(/instLTNat/,"instLENat",$5))exit 2;print}
    $3=="Vector.getElem_flatten"{if(!sub(/Nat.instDiv/,"Nat.instMod",$5))exit 2;print}
    $3=="Vector.unattach_push"{if(!sub(/Subtype.val/,"Subtype.property",$5))exit 2;print}
    $3=="Vector.find?_push"{if(!sub(/Option.or/,"Option.map",$5))exit 2;print}
    $3=="Vector.lt_trans"{if(!sub(/Vector.instLT/,"Vector.instLE",$5))exit 2;print}
    $3=="Vector.getElem_reverse"{sub("Vector.instGetElemNatLt","Unknown.instGetElemNatLt",$5);print}
    $3=="Vector.getElem_append"{sub("c:Nat","c:Int",$5);print}
    $3=="Vector.getElem_set"{sub("v:2 v:1 v:0","v:1 v:1 v:0",$5);print}
    $3=="Vector.get_cast"{if(!sub("c:Fin ","c:Nat ",$5))exit 2;print}
    $3=="Vector.getElem_extract"{sub("instMinNat","Nat.instMax",$5);print}
    $3=="Vector.getElem_cast"{sub("c:Eq","c:Ne",$5);print}
    $3=="Vector.cast_cast"{$5=$5 " v:0";print}
    $3=="Vector.push_eq_push"{$5=substr($5,1,length($5)-1);print}
    $3=="Vector.count_eq_zero"{$7="-";print}
    $3=="Vector.any_eq_true"{$5="a:999999999 c:Eq";print}
    $3=="Vector.all_congr"{$5="";print}' math-public.ir > mutations
bash "$here/run.sh" mutations negative
[[ $(wc -l < negative/rejected.tsv) == 63 && $(wc -l < negative/origins.tsv) == 1 ]]
grep -Fxq $'List.vector_mem_5fappend\tVector.mem_append' negative/origins.tsv
: > empty
bash "$here/run.sh" empty none
[[ ! -s none/candidates.tsv && ! -s none/rejected.tsv && ! -s none/origins.tsv ]]
cat mutations mutations > duplicate
if bash "$here/run.sh" duplicate bad; then exit 1; fi

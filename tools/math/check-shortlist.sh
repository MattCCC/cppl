#!/usr/bin/env bash
# Only compare actual candidates. An equivalent conclusion under different
# hypotheses must remain eligible for review.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
bash "$here/native.sh" review-tests
input=$(cd "${1:?discovery directory}" && pwd)
work=$(mktemp -d "$input/shortlist-test.XXXXXXXX")
cd "$work"
awk -F '\t' 'BEGIN{OFS=FS}
    $2=="Nat.le_sub_iff_add_le" || $2=="Nat.sub_lt_sub_iff_right" {
        print $2,$3 > "base"; base++
    }
    $2=="MC.leq_subRL" || $2=="MC.ltn_sub2rE" || $2=="MC.leq_psubRL" {
        print > "review"; rows++
    }
    END{if(base!=2 || rows!=3)exit 2}' "$input/candidates"
bash "$here/native.sh" shortlist base review > result 2> counts
printf 'mathcomp\tMC.leq_psubRL\n' | cmp - result
grep -q '"equivalent":2' counts
bash "$here/native.sh" shortlist base review /dev/null --decisions > decisions 2> details
cmp counts details
awk -F '\t' '
    NR==FNR {known[$1]=1;next}
    NF!=4 || seen[$1,$2]++ {exit 2}
    $3=="equivalent" && ($4 in known) {matches++;next}
    $3=="review" && $4=="-" {print $1 "\t" $2;next}
    {exit 2}
    END{if(matches!=2)exit 2}' base decisions | cmp - result
# Two differently named and ordered versions of Euler's four-square
# identity. The interval statement and transitivity have distinct shapes.
awk -F '\t' 'BEGIN{OFS=FS}
    $2=="GenericInt.euler_four_squares" {print $2,$3 > "wide"; base++}
    $2=="GenericInt.sum_four_sq_mul_sum_four_sq" ||
    $2=="IntervalInt.Ioo_subset_Ioo_union_Ioo" || $2=="GenericSet.ge_trans" {
        print > "more"; rows++
    }
    END{if(base!=1 || rows!=3)exit 2}' "$input/candidates"
bash "$here/native.sh" shortlist wide more > result 2> counts
printf 'lean\tGenericSet.ge_trans\nlean\tIntervalInt.Ioo_subset_Ioo_union_Ioo\n' |
    cmp - <(sort result)
grep -q '"equivalent":1' counts
# Order duals under negation and iff share the same review shape.
# A quantified characterization over upper bounds is a distinct statement.
awk -F '\t' 'BEGIN{OFS=FS}
    $2=="Z.eq_iff_le_and_ge" || $2=="Nat.sub_pos_iff_lt" {
        print $2,$3 > "order"; base++
    }
    $2=="GenericInt.eq_iff_le_not_lt" || $2=="GenericNat.tsub_pos_iff_not_le" ||
    $2=="GenericInt.forall_ge_iff_le" { print > "duals"; rows++ }
    END{if(base!=2 || rows!=3)exit 2}' "$input/candidates"
bash "$here/native.sh" shortlist order duals > result 2> counts
printf 'lean\tGenericInt.forall_ge_iff_le\n' | cmp - result
grep -q '"equivalent":2' counts
# Equal membership formulas at Int and Nat compete for a single place.
# A predecessor clamped at zero remains eligible.
awk -F '\t' '
    $2=="IntervalInt.Icc_inter_Icc" {print $2 "\t" $3 > "integer";base++}
    $2=="GenericNat.ext_Set_dIcc_uinter_uIcc" ||
    $2=="GenericNat.ext_Finset_dIoc_upred_uright_ueq_uIoo" {print > "natural";rows++}
    END{if(base!=1 || rows!=2)exit 2}' "$input/candidates"
bash "$here/native.sh" shortlist integer natural > result 2> counts
printf 'lean\tGenericNat.ext_Finset_dIoc_upred_uright_ueq_uIoo\n' | cmp - result
grep -q '"interval-variant":1' counts
# A comparison-only guard drop must not spend the signature budget on
# permutations of parameters absent from the reduced statement.
awk -F '\t' 'BEGIN{OFS=FS}
    $2=="Nat.lt_of_add_one_le"{print $2,$3 > "before"}
    $2=="Option.std_HashSet_2econtains_5fof_5fisEmpty"{print $2,$3 > "after"}
    $2=="List.rocq_std_prefix_eq"{print > "prefix"}
    $2=="Nat.le_succ_l" || $2=="Nat.exists_eq_add_one" ||
    $2=="Finset.eq_empty_of_forall_notMem"{print > "pool"}
' "$input/candidates"
bash "$here/native.sh" shortlist before prefix /dev/null --recover > decision 2> counts
printf 'stdlib\tList.rocq_std_prefix_eq\treview\t-\n' | cmp - decision
# A new equivalence contains a published implication. A second result
# matches the translated view after folding constants. Keep the control.
bash "$here/native.sh" curate before after /dev/null pool > comparison
awk -F '\t' '
    NF!=5 || seen[$1,$2]++ || length($5)!=64 {exit 2}
    $2=="Nat.le_succ_l" && $3=="covered-direction" && $4=="Nat.lt_of_add_one_le"{next}
    $2=="Nat.exists_eq_add_one" && $3=="candidate" && $4=="-"{next}
    $2=="Finset.eq_empty_of_forall_notMem" && $3=="reduced-match" &&
        $4=="Option.std_HashSet_2econtains_5fof_5fisEmpty"{next}
    {exit 2}
    END{if(NR!=3)exit 2}' comparison

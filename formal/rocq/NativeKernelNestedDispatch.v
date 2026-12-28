From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelFloatFactTerms NativeKernelFloatMonotonicity
  NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelFloatBasicRows NativeKernelIntFactTerms NativeKernelRowOrder
  NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeKernelHelperSelection NativeCxxOperandPair
  NativeKernelFloatBindings NativeKernelFloatTermsOrder NativeKernelFloatTestsOrder
  NativeKernelIntegerBindings NativeKernelQuotientOrder NativeKernelPredicateHelpers
  NativeKernelMonotoneHelpers NativeKernelHelperCoverage NativeKernelHelperLinks NativeKernelNestedQuantifiers
  NativeKernelNestedRelations NativeKernelNestedPredicates NativeKernelNestedQuotient
  NativeKernelNestedMono0 NativeKernelNestedMono1 NativeKernelNestedMono2
  NativeKernelConversionOrder NativeKernelIntFacts NativeKernelIntTableOrder NativeKernelNestedTables
  NativeKernelFacts NativeKernelTableDispatch NativeKernelDispatchOrder NativeKernelNestedConversion
  NativeKernelNestedRowsArithmetic NativeKernelNestedRowsPredicates
  NativeKernelNestedRowsRelations NativeKernelNestedRowsMonotonicity NativeKernelNestedRowsComparisons.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Theorem nested_float_rows : forall pick refuse a b k F M n,
  below n M -> gives M a (V_index k) -> gives M b (V_fmt F) -> fits_index k ->
  pure (nested_at pick refuse a b) M n
    (fitting_row (float_row k [TFloat F])) only_allocation.
Proof.
  intros pick refuse a b k F M n B A1 A2 K.
  destruct (Nat.lt_ge_cases k 17); [apply nested_rows_arithmetic; assumption|].
  destruct (Nat.lt_ge_cases k 26); [apply nested_rows_predicates; try assumption; lia|].
  destruct (Nat.lt_ge_cases k 37); [apply nested_rows_relations; try assumption; lia|].
  destruct (Nat.lt_ge_cases k 50); [apply nested_rows_monotonicity; try assumption; lia|].
  apply nested_rows_comparisons; assumption.
Qed.

Ltac call_nested_table :=
  lazymatch goal with
  | |- wp (nested_at _ _ _ _) _ _ _ =>
      eapply wp_pure; [solve [eauto using nested_float_rows with kernel_specs]
                      | result_tac; shape | cbv beta; intros]
  | |- wp (nested_from _ _ _ _ _) _ _ _ =>
      eapply wp_pure; [solve [eauto using nested_conversion with kernel_specs]
                      | result_tac; shape | cbv beta; intros]
  end.

Definition nested_dispatch pick E :=
  grouped_dispatch (table_group pick) E
    (fun rs => match rs with [a; b] => nested_at pick E a b | _ => undefined end)
    (fun rs => match rs with [a; b; c] => nested_from pick E a b c | _ => undefined end).

Ltac enter_nested_dispatch :=
  lazymatch goal with
  | |- pure ?fn ?M ?n ?P ?X =>
    let body := eval lazy beta iota zeta delta [nested_dispatch grouped_dispatch table_group] in fn in
    lazymatch body with context [selected _ _ _] =>
      lazymatch body with context [nested_from _ _ _ _ _] => change (pure body M n P X) end end
  end;
  repeat bind; eapply pure_spanned; [below_tac | eapply shows_extends; [eassumption | extends_tac] | ];
  let M' := fresh "M" in let n' := fresh "n" in let p := fresh "sp" in let t := fresh "st" in
  let bf := fresh "before" in let af := fresh "after" in
  let B := fresh "B" in let L := fresh "L" in let X := fresh "X" in let F := fresh "Fs" in
  intros M' n' p t bf af B L X F.

Theorem nested_dispatch_result : forall pick refuse a b k ts M n,
  below n M -> gives M a (V_index k) -> shows M b (map enc_ty ts) -> fits_index k -> fits_size (List.length ts) ->
  every ty_fits ts ->
  pure (nested_dispatch pick refuse a b) M n (fitting_row (float_row k ts)) only_allocation.
Proof.
  intros pick refuse a b k ts M n B A Sh K S W. numerals.
  destruct ts as [|[w s|i us|U x|F] [|[w' s'|i' us'|U' x'|F'] [|T'' ts]]]; cbn [every] in W;
    repeat match goal with H : _ /\ _ |- _ => destruct H end; widths;
    enter_nested_dispatch; named_consts; unfold pure;
    repeat (repeat (first [call_nested_table | dispatch_step | progress cbn [spent]]); try (split_if; try excluded)).
  all: try solve [unfold fits_size in *; cbn [List.length] in *; lia].
  all: leave; first
    [ split; [reflexivity | assumption]
    | rewrite float_row_not_float by exact Logic.I; split; [reflexivity | exact Logic.I]
    | rewrite float_row_long; split; [reflexivity | exact Logic.I]
    | rewrite float_row_pair by exact Logic.I; split; [reflexivity | exact Logic.I]
    | rewrite float_row_pair_other by (intros ->; contradicted); split; [reflexivity | exact Logic.I]
    | known_row; split; [reflexivity | exact Logic.I]
    | exfalso; destruct F; cbn [fmt_number] in *; lia ].
Qed.

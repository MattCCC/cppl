From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableRank NativeUnrTableValues NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTableDispatch NativeUnrTableSource
  NativeUnrTableBirth NativeUnrTableArguments NativeUnrTablePathStep NativeUnrTableRegistrationHost NativeUnrTableSubtractCalls
  NativeUnrTableSubtractBridge NativeUnrTableSubtractReference NativeUnrTableSubtractDispatch NativeUnrTableClientPath NativeUnrTableRegistrationConstrain.
From CppL Require Import NativeUnrTableSubtractResult NativeUnrTableSubtractText NativeUnrTableRangeSteps NativeUnrTableBuildEmpty.
From CppL Require NativeUnrTablePathRepeat NativeKernelSubtractDiagnostic.
From CppL Require NativeKernelLinearStatic LinearCanonical Semantics NativeKernelLinearWrap NativeKernelLinearState Linear Normalize NativeUnrTablePathGuard NativeKernelLinearTranslation NativeKernelCheckRefinement NativeKernelLinearConstraints NativeUnrTablePathRecurse NativeUnrBufferFuel.
From CppL Require Import NativeUnrTableRegistrationInput.
From CppL Require Import NativeUnrTableScaleMultiply NativeUnrTableScaleProduct NativeUnrTableScaleText NativeUnrTableSubtractRange.
From CppL Require Import NativeUnrTableBuildWrapTools NativeUnrTableSubtractLoop.
From CppL Require Import NativeUnrTableBuildWrapRow.
From CppL Require Import NativeUnrTableBuildWrapProduct.
Import BodySteps NativeUnrRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation charged := NativeUnrTableStack.charged.
Local Abbreviation diagnostic_cost := NativeUnrTablePathRepeat.diagnostic_cost.

Local Abbreviation fuel_place a := (NativeCxxValue.member (at_cell a) F_fuel_).
Local Abbreviation pushed_frame := NativeKernelLinearRanges.scope_object.
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry NativeUnrMarks.given_here.
Local Abbreviation converted x := (NativeCxxInteger.convert (KI 128) x).
Local Abbreviation fits x := (NativeCxxInteger.in_kind (KI 128) x).
Local Abbreviation power w := (2 ^ Z.of_nat w)%Z.

Definition wide_result x y := RVal (VPair (V_wide x) (V_wide y)).
Definition no_hint := CReturn (wide_result 1 0).
Definition row_outcome ctl (l h : Z) :=
  match ctl with
  | CNext => fits_wide l /\ fits_wide h
  | CReturn v => v = wide_result 1 0
  | _ => False
  end.
Local Ltac before_temp :=
  cbn [root at_cell bound_slot]; cbv delta [product_end add_end] beta in *; lia.
Local Ltac pair_below Low :=
  apply NativeCxxLogic.below_cons; [apply NativeCxxLogic.below_cons|];
  first [solve [eapply NativeCxxLogic.below_later; [exact Low|before_temp]]|before_temp].
Local Ltac local_get :=
  unfold bound_slot,wide_pair; cbn beta iota;
  repeat first [exact (NativeCxxLogic.fetch_here _ _ _ [] _)
               |rewrite NativeCxxLogic.fetch_there by before_temp].
Local Ltac local_put :=
  unfold bound_slot,wide_pair; cbn beta iota;
  repeat first [solve [apply NativeCxxLogic.assign_here; reflexivity]
               |apply NativeCxxLogic.assign_there; [before_temp|]].
Local Ltac close_products := expose_source; apply pass_leave; apply pass_leave; apply resting.

Lemma bounds_step : forall E M n a q ty donor p c ret K lo hi w sign x,
  let N := wide_pair n lo hi M in
  NativeCxxLogic.below n M -> S (S n) <= c ->
  fetch N (coefficient_field donor) = Some (V_wide x) ->
  fetch N p = Some (type_value w sign) -> fits_wide x -> Syntax.int_ty_ok w sign = true ->
  exists f l h ctl,
    c <= f /\ row_outcome ctl l h /\
    passage E [] (Running (bounds_body a q ty n donor p c ret) (pair_stack c K)
                   (State (wide_pair c 0 0 N) (S (S c))))
                (Running (ret ctl) K (State (wide_pair n l h M) f)).
Proof.
  intros * Below Later Coeff Read Fit OK.
  assert (Low : NativeCxxLogic.below c N) by (unfold N; pair_below Below).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Coeff Low) as C.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Read Low) as R.
  set (x1 := factor_product false w sign x). set (x2 := factor_product true w sign x).
  set (f1 := product_end (S (S c))). set (f2 := product_end f1).
  set (f3 := add_end f2). set (f4 := add_end f3).
  assert (Read1 : forall z y, fetch (wide_pair c z y N) (coefficient_field donor) = Some (V_wide x))
    by (intros; unfold wide_pair; rewrite !NativeCxxLogic.fetch_there by lia; exact Coeff).
  assert (Read2 : forall x y, fetch (wide_pair c x y N) p = Some (type_value w sign))
    by (intros; unfold wide_pair; rewrite !NativeCxxLogic.fetch_there by lia; exact Read).
  assert (First : forall k,
      passage E [] (Running (wrap_eval (bounds_env a q ty n donor p c) (bound_product false) k)
                     (pair_stack c K) (State (wide_pair c 0 0 N) (S (S c))))
        (Running (k (RVal (VBool (fits x1)))) (pair_stack c K) (State (wide_pair c (converted x1) 0 N) f1))).
  { intros k. eapply (measured_product false _ _ _ _ _ _ _ _ _ _ w sign x); [pair_below Low|local_get|apply Read1|apply Read2|exact Fit|exact OK|local_put]. }
  destruct (fits x1) eqn:F1.
  2: { exists f1,lo,hi,no_hint. split; [unfold f1,product_end; lia|]. split; [reflexivity|].
       eapply (passage_join E [] _ _ [] _ (First _)). close_products. }
  rewrite (NativeCxxInteger.convert_in_kind _ _ F1) in First.
  assert (Second : forall k,
      passage E [] (Running (wrap_eval (bounds_env a q ty n donor p c) (bound_product true) k)
                     (pair_stack c K) (State (wide_pair c x1 0 N) f1))
        (Running (k (RVal (VBool (fits x2)))) (pair_stack c K) (State (wide_pair c x1 (converted x2) N) f2))).
  { intros k. eapply (measured_product true _ _ _ _ _ _ _ _ _ _ w sign x);
      [pair_below Low|local_get|apply Read1|apply Read2|exact Fit|exact OK|local_put]. }
  destruct (fits x2) eqn:F2.
  2: { exists f2,lo,hi,no_hint. split; [before_temp|]. split; [reflexivity|].
       eapply (passage_join E [] _ _ [] _ (First _)).
       eapply (passage_join E [] _ _ [] _ (Second _)). close_products. }
  rewrite (NativeCxxInteger.convert_in_kind _ _ F2) in Second.
  set (L := (lo+x1)%Z). set (H := (hi+x2)%Z).
  assert (LowSum : forall k,
      passage E [] (Running (wrap_eval (bounds_env a q ty n donor p c) (bound_add false) k)
                     (pair_stack c K) (State (wide_pair c x1 x2 N) f2))
        (Running (k (RVal (VBool (fits L)))) (pair_stack c K)
          (State (wide_pair c x1 x2 (wide_pair n (converted L) hi M)) f3))).
  { intros k. unfold N. eapply (measured_add false _ _ _ _ _ _ _ _ _ _ lo x1);
      [pair_below Low|local_get|local_get|apply NativeKernelLinear.wide_in_kind; exact F1|local_put]. }
  destruct (fits L) eqn:FL.
  2: { exists f3,(converted L),hi,no_hint. split; [before_temp|]. split; [reflexivity|].
       eapply (passage_join E [] _ _ [] _ (First _)).
       eapply (passage_join E [] _ _ [] _ (Second _)).
       eapply (passage_join E [] _ _ [] _ (LowSum _)). close_products. }
  rewrite (NativeCxxInteger.convert_in_kind _ _ FL) in LowSum.
  assert (HighSum : forall k,
      passage E [] (Running (wrap_eval (bounds_env a q ty n donor p c) (bound_add true) k)
           (pair_stack c K) (State (wide_pair c x1 x2 (wide_pair n L hi M)) f3))
        (Running (k (RVal (VBool (fits H)))) (pair_stack c K)
          (State (wide_pair c x1 x2 (wide_pair n L (converted H) M)) f4))).
  { assert (LaterLow : NativeCxxLogic.below c (wide_pair n L hi M)) by (pair_below Below).
    intros k. eapply (measured_add true _ _ _ _ _ _ _ _ _ _ hi x2);
      [pair_below LaterLow|local_get|local_get|apply NativeKernelLinear.wide_in_kind; exact F2|local_put]. }
  exists f4,L,(converted H),(if fits H then CNext else no_hint).
  split; [before_temp|]. split.
  - destruct (fits H) eqn:FH; [|reflexivity]. rewrite (NativeCxxInteger.convert_in_kind _ _ FH).
    split; apply NativeKernelLinear.wide_in_kind; assumption.
  - eapply (passage_join E [] _ _ [] _ (First _)).
    eapply (passage_join E [] _ _ [] _ (Second _)).
    eapply (passage_join E [] _ _ [] _ (LowSum _)).
    eapply (passage_join E [] _ _ [] _ (HighSum _)).
    destruct (fits H); close_products.
Qed.

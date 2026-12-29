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
From CppL Require NativeUnrTableIndexGuard NativeKernelTypes NativeKernelLinearStatic LinearCanonical Semantics NativeKernelLinearWrap NativeKernelLinearState Linear Normalize NativeUnrTablePathGuard NativeKernelLinearTranslation NativeKernelCheckRefinement NativeKernelLinearConstraints NativeUnrTablePathRecurse NativeUnrBufferFuel.
From CppL Require Import NativeUnrTableRegistrationInput.
From CppL Require Import NativeUnrTableScaleMultiply NativeUnrTableScaleProduct NativeUnrTableScaleText NativeUnrTableSubtractRange.
From CppL Require Import NativeUnrTableBuildWrapTools NativeUnrTableSubtractLoop.
From CppL Require Import NativeUnrTableBuildWrapRow NativeUnrTableBuildWrapProduct NativeUnrTableBuildWrapSums.
From CppL Require Import NativeUnrTableBuildWrapRange.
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
Local Opaque Z.quot Z.rem Z.div.
Local Abbreviation converted x := (NativeCxxInteger.convert (KI 128) x).
Local Abbreviation fits x := (NativeCxxInteger.in_kind (KI 128) x).
Local Abbreviation power w := (2 ^ Z.of_nat w)%Z.
Local Abbreviation run_entry := NativeUnrRun.kernel_enter.
Local Abbreviation run_open := NativeUnrRun.kernel_open.

Definition numerators_env a q ty n c :=
  ("high_numerator",wide_local (S c))::("low_numerator",wide_local c)::wrap_env a q ty n.
Definition numerator_add (high : bool) := ECall (EFunction 424)
  [EId (if high then "high_numerator" else "low_numerator") [];
   EUn UNeg (ECall (EFunction (if high then 430%positive else 431%positive)) [EId "type" []])].
Definition shift_bound (high : bool) w sign :=
  (- (if high then Semantics.min_int w sign else Semantics.max_int w sign))%Z.

Local Ltac negative_input Run Fit :=
  intros h J; expose_source; eapply (passage_join _ [] _ _ [] _ (Run _ _)); cbn [ends];
  expose_source; unfold NativeCxxInteger.negate;
  change (NativeCxxInteger.promote (KI 128)) with (Some (KI 128)); cbv beta iota;
  rewrite (NativeCxxInteger.represent_in_kind _ _ Fit); expose_source;
  rewrite (NativeCxxInteger.convert_in_kind _ _ Fit); apply resting.

Lemma shifted_add : forall high E M f a q ty n c x w sign N k K,
  let out := bound_slot high c in let y := shift_bound high w sign in
  NativeCxxLogic.below f M -> fetch M out = Some (V_wide x) ->
  fetch M ty = Some (type_value w sign) -> NativeKernelLinear.machine_width w ->
  assign false M out (V_wide (converted (x+y))) = Some N ->
  passage E [] (Running (wrap_eval (numerators_env a q ty n c) (numerator_add high) k) K (State M f))
    (Running (k (RVal (VBool (fits (x+y))))) K (State N (add_end f))).
Proof.
  intros * Below Old Ty Width Put.
  pose proof (NativeKernelLinearWrap.machine_value_bounds w sign Width) as [Lo Hi].
  assert (Range : fits_wide y) by (unfold fits_wide, y, shift_bound; destruct high; lia).
  pose proof (prepared_add E M f (if high then S c else c) x y N k K Below Old Range Put) as Add.
  pose proof (proj2 (NativeKernelLinear.wide_in_kind y) Range) as Fit.
  destruct high; expose_source; eapply two_inputs with (v:=RLoc out) (w:=RVal (V_wide y)).
  - intros h J. apply resting.
  - unfold y,shift_bound in Fit. negative_input (@minimum_passage ClientOnly E (tick (State M f)) ty w sign Ty Width) Fit.
  - exact Add.
  - intros h J. apply resting.
  - unfold y,shift_bound in Fit. negative_input (@maximum_passage ClientOnly E (tick (State M f)) ty w sign Ty Width) Fit.
  - exact Add.
Qed.

Definition after_copy := Eval vm_compute in match wrap_tail with
  | SSeq _ (SSeq _ rest) => rest | _ => SSkip end.
Definition wrap_shifts a q ty n c :=
  run_statement wrap_kind None (numerators_env a q ty n c) after_copy (fun _ => done CNext)
   (fun u => Leave (Leave (wrap_leave u))).
Definition wrap_divisions := Eval vm_compute in match wrap_tail with
  | SSeq _ (SSeq _ (SSeq _ rest)) => rest | _ => SSkip end.
Definition wrap_after_shift a q ty n c ctl :=
  match ctl with
  | CNext => run_statement wrap_kind None (numerators_env a q ty n c) wrap_divisions (fun _ => done CNext)
  | _ => done ctl
  end (fun u => Leave (Leave (wrap_leave u))).

Local Ltac before_temp :=
  cbn [root at_cell bound_slot]; cbv delta [product_end add_end] beta in *; lia.
Local Ltac pair_below Low :=
  apply NativeCxxLogic.below_cons; [apply NativeCxxLogic.below_cons|];
  first [solve [eapply NativeCxxLogic.below_later; [exact Low|before_temp]]|before_temp].
Local Ltac local_get :=
  cbn [born memory next]; unfold bound_slot,wide_pair; cbn beta iota;
  repeat first [exact (NativeCxxLogic.fetch_here _ _ _ [] _)
               |rewrite NativeCxxLogic.fetch_there by before_temp].
Local Ltac local_put :=
  unfold bound_slot,wide_pair; cbn beta iota;
  repeat first [solve [apply NativeCxxLogic.assign_here; reflexivity]
               |apply NativeCxxLogic.assign_there; [before_temp|]].

Local Lemma copy_numerators : forall E M n a q ty lo hi c K,
  let N := wide_pair n lo hi M in
  S (S n) <= c -> fits_wide lo -> fits_wide hi ->
  passage E [] (Running (wrap_next a q ty n CNext) K (State N c))
    (Running (wrap_shifts a q ty n c) (pair_stack c K) (State (wide_pair c lo hi N) (S (S c)))).
Proof.
  intros * Later Lo Hi.
  expose_source. eapply pass_load; [unfold N;local_get|reflexivity|reflexivity|].
  expose_source. rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind _) Lo)).
  apply pass_begin. expose_source. eapply pass_load; [unfold N;local_get|reflexivity|reflexivity|].
  expose_source. rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind _) Hi)).
  apply pass_begin. apply resting.
Qed.

Lemma shift_bounds : forall E M n a q ty w sign lo hi c K,
  let N := wide_pair n lo hi M in
  NativeCxxLogic.below n M -> S (S n) <= c -> fits_wide lo -> fits_wide hi ->
  fetch M ty = Some (type_value w sign) -> NativeKernelLinear.machine_width w ->
  exists f x y ctl, S (S c) <= f /\ row_outcome ctl x y /\
    passage E [] (Running (wrap_next a q ty n CNext) K (State N c))
      (Running (wrap_after_shift a q ty n c ctl) (pair_stack c K) (State (wide_pair c x y N) f)).
Proof.
  intros * Below Later Lo Hi Ty Width.
  assert (Low : NativeCxxLogic.below c N) by (unfold N; pair_below Below).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Ty Below) as Early.
  assert (Read : forall x y, fetch (wide_pair c x y N) ty = Some (type_value w sign))
    by (intros; unfold N,wide_pair; rewrite !NativeCxxLogic.fetch_there by lia; exact Ty).
  pose proof (copy_numerators E M n a q ty lo hi c K Later Lo Hi) as Copy.
  set (f1 := add_end (S (S c))). set (f2 := add_end f1).
  set (L := (lo + shift_bound false w sign)%Z). set (H := (hi + shift_bound true w sign)%Z).
  assert (Start : forall k,
      passage E [] (Running (wrap_eval (numerators_env a q ty n c) (numerator_add false) k)
                     (pair_stack c K) (State (wide_pair c lo hi N) (S (S c))))
        (Running (k (RVal (VBool (fits L)))) (pair_stack c K) (State (wide_pair c (converted L) hi N) f1))).
  { intros k. eapply (shifted_add false _ _ _ _ _ _ _ _ lo w sign);
      [pair_below Low|local_get|apply Read|exact Width|local_put]. }
  destruct (fits L) eqn:F1.
  2: { exists f1,(converted L),hi,no_hint. split; [before_temp|]. split; [reflexivity|].
       eapply (passage_join E [] _ _ [] _ Copy). eapply (passage_join E [] _ _ [] _ (Start _)). expose_source. apply resting. }
  rewrite (NativeCxxInteger.convert_in_kind _ _ F1) in Start.
  assert (Next : forall k,
      passage E [] (Running (wrap_eval (numerators_env a q ty n c) (numerator_add true) k)
                     (pair_stack c K) (State (wide_pair c L hi N) f1))
        (Running (k (RVal (VBool (fits H)))) (pair_stack c K) (State (wide_pair c L (converted H) N) f2))).
  { intros k. eapply (shifted_add true _ _ _ _ _ _ _ _ hi w sign);
      [pair_below Low|local_get|apply Read|exact Width|local_put]. }
  exists f2,L,(converted H),(if fits H then CNext else no_hint).
  split; [before_temp|]. split.
  - destruct (fits H) eqn:FL; [|reflexivity]. rewrite (NativeCxxInteger.convert_in_kind _ _ FL).
    split; apply NativeKernelLinear.wide_in_kind; assumption.
  - eapply (passage_join E [] _ _ [] _ Copy). eapply (passage_join E [] _ _ [] _ (Start _)).
    eapply (passage_join E [] _ _ [] _ (Next _)). destruct (fits H); expose_source; apply resting.
Qed.

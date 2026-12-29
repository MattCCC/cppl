(* The constant contribution follows the terms of this constraint.
   The checked product short-circuits the addition on overflow. *)
From Stdlib Require Import Sorting.Sorted List String Bool ZArith Arith Lia Sorting.Permutation.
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
  NativeUnrTableSubtractBridge NativeUnrTableClientPath NativeUnrTableRegistrationConstrain.
From CppL Require Import NativeUnrTableSubtractReference NativeUnrTableSubtractDispatch NativeUnrTableRangeSteps NativeUnrTableSubtractResult
  NativeUnrTableSubtractLoop NativeUnrTableCoefficients NativeUnrTableScaleMultiply NativeUnrTableScaleProduct NativeUnrTableCombination.
From CppL Require Import NativeKernelCertificate NativeArithmeticCertificate Certificate.
Import BodySteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.

Local Abbreviation kernel_marks := NativeUnrRun.kernel_marks.
Local Abbreviation wide z := (NativeCxxInteger.in_kind (KI 128) z).
Local Abbreviation narrow z := (NativeCxxInteger.convert (KI 128) z).
Local Opaque NativeCxxInteger.convert NativeUnrMarks.table_here NativeUnrMarks.table_entry.

Definition constant_part := Eval vm_compute in
  match kernel_function 317 with
  | Some f => match fn_body f with
    | Some (SBlock (SSeq _ (SSeq _ (SSeq _ (SSeq
        (SFor _ _ _ (SBlock (SSeq _ (SSeq _ (SSeq _ (SSeq _ body)))))) _))))) => body
    | _ => SSkip end
  | _ => SSkip end.

Definition constant_command env :=
  combine_run sum_kind None env constant_part (fun _ => done CNext).
Definition constant_scope pos ix b ty a sum this kind q m :=
  sum_scope (sum_env pos ix (LObj (RInt (KI 128)) (at_cell b)) ty a sum this) (LRef kind q) m.
Definition contribution c x y := wide (x*y)%Z && wide (c+x*y)%Z.
Definition added_constant c x y := if wide (x*y)%Z then narrow (c+x*y)%Z else c.
Definition added_clock n x y :=
  if wide (x*y)%Z then S (S (S (product_clock n))) else product_clock n.

Lemma constant_steps : forall E M n pos ix b ty a sum this kind q m x y c ret K,
  let env := constant_scope pos ix b ty a sum this kind q m in
  let L := update b (Cell 0 (V_wide (added_constant c x y))) M in
  let z := narrow (x*y)%Z in
  NativeCxxLogic.below n M -> lookup b M = Some (Cell 0 (V_wide c)) ->
  fetch M (NativeCxxValue.member q F_constant) = Some (V_wide x) ->
  fetch M m = Some (V_wide y) ->
  NativeKernelObjects.fits_wide x -> NativeKernelObjects.fits_wide y ->
  passage E [] (Running (constant_command env ret) K (State M n))
    (Running (sum_return ret (contribution c x y)) (Automatic n :: K)
      (State (product_memory L n z) (added_clock n x y))).
Proof.
  intros * Low Current Coeff Mul X Y.
  pose proof (NativeCxxLogic.below_later n (S n) M Low (Nat.le_succ_diag_r _)) as Later.
  assert (Left : fetch (product_memory M n 0) (NativeCxxValue.member q F_constant) = Some (V_wide x)).
  { unfold product_memory. rewrite NativeCxxLogic.fetch_there by
      exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Coeff Low)). exact Coeff. }
  assert (Right : fetch (product_memory M n 0) m = Some (V_wide y)).
  { unfold product_memory. rewrite NativeCxxLogic.fetch_there by
      exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Mul Low)). exact Mul. }
  pose proof (@multiply_local ClientOnly E M (S (S n)) n x y
    (NativeCxxLogic.below_later _ _ _ Later (Nat.le_succ_diag_r _)) ltac:(lia) X Y) as Call.
  expose_source. change (NativeCxxInteger.convert (KI 128) 0) with 0%Z. apply pass_begin.
  expose_source. eapply (product_order (NativeCxxValue.member q F_constant) m (at_cell n) x y).
  1-3: intro; reflexivity.
  { exact Left. } { exact Right. } { exact X. } { exact Y. }
  expose_source.
  lazymatch goal with |- passage _ _ (Running (Invoke ?id _ _) _ _) _ => change id with 425%positive end.
  eapply (passage_join _ [] _ _ _ _ (Call _ _)).
  cbn [ends]. unfold L,added_constant,added_clock,contribution.
  destruct (wide (x*y)%Z) eqn:Product.
  2: { rewrite (NativeUnrTableSites.update_same _ _ _ Current). expose_source. apply resting. }
  pose proof (Low _ _ Current) as Earlier.
  assert (Zeq : z = (x*y)%Z) by exact (NativeCxxInteger.convert_in_kind _ _ Product).
  assert (Bound : NativeCxxLogic.below (product_clock n) (product_memory M n z)).
  { apply NativeCxxLogic.below_cons; [eapply NativeCxxLogic.below_later; [exact Low|]|];
      unfold product_clock; lia. }
  assert (Dest : fetch (product_memory M n z) (at_cell b) = Some (V_wide c)).
  { unfold product_memory. rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell]; lia).
    exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Current). }
  assert (Put : assign false (product_memory M n z) (at_cell b) (V_wide (narrow (c+x*y)%Z)) =
    Some (product_memory (update b (Cell 0 (V_wide (narrow (c+x*y)%Z))) M) n z)).
  { apply NativeCxxLogic.assign_there; [cbn [root at_cell]; lia|].
    unfold assign. cbn [at_cell root]. now rewrite Current. }
  assert (Read : fetch (product_memory M n z) (at_cell n) = Some (V_wide (x*y))).
  { rewrite <- Zeq. apply NativeCxxLogic.fetch_here. }
  pose proof (proj1 (NativeKernelLinear.wide_in_kind _) Product) as Fit.
  pose proof (arithmetic_reference false E _ _ (at_cell b) (V_wide c) c (RVal (V_wide (x*y))) (x*y) _
    (NativeCxxLogic.below_later _ _ _ Bound (Nat.le_succ_diag_r _)) Dest eq_refl Dest eq_refl Fit Put) as Add.
  expose_source. apply pass_order. intro argument. cbv beta. binary_arguments.
  expose_source. eapply pass_load; [exact Read|reflexivity|reflexivity|].
  expose_source. rewrite (NativeCxxInteger.convert_in_kind _ _ Product) at 1.
  lazymatch goal with |- passage _ _ (Running (Invoke ?id _ _) _ _) _ => change id with 424%positive end.
  eapply (passage_join _ [] _ _ _ _ (Add _ _)).
  cbn [ends arithmetic]. destruct (wide (c+x*y)%Z); expose_source; apply resting.
Qed.

Theorem checked_constant : forall E M n pos ix b ty a sum this kind q m x y c ret K,
  let env := constant_scope pos ix b ty a sum this kind q m in
  let value := added_constant c x y in
  let L := update b (Cell 0 (V_wide value)) M in
  NativeCxxLogic.below n M -> lookup b M = Some (Cell 0 (V_wide c)) ->
  fetch M (NativeCxxValue.member q F_constant) = Some (V_wide x) ->
  fetch M m = Some (V_wide y) ->
  NativeKernelObjects.fits_wide x -> NativeKernelObjects.fits_wide y ->
  exists reqs f r,
    passage E reqs (Running (constant_command env ret) K (State M n)) (step_finish ret K (State L f) r) /\
    NativeUnrTableStack.charged E r reqs /\
    match r with
    | Normal CNext => checked_madd c x y = Some value /\ NativeKernelObjects.fits_wide value
    | Normal ctl => ctl = sum_report
    | Thrown _ => True
    end.
Proof.
  intros * Low Current Coeff Mul X Y.
  pose proof (constant_steps E M n pos ix b ty a sum this kind q m x y c ret K
    Low Current Coeff Mul X Y) as Steps.
  set (d := added_clock n x y). set (ok := contribution c x y).
  pose proof (retire_scaled E ret K L n (narrow (x*y)%Z) d (Normal ok)) as Last.
  set (result := computation_end E d (Normal ok)).
  exists (end_reqs d (Normal ok)),(end_clock d (Normal ok)),result.
  split.
  { eapply (passage_join _ [] _ _ _ _ Steps).
    change (passage E (end_reqs d (Normal ok))
      (Running (sum_return ret ok) (Automatic n :: K) (State (product_memory L n (narrow (x*y)%Z)) d))
      (ends (sum_resumed ret result) K (State L (end_clock d (Normal ok))) (sum_reply result))) in Last.
    destruct result; exact Last. }
  unfold result. destruct ok eqn:Decision.
  - split; [intros ? Eq; discriminate|].
    unfold contribution in Decision. apply Bool.andb_true_iff in Decision as [P A].
    unfold value,added_constant. rewrite P,(NativeCxxInteger.convert_in_kind _ _ A).
    exact (conj (checked_madd_kinds c x y P A) (proj1 (NativeKernelLinear.wide_in_kind _) A)).
  - cbn [computation_end end_reqs]. destruct (serve E d 0 report_need) as [err|] eqn:Serve.
    + split; [|exact I]. intros e Eq _. injection Eq as <-.
      exists d,0,report_need. split; [left; reflexivity|exact Serve].
    + split; [intros ? Eq; discriminate|reflexivity].
Qed.

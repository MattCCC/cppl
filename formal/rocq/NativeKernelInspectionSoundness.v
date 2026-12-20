From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations
  NativeCxxArgumentOrder NativeCxxOperandSelection.
From CppL Require Import NativeKernelOperandChoice.
From CppL Require Import NativeKernelAdaptiveOrder.
From CppL Require Import NativeKernelScriptedOrder.
From CppL Require Import NativeKernelOrderBallots.
From CppL Require Import NativeKernelOrderCompiler.
From CppL Require Import NativeKernelOrderUniform NativeKernelOrderStability.
From CppL Require Import NativeKernelOrderTrace.
From CppL Require Import NativeKernelTraceReplay.
From CppL Require Import NativeKernelOrderDepthTest.
From CppL Require Import NativeKernelOrderProfiles NativeKernelScheduleTransport NativeKernelExactSlots NativeKernelTrialTransport NativeKernelOrderPartition NativeKernelOrderPrefix NativeKernelOrderResults NativeKernelOrderExecution NativeKernelOrderProbe NativeKernelProbeDepth.
From CppL Require Import NativeKernelOrderSlots.
From CppL Require Import NativeKernelOrderCoupling.
From CppL Require Import NativeKernelSlotProfiles.
From CppL Require Import NativeKernelOrderInspection NativeKernelAdaptiveLogic.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Section Soundness.
Variable accept : state -> rv -> bool.
Variable allow : state -> exception_kind -> bool.
Variable us : list operand.
Variable k : list rv -> exec rv.
Variable s : state.

Definition safe_at_all_depths :=
  forall pick d o, adaptive_order rv pick us k d s = Some o -> permitted_answer accept allow o.

Theorem examined_ready : forall d, examine accept allow us k s d = None -> all_at rv us k s d.
Proof.
  intros * Pass pick. pose proof (proj1 (examine_iff _ _ _ _ _ _) Pass) as All.
  destruct (proj1 (inspection_pass _ _ _) (All pick)) as (o & Step & _).
  now exists o.
Qed.

Theorem examined_point : forall d, examine accept allow us k s d = None ->
  forall pick o, adaptive_order rv pick us k d s = Some o -> permitted_answer accept allow o.
Proof.
  intros * Pass pick o Done.
  pose proof (proj1 (examine_iff _ _ _ _ _ _) Pass pick) as Yes. rewrite Done in Yes.
  destruct (proj1 (inspection_pass _ _ _) Yes) as (a & Eq & Post).
  injection Eq as ->. assumption.
Qed.

Theorem safe_examine : safe_at_all_depths ->
  forall d, all_at rv us k s d -> examine accept allow us k s d = None.
Proof.
  intros Safe d Ready. apply examine_iff. intros pick.
  destruct (Ready pick) as [o Hit]. apply inspection_pass. exists o.
  split;[assumption|exact (Safe _ _ _ Hit)].
Qed.

Theorem inspected_slots : forall vs h, same_slots us vs ->
  (forall args, interchangeable (k args) (h args)) ->
  forall d plans, first_issue accept allow us k s d plans = first_issue accept allow vs h s d plans.
Proof.
  intros * Both K d plans. induction plans as [|p ps IH];[reflexivity|].
  cbn [first_issue]. unfold audit_plan.
  rewrite (compiled_slots rv p _ _ Both k h K d s),IH. reflexivity.
Qed.

Theorem examine_transport : forall vs h, same_slots us vs ->
  (forall args, interchangeable (k args) (h args)) ->
  forall d, examine accept allow us k s d = examine accept allow vs h s d.
Proof.
  intros * Both K d. unfold examine. rewrite (slots_length _ _ Both).
  exact (inspected_slots _ _ Both K d _).
Qed.

Hypothesis Stable : forall pick, persistent (adaptive_order rv pick us k).

Theorem examined_safe : forall d, examine accept allow us k s d = None -> safe_at_all_depths.
Proof.
  intros * Pass pick j a Done.
  destruct (examined_ready _ Pass pick) as [o Step].
  pose proof (persistent_unique _ _ (Stable pick) _ _ _ _ _ Done Step) as ->.
  exact (examined_point _ Pass pick o Step).
Qed.

Theorem examination_criterion : forall d, examine accept allow us k s d = None <->
  all_at rv us k s d /\ safe_at_all_depths.
Proof.
  intro d. split.
  - intros Pass. exact (conj (examined_ready _ Pass) (examined_safe _ Pass)).
  - intros [Ready Safe]. now apply safe_examine.
Qed.

Theorem examination_post : forall d, examine accept allow us k s d = None <->
  adaptive_finish d us k (fun t r => accept t r = true) (fun t e => allow t e = true) s.
Proof.
  intros d. split.
  - intros Pass pick. destruct (examined_ready _ Pass pick) as [o Done].
    exists o. split;[exact (examined_point _ Pass pick _ Done)|].
    exact (Stable pick d s o Done).
  - intros All. apply examine_iff. intros pick.
    destruct (All pick) as (o & Post & Done).
    apply inspection_pass. exists o. split;[apply Done;lia|exact Post].
Qed.

Theorem examined_larger : forall d j, examine accept allow us k s d = None -> d <= j ->
  examine accept allow us k s j = None.
Proof.
  intros * Pass Le. apply (safe_examine (examined_safe _ Pass)).
  exact (ready_above _ _ _ _ Stable _ _ (examined_ready _ Pass) Le).
Qed.

Theorem examined_optimal : forall limit, examine accept allow us k s limit = None ->
  forall d, examine accept allow us k s d = None <-> scan_depth rv us k s limit <= d.
Proof.
  intros * Pass d. rewrite examination_criterion.
  rewrite (scan_optimal _ _ _ _ Stable limit (examined_ready limit Pass) d).
  pose proof (examined_safe _ Pass). tauto.
Qed.

Theorem examined_excludes_invalid : forall d, examine accept allow us k s d = None ->
  forall pick j, adaptive_order rv pick us k j s <> Some Undefined /\
    adaptive_order rv pick us k j s <> Some Terminated.
Proof.
  intros * Pass pick j. split;intros Bad;exact (examined_safe d Pass pick j _ Bad).
Qed.

Theorem failure_permanent : forall d p reason,
  examine accept allow us k s d = Some (p,reason) -> reason <> NeedDepth ->
  forall j, examine accept allow us k s j <> None.
Proof.
  intros * Issue Real j Pass.
  destruct (examine_issue _ _ _ _ _ _ _ _ Issue) as [_ [Fail Bad]].
  apply Bad. rewrite <- Fail. apply inspection_pass.
  destruct (adaptive_order rv (scripted p) us k d s) as [o|] eqn:Step.
  - exists o. split;[reflexivity|exact (examined_safe j Pass _ _ _ Step)].
  - contradiction (Real (eq_sym Fail)).
Qed.
End Soundness.

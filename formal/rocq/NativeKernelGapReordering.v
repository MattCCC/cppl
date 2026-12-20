From Stdlib Require Import List Bool Arith Lia Permutation ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxRepresentation NativeCxxLogic NativeCxxFrames NativeKernelObjects NativeKernelEncoding
  NativeKernelRepresentation KernelEntry NativeObligations NativeKernelSoundness NativeKernelOwnerStorage
  NativeKernelCallerLifetime NativeKernelCallerHistory NativeKernelArgumentOwners
  NativeKernelMemoryImage NativeKernelImageStorage.
From CppL Require Import NativeCxxOperands NativeKernelObservedInputs.
From CppL Require Import NativeKernelOwnerCuts.
From CppL Require Import NativeKernelOwnerCandidates.
From CppL Require Import NativeKernelOwnerAmbiguity.
From CppL Require Import NativeKernelPublicLocations NativeKernelBorrowFrame.
From CppL Require Import NativeKernelCallerInstruction NativeKernelCallerReplay NativeKernelCallerStackEffect NativeKernelCallerGenerations.
From CppL Require Import NativeKernelCallerExpiry NativeKernelBorrowWindow NativeKernelSlotReplacement NativeKernelSelectorReplacement.
From CppL Require Import NativeKernelPathReplacement NativeKernelPathOrder NativeKernelProjectionApart NativeKernelAssignProjection.
From CppL Require Import NativeKernelSlotFrame.
From CppL Require Import NativeKernelStableInputs.
From CppL Require Import NativeKernelProjectionExchange NativeKernelSelectorExchange NativeKernelWritableProjection NativeKernelPathExchange.
From CppL Require Import NativeKernelCallerExchange NativeKernelCallerPermutation NativeKernelCallerSwaps NativeKernelSwapCoverage.
From CppL Require Import NativeKernelEditSelection NativeKernelEditFront NativeKernelEditPlan NativeKernelEditPlanCoverage.
From CppL Require Import NativeKernelResidualSwap.
From CppL Require Import NativeKernelEditMinimum NativeKernelEditStability.
From CppL Require Import NativeKernelStackOwners NativeKernelSubtractionInputs NativeKernelBoundaryKeys NativeKernelRootRewrite.
From CppL Require Import NativeKernelLinkedCells NativeKernelFreshExtension NativeKernelCellRestore NativeKernelHistoryBoundary.
From CppL Require Import NativeKernelHistoryInitial NativeKernelStoreBoundary NativeKernelCellDistance NativeKernelRetireDistance.
From CppL Require Import NativeKernelHistoryCost NativeKernelHistoryLower NativeKernelHistoryMinimum NativeKernelHistoryDuration.
From CppL Require Import NativeKernelHistoryLengths NativeKernelCallerSpans NativeKernelSpanTimetable.
From CppL Require Import NativeKernelGapSchedules.
Import ListNotations.
Local Open Scope nat_scope.


Theorem reordered_spans : forall plans gaps output,
  schedule_gaps plans gaps = Some output ->
  forall ps, spans_realized ps gaps <-> spans_realized ps output.
Proof.
  unfold schedule_gaps,spans_realized. induction plans as [|p qs IH]; intros [|ops rest] output Hit ps;
    try discriminate.
  - now injection Hit as <-.
  - apply arrange_cons in Hit as (result & tail & -> & One & More).
    destruct ps as [|[s t] ps];[split;intro H;inversion H|].
    assert (Same : span_run (s,t) ops <-> span_run (s,t) result).
    { unfold span_run. cbn [fst snd]. rewrite <- !check_history_exact,(plan_history _ _ _ One). tauto. }
    specialize (IH _ _ More ps). split;intro All;inversion All;subst;constructor;tauto.
Qed.

Theorem exchange_preserves_spans : forall scripts gaps output,
  exchange_gaps scripts gaps = Some output ->
  forall ps, spans_realized ps gaps <-> spans_realized ps output.
Proof.
  intros * Run. destruct (proj2 (gap_order_coverage _ _) (ex_intro _ scripts Run)) as [plans Good].
  exact (reordered_spans _ _ _ Good).
Qed.

Theorem reorder_lengths : forall plans gaps output,
  schedule_gaps plans gaps = Some output ->
  map (@length _) gaps = map (@length _) output /\
  map (@length _) plans = map (@length _) gaps.
Proof.
  unfold schedule_gaps. induction plans as [|p qs IH];intros [|ops rest] output Hit;try discriminate.
  - injection Hit as <-. now split.
  - apply arrange_cons in Hit as (result & tail & -> & One & More).
    destruct (IH _ _ More) as [Size Steps].
    pose proof (Permutation_length (plan_permutation _ _ _ One)) as Len.
    pose proof (proj1 (plan_well_formed _ _ _ One)) as Count.
    cbn [map]. now rewrite Count,Steps,Len,Size.
Qed.

Theorem reorder_total : forall plans gaps output, schedule_gaps plans gaps = Some output ->
  gap_size gaps = gap_size output.
Proof. intros * Hit. unfold gap_size. now rewrite (proj1 (reorder_lengths _ _ _ Hit)). Qed.

Definition exchange_size (scripts : list gap_script) := list_sum (map (@length _) scripts).
Definition exchange_cost plans := exchange_size (map compile_edits plans).

Theorem exchange_minimum : forall plans gaps output, schedule_gaps plans gaps = Some output ->
  forall scripts, exchange_gaps scripts gaps = Some output ->
    exchange_cost plans <= exchange_size scripts.
Proof.
  unfold schedule_gaps,exchange_gaps. induction plans as [|p qs IH];
    intros [|ops rest] output Hit [|q more] Run;try discriminate;[reflexivity|].
  apply arrange_cons in Hit as (result & tail & -> & One & More).
  apply arrange_cons in Run as (second & later & Eq & Two & Last).
  injection Eq as <- <-.
  change (length (compile_edits p) + exchange_cost qs <= length q + exchange_size more).
  apply Nat.add_le_mono.
  - exact (proj2 (edit_plan_minimum _ _ _ One) _ Two).
  - exact (IH _ _ More _ Last).
Qed.

Theorem exchange_budget : forall plans gaps output, schedule_gaps plans gaps = Some output ->
  forall k, (exists scripts, exchange_gaps scripts gaps = Some output /\ exchange_size scripts <= k)
    <-> exchange_cost plans <= k.
Proof.
  intros * Hit k. split.
  - intros [scripts [Run Le]]. exact (Nat.le_trans _ _ _ (exchange_minimum _ _ _ Hit _ Run) Le).
  - intro Le. exists (map compile_edits plans). exact (conj (gap_order_compile _ _ _ Hit) Le).
Qed.

Theorem exchange_zero : forall plans gaps output, schedule_gaps plans gaps = Some output ->
  (exchange_cost plans = 0 <-> gaps = output).
Proof.
  unfold schedule_gaps. induction plans as [|p qs IH];intros [|ops rest] output Hit;try discriminate.
  - injection Hit as <-. now split.
  - apply arrange_cons in Hit as (result & tail & -> & One & More).
    change (length (compile_edits p) + exchange_cost qs = 0 <-> ops::rest = result::tail).
    assert (Zero : forall a b : nat, a+b = 0 <-> a = 0 /\ b = 0) by (intros;lia).
    rewrite Zero,(zero_edit_distance _ _ _ One),(IH _ _ More). split.
    + now intros [-> ->].
    + injection 1. auto.
Qed.

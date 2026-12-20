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
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Fixpoint touched (steps : list nat) (us : list operand) : list operand :=
  match steps,us with
  | i::ps,head::tail =>
    let '(ls,u,rs) := take_operand i head tail in u::touched ps (ls ++ rs)
  | _,_ => []
  end.

Fixpoint pending (steps : list nat) (us : list operand) : list operand :=
  match steps,us with
  | i::ps,head::tail =>
    let '(ls,_,rs) := take_operand i head tail in pending ps (ls ++ rs)
  | _,_ => us
  end.

Lemma plan_partition : forall steps us, read_plan steps us = touched steps us ++ pending steps us.
Proof.
  induction steps as [|i ps IH];intros [|head tail];try reflexivity.
  cbn [read_plan touched pending]. destruct (take_operand i head tail) as [[ls u] rs].
  now rewrite IH.
Qed.

Theorem argument_partition : forall steps us,
  Permutation (touched steps us ++ pending steps us) us.
Proof. intros. rewrite <- plan_partition. apply plan_permutation. Qed.

Theorem touched_count : forall steps us, length (touched steps us) =
  Nat.min (length steps) (length us).
Proof.
  induction steps as [|i ps IH];intros [|head tail];try reflexivity.
  cbn [touched]. destruct (take_operand i head tail) as [[ls u] rs] eqn:Pick.
  cbn [length]. now rewrite IH,(take_operand_length _ _ _ _ _ _ Pick).
Qed.

Theorem pending_count : forall steps us,
  length (pending steps us) = length us - length steps.
Proof.
  intros. pose proof (Permutation_length (argument_partition steps us)) as Size.
  rewrite length_app,touched_count in Size. lia.
Qed.

Lemma touched_app : forall first rest us, touched (first ++ rest) us =
  touched first us ++ touched rest (pending first us).
Proof.
  induction first as [|i ps IH];intros rest [|head tail];try reflexivity;
    try solve [destruct rest;reflexivity].
  cbn [app touched pending]. destruct (take_operand i head tail) as [[ls u] rs].
  cbn [app]. now rewrite IH.
Qed.

Lemma pending_app : forall first rest us,
  pending (first ++ rest) us = pending rest (pending first us).
Proof.
  induction first as [|i ps IH];intros rest [|head tail];try reflexivity;
    try solve [destruct rest;reflexivity].
  cbn [app pending]. destruct (take_operand i head tail) as [[ls u] rs]. apply IH.
Qed.

Theorem read_extension : forall steps rest us,
  read_plan (steps ++ rest) us = touched steps us ++ read_plan rest (pending steps us).
Proof.
  intros. rewrite !plan_partition,touched_app,pending_app,app_assoc. reflexivity.
Qed.

Theorem complete_partition : forall plan us,
  valid_positions (length us) plan ->
  pending plan us = [] /\ touched plan us = read_plan plan us.
Proof.
  intros * [Size Limit].
  assert (Empty : pending plan us = []) by (apply length_zero_iff_nil;rewrite pending_count;lia).
  split;[assumption|]. now rewrite plan_partition,Empty,app_nil_r.
Qed.

Theorem touched_grow : forall pick us d j s, steady_arguments us -> d <= j ->
  exists extra, touched (itinerary pick us j s) us = touched (itinerary pick us d s) us ++ extra /\
    Permutation (extra ++ pending (itinerary pick us j s) us) (pending (itinerary pick us d s) us).
Proof.
  intros * Good Le. unfold itinerary.
  destruct (attempts_grow pick (length us) [] us d j s Good Le) as [ps Same].
  rewrite Same,touched_app,pending_app. eexists. split;[reflexivity|apply argument_partition].
Qed.

Theorem touched_exact : forall pick us d s,
  length (touched (itinerary pick us d s) us) = length (itinerary pick us d s).
Proof.
  intros. rewrite touched_count. apply Nat.min_l. apply attempts_budget.
Qed.

Theorem pending_exact : forall pick us d s,
  pending (itinerary pick us d s) us = [] <-> length (itinerary pick us d s) = length us.
Proof.
  intros. rewrite <- length_zero_iff_nil,pending_count.
  pose proof (attempts_budget pick (length us) [] us d s). unfold itinerary. lia.
Qed.

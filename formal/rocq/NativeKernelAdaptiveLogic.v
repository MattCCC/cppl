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
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition adaptive_finish {A} n us (k : list rv -> exec A) Q E s :=
  forall pick, finished_by n (adaptive_order A pick us k) Q E s.

Theorem common_adaptive : forall A n us (k : list rv -> exec A) Q E s,
  steady_arguments us ->
  common_finish n us k Q E s -> adaptive_finish n us k Q E s.
Proof.
  intros * Steady All pick.
  destruct (adaptive_finish_point _ _ _ _ _ _ _ All pick n (le_n _)) as (o & Done & _).
  destruct (adaptive_agrees _ _ _ _ _ _ _ Steady Done) as (order & run & Arr & Same).
  eapply finished_same;[exact (All _ _ Arr)|].
  intros j High. symmetry. now apply Same.
Qed.

Theorem adaptive_common : forall A n us (k : list rv -> exec A) Q E s,
  adaptive_finish n us k Q E s -> common_finish n us k Q E s.
Proof.
  intros * All order run Arr.
  destruct (scripted_order _ _ _ _ Arr) as (plan & _ & Same).
  eapply finished_same;[exact (All (scripted plan))|]. intros. apply Same.
Qed.

Theorem adaptive_wp : forall A us (k : list rv -> exec A) Q E s,
  steady_arguments us -> all_orders us k Q E s ->
  forall pick, wp (adaptive_order A pick us k) Q E s.
Proof.
  intros * Steady All pick. apply orders_common_finish in All as [n All].
  apply finished_wp. exists n. exact (common_adaptive _ _ _ _ _ _ _ Steady All pick).
Qed.

Theorem scripts_suffice : forall A us (k : list rv -> exec A) Q E s,
  (forall plan, valid_positions (length us) plan ->
    wp (adaptive_order A (scripted plan) us k) Q E s) ->
  all_orders us k Q E s.
Proof.
  intros * All order Perm. split;[now apply every_order|].
  intros run Arr. destruct (scripted_order _ _ _ _ Arr) as (plan & Good & Same).
  specialize (All plan Good). apply finished_wp in All as [n Done].
  apply finished_wp. exists n. eapply finished_same;[exact Done|]. intros. apply Same.
Qed.

Theorem adaptive_equivalent : forall A us (k : list rv -> exec A) Q E s,
  steady_arguments us ->
  (all_orders us k Q E s <-> forall pick, wp (adaptive_order A pick us k) Q E s).
Proof.
  intros * Steady. split;[now apply adaptive_wp|].
  intros All. apply scripts_suffice. intros plan _. apply All.
Qed.

Definition adaptive_exit {A} pick us (k : list rv -> exec A) s o :=
  ends (adaptive_order A pick us k) s o.

Theorem adaptive_exit_iff : forall A us (k : list rv -> exec A) s o, steady_arguments us ->
  ((exists pick, adaptive_exit pick us k s o) <->
   exists order run, arranged A us order run /\ ends (run k) s o).
Proof.
  intros * Steady. split.
  - intros (pick & d & Done).
    destruct (adaptive_agrees _ _ _ _ _ _ _ Steady (Done d (le_n _)))
      as (order & run & Arr & Same).
    exists order,run. split;[assumption|]. exists d. intros j High.
    rewrite <- (Same j High). now apply Done.
  - intros (order & run & Arr & d & Done).
    destruct (scripted_order _ _ _ _ Arr) as (plan & _ & Same).
    exists (scripted plan),d. intros j High. now rewrite Same,Done.
Qed.

Theorem adaptive_finite_iff : forall A us (k : list rv -> exec A) s d answer,
  ((exists pick, adaptive_order A pick us k d s = answer) <->
   exists order run, arranged A us order run /\ run k d s = answer).
Proof.
  intros. split.
  - intros [pick <-]. destruct (adaptive_arranged A pick us d s) as (order & run & Arr & _ & Eq).
    exists order,run. split;[assumption|symmetry;apply Eq].
  - intros (order & run & Arr & <-).
    destruct (scripted_order _ _ _ _ Arr) as (plan & _ & Same). exists (scripted plan). apply Same.
Qed.

Theorem adaptive_arguments : forall A (platform : platform) us (k : list rv -> exec A) M n X Ps Q E,
  contracts M n X us Ps -> all_spent us = [] -> steady_arguments us ->
  (forall j rs, n <= j -> results Ps rs -> wp (k rs) Q E (State M j)) ->
  (forall j e, n <= j -> X e -> E (State M j) e) ->
  wp (operands platform false us k) Q E (State M n) /\
  exists depth, adaptive_finish depth us k Q E (State M n).
Proof.
  intros * Good Silent Steady Body Error.
  destruct (argument_orders A platform us k M n X Ps Q E
    Good Silent Body Error) as [Source All]. split;[exact Source|].
  apply orders_common_finish in All as [d All]. exists d. now apply common_adaptive.
Qed.

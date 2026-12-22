From Stdlib Require Import String List Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations
  NativeCxxDepth NativeCxxProgramDepth NativeCxxOperandSelection NativeCxxSyntax NativeCxxParser
  NativeCxxSemantics NativeCxxEquations NativeKernelProgram NativeKernelDepth
  NativeKernelEntryOrder NativeKernelCallSites NativeKernelVariableOrder NativeKernelFloatFactoryResults.
From CppL Require Import NativeKernelDirectDepths NativeKernelDirectReplay NativeKernelMotivePrediction.
From CppL Require Import NativeKernelOperandChoice.
From CppL Require Import NativeKernelAdaptiveOrder.
From CppL Require Import NativeKernelScriptedOrder.
From CppL Require Import NativeKernelOrderBallots.
From CppL Require Import NativeKernelOrderCompiler.
From CppL Require Import NativeKernelOrderUniform NativeKernelOrderStability.
From CppL Require Import NativeCxxArgumentOrder NativeKernelFiniteReplay NativeKernelAdaptiveLogic.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Lemma valid_persistent : forall E m, depths_valid E m -> persistent m.
Proof.
  intros * Step d s o Done j High. specialize (Step d j High s). rewrite Done in Step.
  destruct o;[exact Step|exact (proj1 Step)|exact Step|exact Step].
Qed.

Definition valid_arguments E := Forall (fun u => depths_valid E (act u)).

Lemma valid_steady : forall E us, valid_arguments E us -> steady_arguments us.
Proof.
  intros * All. induction All;constructor;[now apply (valid_persistent E)|assumption].
Qed.

Theorem adaptive_valid : forall E pick us k, valid_arguments E us ->
  (forall rs, depths_valid E (k rs)) -> depths_valid E (adaptive_order rv pick us k).
Proof.
  intros * Good Body d j High s.
  destruct (adaptive_order rv pick us k d s) as [o|] eqn:Step;[|exact I].
  destruct (adaptive_agrees _ _ _ _ _ _ _ (valid_steady E us Good) Step)
    as (order & run & Arr & Same).
  pose proof (arranged_valid E _ _ _ Arr Good k Body d j High s) as Larger.
  rewrite <- (Same d (le_n _) k),Step in Larger. rewrite <- (Same j High k) in Larger.
  exact Larger.
Qed.

(* The operands in the order pick chooses while they are evaluated, from the
   state the machine begins the group in, and then the body. *)
Definition policy_call pick us (k : list rv -> exec rv) : exec rv :=
  NativeCxxOrderBridge.begun_run us (adaptive_order rv pick us) k.

Definition adaptive_call E f env i es pick :=
  policy_call pick (entry_roles E (kernel E) f env es) (kernel E i).

Theorem roles_steady : forall E f env es,
  valid_environment E env -> forallb clean_expr es = true ->
  steady_arguments (entry_roles E (kernel E) f env es).
Proof.
  intros * Good Clean.
  exact (valid_steady E _ (arguments_valid E (scope_of f) env es Good Clean)).
Qed.

Theorem adaptive_call_valid : forall E f env i es pick,
  valid_environment E env -> forallb clean_expr es = true ->
  depths_valid E (adaptive_call E f env i es pick).
Proof.
  intros * Good Clean. unfold adaptive_call,policy_call. apply begun_valid.
  exact (adaptive_valid E pick _ (kernel E i)
    (arguments_valid E (scope_of f) env es Good Clean) (kernel_valid E i)).
Qed.

Theorem call_stable_plan : forall E f env i es pick,
  valid_environment E env -> forallb clean_expr es = true ->
  forall s d o, adaptive_call E f env i es pick d s = Some o ->
  exists plan, valid_positions (length (entry_roles E (kernel E) f env es)) plan /\
    forall j, d <= j -> adaptive_call E f env i es pick j s =
      adaptive_call E f env i es (scripted plan) j s.
Proof.
  intros * Good Clean s d o Done.
  unfold adaptive_call,policy_call,NativeCxxOrderBridge.begun_run in *.
  destruct (adaptive_stable_plan _ _ _ _ _ _ _ (roles_steady E f env es Good Clean) Done)
    as (plan & Member & Same).
  exists plan. split;[now apply ballot_membership|]. intros. now apply Same.
Qed.

Theorem call_policy_exit : forall E f env i es,
  valid_environment E env -> forallb clean_expr es = true ->
  forall s o, (exists pick, ends (adaptive_call E f env i es pick) s o) <->
    exists order run, arranged rv (entry_roles E (kernel E) f env es) order run /\
      ends (NativeCxxOrderBridge.begun_run (entry_roles E (kernel E) f env es) run (kernel E i)) s o.
Proof.
  intros * Good Clean s o. set (us := entry_roles E (kernel E) f env es).
  exact (adaptive_exit_iff rv us (kernel E i) (NativeCxxOrderBridge.started us s) o
    (roles_steady E f env es Good Clean)).
Qed.

Theorem call_policy_denial : forall E f env i es pick,
  valid_environment E env -> forallb clean_expr es = true ->
  forall s d u e, adaptive_call E f env i es pick d s = Some (Raised u e) ->
    only_allocation e -> served E e.
Proof.
  intros * Good Clean s d u e. exact (depth_storage E _
    (adaptive_call_valid E f env i es pick Good Clean) d s u e).
Qed.

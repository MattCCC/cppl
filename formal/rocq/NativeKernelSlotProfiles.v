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
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Theorem compiled_slots : forall A plan us vs, same_slots us vs ->
  same_evaluation A (compile_plan A plan us) (compile_plan A plan vs).
Proof.
  intros A plan. induction plan as [|i ps IH];intros us vs Both k h K d s.
  - revert k h K d s. induction Both as [|u v us vs Step _ Rest].
    + intros. apply K.
    + intros k h K d s. cbn [compile_plan in_turn].
      unfold chain. rewrite (Step d s).
      destruct (act v d s) as [[t a|t e| |]|];try reflexivity.
      apply Rest. intros. apply K.
  - destruct us as [|x xs],vs as [|y ys];try solve [inversion Both];try apply K.
    cbn [compile_plan]. destruct (take_operand i x xs) as [[ls u] rs] eqn:Pick.
    destruct (take_operand i y ys) as [[l v] r] eqn:Pick'.
    destruct (slot_choice _ _ _ _ _ _ _ _ _ _ _ Both Pick Pick') as [L [Step R]].
    unfold advance,chain. rewrite (Step d s).
    destruct (act v d s) as [[t a|t e| |]|];try reflexivity.
    apply (IH _ _ (slot_tail _ _ _ _ L R)). intros values.
    unfold splice. rewrite (slots_length _ _ L). apply K.
Qed.

Theorem slots_arrangement : forall A us vs k h s P, same_slots us vs ->
  (forall args, interchangeable (k args) (h args)) -> respects_profile A P ->
  by_arrangement A us k s P -> by_arrangement A vs h s P.
Proof.
  intros * Both K Respect All order run Arr.
  destruct (align_slots _ _ _ _ Arr us Both) as (src & orig & Plan & _ & Run).
  exact (Respect _ _ (fun d => Run k h K d s) (All src orig Plan)).
Qed.

Theorem slots_answers : forall A us vs k h s, same_slots us vs ->
  (forall args, interchangeable (k args) (h args)) ->
  by_arrangement A us k s (eventually_answers A) ->
  by_arrangement A vs h s (eventually_answers A).
Proof.
  intros * Both K. apply (slots_arrangement _ _ _ _ _ _ _ Both K).
  intros a b Eq [n Bound]. exists n. intros j High. rewrite <- Eq. now apply Bound.
Qed.

Theorem slots_policy : forall A us vs k h s P,
  same_slots us vs -> (forall args, interchangeable (k args) (h args)) ->
  steady_arguments us -> by_arrangement A us k s (eventually_answers A) ->
  respects_profile A P -> (by_policy A us k s P <-> by_policy A vs h s P).
Proof.
  intros * Both K Good Ready Respect.
  rewrite <- (profile_exact _ _ _ _ Good Ready _ Respect).
  rewrite <- (profile_exact A vs h s (slots_steady _ _ Both Good)
    (slots_answers _ _ _ _ _ _ Both K Ready) _ Respect).
  split;[exact (slots_arrangement _ _ _ _ _ _ _ Both K Respect)|].
  apply (slots_arrangement _ _ _ _ _ _ _ (slots_sym _ _ Both));[|assumption].
  intros args d t. symmetry. apply K.
Qed.

Theorem slots_pick_profile : forall A us vs k h s,
  same_slots us vs -> (forall args, interchangeable (k args) (h args)) ->
  steady_arguments us -> by_arrangement A us k s (eventually_answers A) ->
  forall pick, exists plan, valid_positions (length us) plan /\
    forall d, adaptive_order A pick vs h d s = adaptive_order A (scripted plan) us k d s.
Proof.
  intros * Both K Good Ready pick.
  destruct (proj1 (profile_member A vs h s (slots_steady _ _ Both Good)
    (slots_answers _ _ _ _ _ _ Both K Ready) (fun d => adaptive_order A pick vs h d s))
    (ex_intro _ pick (fun d => eq_refl))) as (p & Member & Same).
  rewrite <- (slots_length _ _ Both) in Member. apply ballot_membership in Member.
  exists p. split;[assumption|]. intros d.
  rewrite Same,(compiled_replay _ _ _ Member). symmetry. apply (compiled_slots _ _ _ _ Both k h K).
Qed.

Theorem slots_failure : forall A us vs k h s,
  same_slots us vs -> (forall args, interchangeable (k args) (h args)) ->
  forall d plans, missing A us k s d plans = missing A vs h s d plans.
Proof.
  intros * Both K d plans. induction plans as [|p ps IH];[reflexivity|].
  cbn [missing]. rewrite (compiled_slots A p _ _ Both _ _ K d s),IH. reflexivity.
Qed.

Theorem slots_depth_check : forall A us vs k h s,
  same_slots us vs -> (forall args, interchangeable (k args) (h args)) ->
  forall d, check_depth A us k s d = check_depth A vs h s d.
Proof.
  intros * Both K d. unfold check_depth. rewrite (slots_length _ _ Both).
  exact (slots_failure _ _ _ _ _ _ Both K d _).
Qed.

Theorem slots_ready : forall A us vs k h s,
  same_slots us vs -> (forall args, interchangeable (k args) (h args)) ->
  forall d, all_at A us k s d <-> all_at A vs h s d.
Proof.
  intros * Both K d. rewrite <- !check_depth_iff,(slots_depth_check _ _ _ _ _ _ Both K d).
  reflexivity.
Qed.

Theorem slots_scan : forall A us vs k h s,
  same_slots us vs -> (forall args, interchangeable (k args) (h args)) ->
  forall limit, scan_depth A us k s limit = scan_depth A vs h s limit.
Proof.
  intros * Both K limit. induction limit as [|n IH];[reflexivity|].
  cbn [scan_depth]. now rewrite (slots_depth_check _ _ _ _ _ _ Both K n),IH.
Qed.

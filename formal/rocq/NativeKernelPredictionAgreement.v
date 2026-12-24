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
From CppL Require Import NativeCxxArgumentOrder NativeKernelFiniteReplay.
From CppL Require Import NativeKernelAdaptiveDepths NativeKernelAdaptiveLogic.
From CppL Require Import NativeKernelAdaptiveReplay NativeKernelDirectCutoff.
From CppL Require Import NativeKernelOrderDepthTest NativeKernelOrderTrace NativeKernelTraceReplay.
From CppL Require Import NativeKernelAdaptiveSites NativeKernelOrderPeak.
From CppL Require Import NativeKernelOrderProfiles.
From CppL Require Import NativeKernelOrderClassification NativeKernelPredictedCalls NativeKernelComparisonExits NativeKernelOuterPrediction NativeKernelLogic NativeKernelPredictedDepth.
From CppL Require Import NativeKernelRecordedPeak NativeKernelDeliveryPartition NativeKernelAdaptivePrediction.
From CppL Require Import NativeKernelRunRequests NativeKernelPolicyRequests.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.



Section Alternatives.
Variables (E : platform) (M : heap) (n : nat) (p : option rv)
  (us : list operand) (k : list rv -> exec rv).
Hypothesis Policies : adaptive_delivery E M n p us k.

Theorem policies_defined : forall pick d,
  policy_call pick us k d (State M n) <> Some Undefined /\
  policy_call pick us k d (State M n) <> Some Terminated.
Proof.
  intros pick d. split;intro Hit;pose proof (delivered_exit _ _ _ _ _ (Policies pick) _ _ Hit) as D;
    inversion D.
Qed.

Theorem policies_frame : forall pick d o,
  policy_call pick us k d (State M n) = Some o ->
  exists t, answer_state o = Some t /\ memory t = M /\ n <= next t.
Proof.
  intros * Step. exact (delivery_frame _ _ _ _ _ (delivered_exit _ _ _ _ _ (Policies pick) _ _ Step)).
Qed.

Theorem policies_value : forall pick d t x,
  policy_call pick us k d (State M n) = Some (Returned t x) ->
  memory t = M /\ n <= next t /\ p = Some x.
Proof.
  intros * Step. exact (proj1 (delivery_return _ _ _ _ _ _)
    (delivered_exit _ _ _ _ _ (Policies pick) _ _ Step)).
Qed.

Theorem policies_raise : forall pick d t e,
  policy_call pick us k d (State M n) = Some (Raised t e) ->
  memory t = M /\ n <= next t /\
    ((e = SubstitutionFailure /\ p = None) \/ (only_allocation e /\ served E e)).
Proof.
  intros * Step. exact (proj1 (delivery_raise _ _ _ _ _ _)
    (delivered_exit _ _ _ _ _ (Policies pick) _ _ Step)).
Qed.

Theorem policies_exclusive : forall pick d t x,
  policy_call pick us k d (State M n) = Some (Returned t x) ->
  forall other h u, policy_call other us k h (State M n) <> Some (Raised u SubstitutionFailure).
Proof.
  intros * Step other h u Fail. destruct (policies_value _ _ _ _ Step) as [_ [_ Eq]].
  pose proof (proj1 (delivery_substitution _ _ _ _ _)
    (delivered_exit _ _ _ _ _ (Policies other) _ _ Fail)) as [_ [_ Bad]]. congruence.
Qed.

Theorem policies_unique : forall pick d o, policy_call pick us k d (State M n) = Some o ->
  ~ refusal o -> forall q, adaptive_delivery E M n q us k -> q = p.
Proof.
  intros * Step Ok q Other. exact (delivered_observable _ _ _ _ _ (Policies pick)
    (ex_intro _ d (ex_intro _ o (conj Step Ok))) q (Other pick)).
Qed.

Theorem policies_agreement : forall pick other d h o v,
  policy_call pick us k d (State M n) = Some o ->
  policy_call other us k h (State M n) = Some v ->
  ~refusal o -> ~refusal v ->
  exists t u, o = response p t /\ v = response p u /\ memory t = memory u.
Proof.
  intros pick other d h o v. exact (deliveries_agree E M n p _ _ d h o v (Policies pick) (Policies other)).
Qed.

Theorem policies_hidden : forall q, q <> p -> adaptive_delivery E M n q us k ->
  forall pick, exists b t e, cutoff (policy_call pick us k) (State M n) b (Raised t e) /\
    memory t = M /\ n <= next t /\ only_allocation e /\ served E e.
Proof.
  intros q Different Other pick.
  destruct (delivered_unique_or_refusal _ _ _ _ _ _ (Other pick) (Policies pick))
    as [Bad|Fail];[contradiction|].
  destruct (Policies pick) as (b & o & Cut & Delivered).
  specialize (Fail _ _ (cutoff_start _ _ _ _ Cut)).
  destruct Delivered as [t x Heap High Answer|t Heap High Answer|t e Heap High Kind Request].
  - contradiction.
  - discriminate.
  - exists b,t,e. auto.
Qed.

(* ps are texts of the operands and body is one of k: of a policy it is asked
   that E grants the replay in the order that this policy takes. *)
Theorem policies_granted : forall ps body, written E us ps -> (forall rs, performs E (k rs) (body rs)) ->
  forall pick, grants_policy E pick us k ps body (NativeCxxOrderBridge.started us (State M n)) ->
  exists b t, cutoff (policy_call pick us k) (State M n) b (response p t) /\
    memory t = M /\ n <= next t.
Proof.
  intros ps body Texts Body pick Grant. refine (delivered_unfailed E M n p _ _ (Policies pick)).
  exact (policy_outcome E pick us k ps body _ Texts Body Grant).
Qed.

(* One policy that E grants is enough. *)
Theorem policies_granted_unique : forall ps body, written E us ps -> (forall rs, performs E (k rs) (body rs)) ->
  (exists pick, grants_policy E pick us k ps body (NativeCxxOrderBridge.started us (State M n))) ->
  forall q, adaptive_delivery E M n q us k -> q = p.
Proof.
  intros ps body Texts Body [pick Grant] q Other.
  destruct (policies_granted ps body Texts Body pick Grant) as (b & t & Cut & _).
  apply (policies_unique _ _ _ (cutoff_start _ _ _ _ Cut));[|assumption].
  destruct p;[unfold refusal;auto|unfold refusal,only_allocation;discriminate].
Qed.
End Alternatives.

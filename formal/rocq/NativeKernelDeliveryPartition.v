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
From CppL Require Import NativeKernelPredictedCalls NativeKernelComparisonExits NativeKernelOuterPrediction NativeKernelLogic NativeKernelPredictedDepth.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.



Theorem delivery_return : forall E M n p t x,
  delivery E M n p (Returned t x) <-> memory t = M /\ n <= next t /\ p = Some x.
Proof.
  intros. split;[intro D;inversion D;auto|intros [H [Le Eq]];now constructor].
Qed.

Theorem delivery_raise : forall E M n p t e,
  delivery E M n p (Raised t e) <-> memory t = M /\ n <= next t /\
    ((e = SubstitutionFailure /\ p = None) \/ (only_allocation e /\ served E e)).
Proof.
  intros. split.
  - intros D. inversion D;subst;auto.
  - intros [H [Le [[-> ->]|[Kind Service]]]];now constructor.
Qed.

Lemma delivery_substitution : forall E M n p t,
  delivery E M n p (Raised t SubstitutionFailure) <->
  memory t = M /\ n <= next t /\ p = None.
Proof.
  intros. rewrite delivery_raise. unfold only_allocation. split.
  - intros [H [Le [[_ Eq]|[Impossible _]]]];[auto|discriminate].
  - intros [H [Le Eq]]. split;[assumption|]. split;[assumption|]. left. now split.
Qed.

Theorem delivered_storage : forall E M n t e, only_allocation e ->
  (forall p, delivery E M n p (Raised t e)) <->
  memory t = M /\ n <= next t /\ served E e.
Proof.
  intros * Kind. split.
  - intros All. specialize (All None). rewrite delivery_raise in All.
    destruct All as [Heap [High [[-> _]|[_ Request]]]];[discriminate|auto].
  - intros [Heap [High Request]] p. now apply RequestRejected.
Qed.

Theorem delivery_defined : forall E M n p o, delivery E M n p o ->
  o <> Undefined /\ o <> Terminated.
Proof. intros * Step. destruct Step;split;discriminate. Qed.

Theorem delivery_unique_or_refusal : forall E M n p q o,
  delivery E M n p o -> delivery E M n q o -> p = q \/ refusal o.
Proof.
  intros * Left Right. destruct (delivery_model _ _ _ _ _ Left) as [[F _]|[_ Eq]];[now right|].
  destruct (delivery_model _ _ _ _ _ Right) as [[F _]|[_ Eq']];[now right|left;congruence].
Qed.

Theorem delivery_refusal_independent : forall E M n p o, delivery E M n p o ->
  refusal o -> forall q, delivery E M n q o.
Proof.
  intros * D Refused q. destruct D.
  - contradiction.
  - discriminate.
  - now apply RequestRejected.
Qed.

Theorem delivered_unique_or_refusal : forall E M n p q m,
  delivers E M n p m -> delivers E M n q m ->
  p = q \/ forall d o, m d (State M n) = Some o -> refusal o.
Proof.
  intros * (d & o & Cut & Left) (j & v & Cut' & Right).
  destruct (cutoff_unique _ _ _ _ _ _ Cut Cut') as [_ <-].
  destruct (delivery_unique_or_refusal _ _ _ _ _ _ Left Right) as [Eq|Fail];[now left|].
  right. intros h a Hit. apply (cutoff_result _ _ _ _ Cut) in Hit as [_ <-]. exact Fail.
Qed.

Theorem delivered_refusal_independent : forall E M n p m,
  delivers E M n p m -> (exists d o, m d (State M n) = Some o /\ refusal o) ->
  forall q, delivers E M n q m.
Proof.
  intros * (d & o & Cut & D) (j & v & Hit & Fail) q.
  apply (cutoff_result _ _ _ _ Cut) in Hit as [_ <-].
  exists d,o. split;[assumption|exact (delivery_refusal_independent _ _ _ _ _ D Fail q)].
Qed.

Theorem delivered_observable : forall E M n p m, delivers E M n p m ->
  (exists d o, m d (State M n) = Some o /\ ~ refusal o) ->
  forall q, delivers E M n q m -> q = p.
Proof.
  intros * L (d & o & Done & Ok) q R.
  destruct (delivered_unique_or_refusal _ _ _ _ _ _ R L) as [Eq|Fail];
    [assumption|contradiction (Ok (Fail _ _ Done))].
Qed.

Theorem delivered_progress : forall E M n p m, delivers E M n p m ->
  (exists d t, m d (State M n) = Some (response p t) /\ memory t = M /\ n <= next t) \/
  (exists d t e, m d (State M n) = Some (Raised t e) /\ only_allocation e /\ served E e).
Proof.
  intros * (d & o & Cut & D). pose proof (cutoff_start _ _ _ _ Cut) as Start.
  destruct (delivery_model _ _ _ _ _ D) as [[Kind (t & e & -> & Request)]|[Ordinary _]].
  - right. exists d,t,e. auto.
  - destruct (delivered_response _ _ _ _ _ D Ordinary) as (t & -> & Same & High).
    left. exists d,t. auto.
Qed.

From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxOperandSelection.
From CppL Require Import NativeCxxInteger NativeCxxDepth NativeCxxProgramDepth NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxEquations NativeCxxArgumentOrder NativeCxxReadOrder NativeCxxSimpleCalls NativeCxxSingleAction
  NativeCxxSparseOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelProgram NativeKernelEntryOrder
  NativeKernelCallSites NativeKernelSparseCalls NativeKernelFieldOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelScheduleTransport.
From CppL Require Import NativeKernelScheduleTree.
From CppL Require Import NativeKernelScheduleGate.
From CppL Require Import NativeKernelDirectDepths NativeKernelFiniteReplay NativeKernelDirectCutoff.
From CppL Require Import NativeKernelScheduleDepth NativeKernelReturningSites NativeKernelFloatFactoryResults NativeKernelDirectReplay NativeKernelMotivePrediction.
From CppL Require Import NativeKernelExactSlots NativeKernelExactGate NativeKernelExactTree.
From CppL Require Import NativeKernelTrialTransport NativeKernelAnyTreeExit NativeKernelScheduleProbe NativeKernelComparisonExits NativeKernelPredictedDepth NativeKernelScheduledReplay.
From CppL Require Import
  NativeKernelOperandChoice NativeKernelAdaptiveOrder NativeKernelScriptedOrder NativeKernelOrderBallots
  NativeKernelOrderCompiler NativeKernelOrderUniform NativeKernelOrderStability NativeKernelOrderTrace
  NativeKernelTraceReplay NativeKernelOrderDepthTest NativeKernelOrderProfiles NativeKernelOrderPartition
  NativeKernelOrderPrefix NativeKernelOrderResults NativeKernelOrderExecution NativeKernelOrderProbe
  NativeKernelProbeDepth NativeKernelOrderSlots NativeKernelOrderCoupling NativeKernelSlotProfiles
  NativeKernelDepth NativeKernelVariableOrder NativeKernelAdaptiveDepths NativeKernelAdaptiveLogic
  NativeKernelAdaptiveReplay NativeKernelAdaptiveSites NativeKernelOrderInterrupt NativeKernelArgumentCutoff
  NativeKernelReplayInterrupt NativeKernelRecordedPeak NativeKernelTraceExtension NativeKernelScheduledPrediction
  NativeKernelOrderPeak NativeKernelOrderClassification NativeKernelDeliveryPartition NativeKernelAdaptivePrediction
  NativeKernelPredictionAgreement NativeKernelRecordedOrigin.
From CppL Require Import NativeKernelNestedPolicy NativeKernelTraceTransport NativeKernelPredictionSites.
From CppL Require Import NativeKernelNestedTraces.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition located pick us k s (o : outcome state rv) :=
  match o with
  | Returned _ _ => body_exit pick us k s o
  | Raised t e => argument_failure pick us k s t e \/ body_exit pick us k s o
  | _ => False
  end.

Theorem located_at : forall E pick us k s d o,
  steady_arguments us -> (forall args, depths_valid E (k args)) ->
  adaptive_order rv pick us k d s = Some o -> o <> Undefined -> o <> Terminated ->
  located pick us k s o.
Proof.
  intros * Good Body Done Valid Normal.
  destruct o as [t r|t e| |];try contradiction.
  - apply probe_success in Done as (v & args & Run & Step).
    exact (locate_body_exit E _ _ _ _ _ Good Body d v args Run Step).
  - apply probe_exception in Done as [Early|(v & args & Run & Step)].
    + left. exact (locate_argument_failure _ _ _ _ _ _ Good d Early).
    + right. exact (locate_body_exit E _ _ _ _ _ Good Body d v args Run Step).
Qed.

Lemma body_cut : forall pick us k s o, body_exit pick us k s o ->
  exists b, cutoff (adaptive_order rv pick us k) s b o.
Proof.
  intros * (n & m & v & args & _ & _ & _ & _ & _ & Cut).
  now exists (Nat.max n m).
Qed.

Theorem located_cut : forall pick us k s o, located pick us k s o ->
  exists b, cutoff (adaptive_order rv pick us k) s b o.
Proof.
  intros * L. destruct o;try contradiction;[now apply body_cut|].
  destruct L as [(n & _ & _ & Cut)|B];[now exists n|now apply body_cut].
Qed.

Theorem located_unique : forall pick us k s o a,
  located pick us k s o -> located pick us k s a -> o = a.
Proof.
  intros * L R. destruct (located_cut _ _ _ _ _ L) as [n First].
  destruct (located_cut _ _ _ _ _ R) as [m Second].
  exact (proj2 (cutoff_unique _ _ _ _ _ _ First Second)).
Qed.

Theorem located_early_iff : forall pick us k s u e,
  located pick us k s (Raised u e) ->
  (argument_failure pick us k s u e <-> ~ body_exit pick us k s (Raised u e)).
Proof.
  intros * Result. split;[intro Early;exact (exit_exclusive _ _ _ _ _ _ _ Early)|].
  intros No. destruct Result;[assumption|contradiction].
Qed.

Theorem delivery_located : forall E M n p pick us k, steady_arguments us ->
  (forall args, depths_valid E (k args)) ->
  delivers E M n p (adaptive_order rv pick us k) ->
  exists o, located pick us k (State M n) o /\ delivery E M n p o.
Proof.
  intros * Good Body (b & o & Cut & D).
  destruct (delivery_defined _ _ _ _ _ D) as [Valid Normal].
  exists o. split;[|assumption].
  exact (located_at _ _ _ _ _ _ _ Good Body (cutoff_start _ _ _ _ Cut) Valid Normal).
Qed.

Theorem delivery_origin_iff : forall E M n p pick us k,
  steady_arguments us -> (forall args, depths_valid E (k args)) ->
  (delivers E M n p (adaptive_order rv pick us k) <->
    exists o, located pick us k (State M n) o /\ delivery E M n p o).
Proof.
  intros * Good Body. split;[now apply delivery_located|].
  intros (o & L & Exit). destruct (located_cut _ _ _ _ _ L) as [b Cut].
  exists b,o. now split.
Qed.

Theorem delivery_granted_location : forall E M n p pick us k,
  steady_arguments us -> (forall args, depths_valid E (k args)) ->
  always_allocates E -> delivers E M n p (adaptive_order rv pick us k) ->
  exists u, memory u = M /\ n <= next u /\ located pick us k (State M n) (response p u).
Proof.
  intros * Good Body Grant Done.
  destruct (grant_delivery _ _ _ _ _ Grant Done) as (b & u & Cut & Heap & High).
  exists u. split;[assumption|]. split;[assumption|].
  exact (located_at E _ _ _ _ _ _ Good Body (cutoff_start _ _ _ _ Cut)
    ltac:(destruct p;discriminate) ltac:(destruct p;discriminate)).
Qed.

Theorem delivered_argument_exit : forall E M n p pick us k t e,
  delivers E M n p (adaptive_order rv pick us k) ->
  argument_failure pick us k (State M n) t e ->
  memory t = M /\ n <= next t /\
    ((e = SubstitutionFailure /\ p = None) \/ (only_allocation e /\ served E e)).
Proof.
  intros * Done (b & _ & _ & Cut).
  exact (proj1 (delivery_raise _ _ _ _ _ _)
    (delivered_exit _ _ _ _ _ Done _ _ (cutoff_start _ _ _ _ Cut))).
Qed.

Theorem delivered_body_exit : forall E M n p pick us k o,
  delivers E M n p (adaptive_order rv pick us k) -> body_exit pick us k (State M n) o ->
  delivery E M n p o.
Proof.
  intros * Done B. destruct (body_cut _ _ _ _ _ B) as [b Cut].
  exact (delivered_exit _ _ _ _ _ Done _ _ (cutoff_start _ _ _ _ Cut)).
Qed.

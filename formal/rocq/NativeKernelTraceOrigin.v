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


Section Paired.
Variables (p : next_pick) (us : list operand) (q : next_pick) (vs : list operand) (s : state).
Hypothesis Same : same_trace p us q vs s.

Theorem trace_argument_cut : forall n o,
  argument_cut p us s n o <-> argument_cut q vs s n o.
Proof.
  intros. split;intros Cut j;
    [rewrite <- (trace_probes _ _ _ _ _ Same)|rewrite (trace_probes _ _ _ _ _ Same)];apply Cut.
Qed.

Theorem trace_call_cut : forall k n o,
  cutoff (adaptive_order rv p us k) s n o <-> cutoff (adaptive_order rv q vs k) s n o.
Proof.
  intros. split;intros Cut j;
    [rewrite <- (proj2 (Same j))|rewrite (proj2 (Same j))];apply Cut.
Qed.

Theorem trace_call_delayed : forall k d,
  adaptive_order rv p us k d s = None <-> adaptive_order rv q vs k d s = None.
Proof. intros. now rewrite (proj2 (Same d)). Qed.

Theorem trace_invoked : forall d v args, invoked p us d s v args <-> invoked q vs d s v args.
Proof. intros. unfold invoked. now rewrite (trace_probes _ _ _ _ _ Same). Qed.

Theorem trace_early : forall d t e, before_body p us d s t e <-> before_body q vs d s t e.
Proof. intros. exact (trace_stops _ _ _ _ _ Same d (Thrown t e)). Qed.

Theorem trace_late : forall k d t e, in_body p us d s k t e <-> in_body q vs d s k t e.
Proof.
  intros. unfold in_body. split;intros (v & args & Run & Step);exists v,args;
    split;try assumption;[apply (proj1 (trace_invoked _ _ _))|apply (proj2 (trace_invoked _ _ _))];assumption.
Qed.

Theorem trace_failure : forall k t e,
  argument_failure p us k s t e -> argument_failure q vs k s t e.
Proof.
  intros * (n & Arg & _ & Cut).
  pose proof (proj1 (trace_argument_cut _ _) Arg) as Other.
  exists n. split;[assumption|]. split;[|exact (proj1 (trace_call_cut _ _ _) Cut)].
  exact (proj1 (proj1 (probe_interrupted q vs n s (Thrown t e)) (argument_start _ _ _ _ _ Other))).
Qed.

Theorem trace_body : same_slots us vs -> forall k o,
  body_exit p us k s o -> body_exit q vs k s o.
Proof.
  intros Slots k o (n & m & t & args & Arg & Valid & C & Size & K & Cut).
  exists n,m,t,args. split;[exact (proj1 (trace_argument_cut _ _) Arg)|].
  split;[now rewrite <- (slots_length _ _ Slots),<- (proj1 (Same n))|].
  split.
  - pose proof (proj1 (trace_computed _ _ _ _ _ Same Slots n t _) C) as Other.
    rewrite (proj1 (Same n)) in Other. exact Other.
  - split;[now rewrite <- (slots_length _ _ Slots)|]. split;[assumption|].
    exact (proj1 (trace_call_cut _ _ _) Cut).
Qed.

End Paired.

Theorem trace_origin_iff : forall p us q vs s k o, same_slots us vs ->
  same_trace p us q vs s ->
  (body_exit p us k s o <-> body_exit q vs k s o).
Proof.
  intros * Both Same. split.
  - exact (trace_body _ _ _ _ _ Same Both k o).
  - exact (trace_body _ _ _ _ _ (same_trace_sym _ _ _ _ _ Same) (slots_sym _ _ Both) k o).
Qed.

Theorem trace_failure_iff : forall p us q vs s k t e,
  same_trace p us q vs s ->
  (argument_failure p us k s t e <-> argument_failure q vs k s t e).
Proof.
  intros * Same. split.
  - exact (trace_failure _ _ _ _ _ Same k t e).
  - exact (trace_failure _ _ _ _ _ (same_trace_sym _ _ _ _ _ Same) k t e).
Qed.

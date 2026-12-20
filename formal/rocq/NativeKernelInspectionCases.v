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
From CppL Require Import NativeKernelNestedAdaptiveReplay NativeKernelNestedThresholds NativeKernelNestedPeak NativeKernelNestedDelivery NativeKernelDeliveryOrigin.
From CppL Require Import NativeKernelOrderInspection NativeKernelInspectionSoundness NativeKernelNestedLocations NativeKernelTreeMatch.
From CppL Require Import NativeKernelNestedInspection.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.



(* The executable check discriminates exit classes. Equality with the
   predicted value and the storage-service witness follow from delivery,
   not from the Boolean test. *)
Definition class_return (p : option rv) (_ : state) (_ : rv) : bool :=
  match p with Some _ => true | None => false end.
Definition class_raise (p : option rv) (_ : state) (e : exception_kind) : bool :=
  match p,e with None,SubstitutionFailure => true | _,_ => storage_failure e end.

Definition check_class E f env i es s p :=
  check_call E f env i es s (class_return p) (class_raise p).

Theorem storage_class : forall p t e, only_allocation e -> class_raise p t e = true.
Proof.
  intros [] t e Storage;[exact Storage|]. destruct e;try discriminate;reflexivity.
Qed.

Theorem delivery_class : forall E M n p o, delivery E M n p o ->
  permitted_answer (class_return p) (class_raise p) o.
Proof.
  intros * Step. destruct Step as [t r Heap Later ->|t Heap Later ->|t e Heap Later Fail Service];
    try reflexivity. exact (storage_class p t e Fail).
Qed.

Theorem replay_class : forall E t r o, concrete_exit E t r o ->
  permitted_answer (class_return (Some r)) (class_raise (Some r)) o.
Proof.
  intros * [Step _]. destruct Step;[reflexivity|assumption].
Qed.

Theorem class_check_delivery : forall E f env M n i es p,
  family_delivery E f env M n i es p -> forall d,
  check_class E f env i es (State M n) p d = None <-> call_ready E f env i es (State M n) d.
Proof.
  intros * All d. split.
  - intro Pass. apply every_tree_iff. exact (tree_success _ _ _ _ _ _ _ _ d Pass).
  - intros Ready. apply tree_check_complete;[|now apply every_tree_iff].
    intros test Check pick fuel outer j o Hit.
    exact (delivery_class _ _ _ _ _ (delivered_exit _ _ _ _ _ (All test Check pick fuel outer) j o Hit)).
Qed.

Theorem class_check_recorded : forall id f i es E env M n d t r,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  valid_environment E env ->
  row_source E f env i es d (State M n) = Some (Returned t r) ->
  forall j, check_class E f env i es (State M n) (Some r) j = None <->
    call_ready E f env i es (State M n) j.
Proof.
  intros * Owner Fresh Input Good Src j. split.
  - intro Pass. apply every_tree_iff. exact (tree_success _ _ _ _ _ _ _ _ j Pass).
  - intros Ready. apply tree_check_complete;[|now apply every_tree_iff].
    intros test Check pick fuel outer h o Hit.
    exact (replay_class _ _ _ _ (proj2 (nested_adaptive_replay _ _ _ _ _ _ _ _ _ _ _ Owner Fresh Input Good Src test Check pick fuel outer) h o Hit)).
Qed.

Theorem class_recorded_peak : forall id f i es E env M n d t r,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  valid_environment E env ->
  row_source E f env i es d (State M n) = Some (Returned t r) ->
  exists plan b o, tree_peak E f env i es (State M n) plan b o /\
    concrete_exit E t r o /\
    forall j, check_class E f env i es (State M n) (Some r) j = None <-> b <= j.
Proof.
  intros * Owner Fresh Input Good Src.
  destruct (tree_peak_recorded _ _ _ _ _ _ _ _ _ _ _ Owner Fresh Input Good Src) as (p & b & o & Peak & Exit).
  exists p,b,o. split;[assumption|]. split;[assumption|].
  intros j. rewrite (class_check_recorded _ _ _ _ _ _ _ _ _ _ _ Owner Fresh Input Good Src j),<- every_tree_iff.
  exact (proj1 (proj2 Peak) j).
Qed.

Theorem class_predicted_peak : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  below n M -> comparison_ready id f i es env M -> valid_environment E env ->
  exists p plan b o, family_delivery E f env M n i es p /\
    tree_peak E f env i es (State M n) plan b o /\ delivery E M n p o /\
    forall j, check_class E f env i es (State M n) p j = None <-> b <= j.
Proof.
  intros * Owner Member Fresh Inputs Good.
  destruct (prediction_peak _ _ _ _ _ _ _ _ Owner Member Fresh Inputs Good) as (p & plan & b & o & Valid & Source & Cut & Exit & Sharp).
  destruct (family_adaptive _ _ _ _ _ _ _ _ Owner Member Fresh Inputs Good) as (v & _ & All).
  pose proof (inherit_peak E f env i es (State M n) plan b o Valid Cut Sharp) as Peak.
  exists v,plan,b,o. split;[assumption|]. split;[assumption|]. split.
  - pose proof (proj2 (proj2 Peak) _ (test_reads _ _ _ _) basic_picker 0) as Here.
    exact (delivered_exit _ _ _ _ _ (All _ (test_reads _ _ _ _) basic_picker 0 (scripted plan))
      _ _ (cutoff_start _ _ _ _ Here)).
  - intros j. now rewrite (class_check_delivery _ _ _ _ _ _ _ _ All),Sharp.
Qed.

Theorem class_issue_depth : forall E f env i es s p d plan reason,
  valid_environment E env -> forallb clean_expr es = true ->
  (exists bound, check_class E f env i es s p bound = None) ->
  check_class E f env i es s p d = Some (plan,reason) -> reason = NeedDepth.
Proof.
  intros * Good Clean [bound Pass] Issue.
  destruct (examine_issue _ _ _ _ _ _ _ _ Issue) as [_ [Fail Bad]].
  destruct (adaptive_order rv (scripted plan) (outer_args E f env es) (kernel E i) d s)
    as [o|] eqn:Step.
  - pose proof (examined_safe (class_return p) (class_raise p) _ (kernel E i) s
      (policy_stability E _ _ (arguments_valid E (scope_of f) env es Good Clean) (kernel_valid E i))
      bound Pass (scripted plan) d o Step) as Safe.
    exfalso. apply Bad. rewrite <- Fail. apply inspection_pass. exists o. now split.
  - symmetry. exact Fail.
Qed.

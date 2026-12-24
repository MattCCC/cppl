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
From CppL Require Import NativeKernelPredictionAgreement.
From CppL Require Import NativeKernelRunRequests NativeKernelSiteRequests.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.



Theorem prediction_defined : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  below n M -> comparison_ready id f i es env M -> valid_environment E env ->
  forall pick d, adaptive_call E f env i es pick d (State M n) <> Some Undefined /\
    adaptive_call E f env i es pick d (State M n) <> Some Terminated.
Proof.
  intros * Owner Member Fresh Inputs Good.
  destruct (prediction_adaptive _ _ _ _ _ _ _ _ Owner Member Fresh Inputs Good) as (p & Source & All).
  pose proof (policies_defined E M n p (entry_roles E (kernel E) f env es) (kernel E i) All) as Defined.
  exact Defined.
Qed.

Theorem prediction_frame : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  below n M -> comparison_ready id f i es env M -> valid_environment E env ->
  forall pick d o, adaptive_call E f env i es pick d (State M n) = Some o ->
    exists t, answer_state o = Some t /\ memory t = M /\ n <= next t.
Proof.
  intros * Owner Member Fresh Inputs Good.
  destruct (prediction_adaptive _ _ _ _ _ _ _ _ Owner Member Fresh Inputs Good) as (p & Source & All).
  exact (policies_frame E M n p (entry_roles E (kernel E) f env es) (kernel E i) All).
Qed.

Theorem prediction_refusal : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  below n M -> comparison_ready id f i es env M -> valid_environment E env ->
  forall pick d t e, adaptive_call E f env i es pick d (State M n) = Some (Raised t e) ->
    e <> SubstitutionFailure -> only_allocation e /\ served E e.
Proof.
  intros * Owner Member Fresh Inputs Good.
  destruct (prediction_adaptive _ _ _ _ _ _ _ _ Owner Member Fresh Inputs Good) as (p & Source & All).
  intros pick d t e Step Other.
  destruct (policies_raise E M n p (entry_roles E (kernel E) f env es) (kernel E i)
    All pick d t e Step) as [_ [_ [[Bad _]|Result]]];[contradiction|assumption].
Qed.

Theorem prediction_exclusive : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  below n M -> comparison_ready id f i es env M -> valid_environment E env ->
  forall pick d t x, adaptive_call E f env i es pick d (State M n) = Some (Returned t x) ->
  forall q h u, adaptive_call E f env i es q h (State M n) <> Some (Raised u SubstitutionFailure).
Proof.
  intros * Owner Member Fresh Inputs Good.
  destruct (prediction_adaptive _ _ _ _ _ _ _ _ Owner Member Fresh Inputs Good) as (p & Source & All).
  exact (policies_exclusive E M n p (entry_roles E (kernel E) f env es) (kernel E i) All).
Qed.

Theorem source_policy_agreement : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  below n M -> comparison_ready id f i es env M -> valid_environment E env ->
  exists p, forall pick d h o v,
    row_source E f env i es d (State M n) = Some o ->
    adaptive_call E f env i es pick h (State M n) = Some v ->
    ~refusal o -> ~refusal v ->
    exists t u, o = response p t /\ v = response p u /\ memory t = memory u.
Proof.
  intros * Owner Member Fresh Inputs Good.
  destruct (prediction_adaptive _ _ _ _ _ _ _ _ Owner Member Fresh Inputs Good) as (p & Source & All).
  exists p. intros pick d h o v.
  exact (deliveries_agree E M n p _ _ d h o v Source (All pick)).
Qed.

Theorem predicted_observation : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  below n M -> comparison_ready id f i es env M -> valid_environment E env ->
  forall pick d o, adaptive_call E f env i es pick d (State M n) = Some o ->
    ~refusal o -> delivers E M n (answer_of o) (row_source E f env i es) /\
    forall other, delivers E M n (answer_of o) (adaptive_call E f env i es other).
Proof.
  intros * Owner Member Fresh Inputs Good.
  destruct (prediction_adaptive _ _ _ _ _ _ _ _ Owner Member Fresh Inputs Good) as (p & Source & All).
  intros pick d o Step Ordinary.
  destruct (delivery_model _ _ _ _ _ (delivered_exit _ _ _ _ _ (All pick) d o Step))
    as [[Fail _]|[_ Eq]];[contradiction|]. now rewrite Eq.
Qed.

Theorem observed_substitution : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  below n M -> comparison_ready id f i es env M -> valid_environment E env ->
  forall pick d t, adaptive_call E f env i es pick d (State M n) = Some (Raised t SubstitutionFailure) ->
    delivers E M n None (row_source E f env i es) /\
    forall other, delivers E M n None (adaptive_call E f env i es other).
Proof.
  intros * Owner Member Fresh Inputs Good pick d t Step.
  exact (predicted_observation _ _ _ _ _ _ _ _ Owner Member Fresh Inputs Good pick d _ Step ltac:(discriminate)).
Qed.

Theorem observed_return : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  below n M -> comparison_ready id f i es env M -> valid_environment E env ->
  forall pick d t x, adaptive_call E f env i es pick d (State M n) = Some (Returned t x) ->
    delivers E M n (Some x) (row_source E f env i es) /\
    forall other, delivers E M n (Some x) (adaptive_call E f env i es other).
Proof.
  intros * Owner Member Fresh Inputs Good pick d t x Step.
  exact (predicted_observation _ _ _ _ _ _ _ _ Owner Member Fresh Inputs Good pick d _ Step ltac:(unfold refusal;auto)).
Qed.

Theorem granted_prediction : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  below n M -> comparison_ready id f i es env M -> valid_environment E env ->
  names_no_trial E -> forall ls, text_names E env ls ->
  exists p b, (grants E (call_text f ls i es) (State M n) -> exists t, memory t = M /\ n <= next t /\
    forall d, b <= d -> row_source E f env i es d (State M n) = Some (response p t)) /\
  forall pick, grants_replay E f env ls i es pick (State M n) -> exists t, memory t = M /\ n <= next t /\
    forall d, b <= d -> adaptive_call E f env i es pick d (State M n) = Some (response p t).
Proof.
  intros * Owner Member Fresh Inputs Good Trials ls Names.
  destruct (prediction_bound _ _ _ _ _ _ _ _ Owner Member Fresh Inputs Good) as (p & b & (a & o & Cut & Post) & Bound).
  exists p,(a+b). split.
  - intros Grant.
    destruct (delivered_unfailed E M n p _ (source_outcome E Trials id f i es env ls Owner Member Names _ Grant)
      (ex_intro _ a (ex_intro _ o (conj Cut Post)))) as (c & t & First & Heap & High).
    destruct (cutoff_unique _ _ _ _ _ _ Cut First) as [<- ->].
    exists t. split;[assumption|]. split;[assumption|]. intros d Le.
    apply (proj2 (cutoff_result _ _ _ _ Cut d _)). split;[lia|reflexivity].
  - intros pick Grant. destruct (Bound pick) as (v & D & Done).
    assert (Free : ~refusal v).
    { destruct v as [t r|t e| |];try (intros No;exact No). intros Fail. unfold refusal,only_allocation in Fail.
      rewrite (replay_outcome E Trials id f i es env ls Owner Member Names pick _ Grant b t e (Done b (le_n _))) in Fail.
      discriminate Fail. }
    destruct (delivered_response _ _ _ _ _ D Free) as (t & -> & Same & Later).
    exists t. split;[assumption|]. split;[assumption|]. intros d Le. apply Done. lia.
Qed.

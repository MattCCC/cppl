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
From CppL Require Import NativeKernelAdaptiveSites NativeKernelOrderTrace NativeKernelTraceReplay NativeKernelOrderPartition NativeKernelOrderResults NativeKernelOrderPrefix NativeKernelOrderExecution NativeKernelOrderProbe NativeKernelProbeDepth.
From CppL Require Import NativeKernelOrderInterrupt.
From CppL Require Import NativeKernelArgumentCutoff NativeKernelReplayInterrupt NativeKernelRecordedPeak.
From CppL Require Import NativeKernelRunRequests NativeKernelSiteRequests.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.



Definition argument_failure pick us k s t e :=
  exists n, argument_cut pick us s n (Raised t e) /\
    first_stop n s (touched (itinerary pick us n s) us) (Thrown t e) /\
    cutoff (adaptive_order rv pick us k) s n (Raised t e).

Definition body_exit pick us k s o :=
  exists n m v args, argument_cut pick us s n (Returned v args) /\
    valid_positions (length us) (itinerary pick us n s) /\
    computed n (touched (itinerary pick us n s) us) s v (fetch (itinerary pick us n s) args) /\
    length args = length us /\ cutoff (k args) v m o /\
    cutoff (adaptive_order rv pick us k) s (Nat.max n m) o.

Lemma locate_argument_failure : forall pick us k s t e, steady_arguments us ->
  forall d, before_body pick us d s t e -> argument_failure pick us k s t e.
Proof.
  intros * Good d Stop.
  destruct (argument_threshold _ _ _ Good d (Raised t e)
    (proj2 (probe_interrupted pick us d s (Thrown t e)) Stop)) as [n Cut].
  pose proof (proj1 (probe_interrupted _ _ _ _ (Thrown t e)) (argument_start _ _ _ _ _ Cut)) as First.
  exists n. split;[assumption|]. split;[exact (proj1 First)|exact (early_cutoff _ _ _ _ _ _ Cut k)].
Qed.

Lemma locate_body_exit : forall E pick us k s o,
  steady_arguments us -> (forall xs, depths_valid E (k xs)) ->
  forall d v args, invoked pick us d s v args -> k args d v = Some o -> body_exit pick us k s o.
Proof.
  intros * Good Body d v args Run Step.
  destruct (invoked_threshold _ _ _ _ _ _ _ _ _ Good Body Run Step)
    as (n & m & _ & _ & Arg & Cut & Call).
  pose proof (argument_start _ _ _ _ _ Arg) as Start.
  destruct (body_position _ _ _ _ _ _ Start) as [_ [_ [Size C]]].
  exists n,m,v,args. split;[assumption|]. split;[exact (proj1 (probe_parameters _ _ _ _ _ _ Start))|].
  split;[exact C|]. split;[exact Size|now split].
Qed.

Theorem exit_exclusive : forall pick us k s t e o, argument_failure pick us k s t e ->
  ~ body_exit pick us k s o.
Proof.
  intros * (n & Early & _) (j & m & v & args & Late & _).
  destruct (argument_unique _ _ _ _ _ _ _ Early Late) as [_ Bad]. discriminate.
Qed.

Theorem body_outcome_unique : forall pick us k s a b,
  body_exit pick us k s a -> body_exit pick us k s b -> a = b.
Proof.
  intros * (n & m & v & args & _ & _ & _ & _ & _ & Cut)
    (j & h & w & xs & _ & _ & _ & _ & _ & Cut').
  exact (proj2 (cutoff_unique _ _ _ _ _ _ Cut Cut')).
Qed.

Theorem located_exit : forall E t r s pick us k,
  valid_arguments E us -> (forall args, depths_valid E (k args)) ->
  finite_replay E t r s (adaptive_order rv pick us k) ->
  (exists u e, argument_failure pick us k s u e /\ replay_refusal E t u e) \/
  (exists o, body_exit pick us k s o /\ concrete_exit E t r o).
Proof.
  intros * Valid Body Replay. pose proof (valid_steady E us Valid) as Good.
  destruct (proj1 Replay) as (d & o & Done).
  pose proof (proj2 Replay d o Done) as Exit.
  destruct (completion_requires_probe _ _ _ _ _ _ _ Done) as ([v args|v e| |] & Step).
  - right. exists o. split;[|assumption].
    rewrite (probe_continue _ _ _ _ _ _ Step) in Done.
    exact (locate_body_exit _ _ _ _ _ _ Good Body d v args Step Done).
  - left. exists v,e.
    pose proof (proj1 (probe_interrupted _ _ _ _ (Thrown v e)) Step) as Early.
    split;[exact (locate_argument_failure _ _ _ _ _ _ Good d Early)|].
    exact (probe_early_refusal _ _ _ _ _ _ _ Replay d v e Early).
  - exfalso. exact (proj1 (stopped_defined _ _ _ _ _ _ _ Replay d)
      (proj1 (probe_interrupted _ _ _ _ InvalidExecution) Step)).
  - exfalso. exact (proj2 (stopped_defined _ _ _ _ _ _ _ Replay d)
      (proj1 (probe_interrupted _ _ _ _ ForcedTermination) Step)).
Qed.

Theorem recorded_origin : forall id f i es E env M n d t r,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  valid_environment E env ->
  raw_row_source E f env i es d (State M n) = Some (Returned t r) ->
  let us := entry_roles E (kernel E) f env es in
  let s := NativeCxxOrderBridge.started us (State M n) in
  forall pick,
  (exists u e, argument_failure pick us (kernel E i) s u e /\
    memory u = memory t /\ only_allocation e /\ served E e) \/
  (exists o, body_exit pick us (kernel E i) s o /\ concrete_exit E t r o).
Proof.
  intros * Owner Fresh Input Good Src us s pick.
  pose proof (body_site_clean id f i es Owner (recorded_member _ _ _ _ _ _ Input)) as Clean.
  pose proof (arguments_valid E (scope_of f) env es Good Clean) as Valid.
  exact (located_exit E t r s pick us (kernel E i) Valid (kernel_valid E i)
    (recorded_adaptive _ _ _ _ _ _ _ _ _ _ _ Owner Fresh Input Good Src pick)).
Qed.

Theorem recorded_return_origin : forall id f i es E env M n d t r,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  valid_environment E env ->
  raw_row_source E f env i es d (State M n) = Some (Returned t r) ->
  let us := entry_roles E (kernel E) f env es in
  forall pick j u y, adaptive_call E f env i es pick j (State M n) = Some (Returned u y) ->
    y = r /\ memory u = memory t /\
    body_exit pick us (kernel E i) (NativeCxxOrderBridge.started us (State M n)) (Returned u r).
Proof.
  intros * Owner Fresh Input Good Src us pick j u y Return.
  destruct (adaptive_success _ _ _ _ _ _ _ _ _ _ _ Owner Fresh Input Good Src pick j u y Return) as [Heap ->].
  split;[reflexivity|]. split;[assumption|].
  pose proof (body_site_clean id f i es Owner (recorded_member _ _ _ _ _ _ Input)) as Clean.
  pose proof (arguments_valid E (scope_of f) env es Good Clean) as Valid.
  unfold adaptive_call,policy_call,NativeCxxOrderBridge.begun_run in Return.
  apply probe_success in Return as (v & args & Run & Step).
  exact (locate_body_exit _ _ _ _ _ _ (valid_steady E _ Valid) (kernel_valid E i) _ _ _ Run Step).
Qed.

Theorem recorded_granted_body : forall id f i es E env M n d t r,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  valid_environment E env ->
  raw_row_source E f env i es d (State M n) = Some (Returned t r) ->
  names_no_trial E -> forall ls, text_names E env ls ->
  let us := entry_roles E (kernel E) f env es in
  forall pick, grants_replay E f env ls i es pick (State M n) ->
  exists u, memory u = memory t /\
    body_exit pick us (kernel E i) (NativeCxxOrderBridge.started us (State M n)) (Returned u r).
Proof.
  intros * Owner Fresh Input Good Src Trials ls Names us pick Grant.
  destruct (proj1 (finite_unfailed _ _ _ _ _
    (replay_outcome E Trials id f i es env ls Owner (recorded_member _ _ _ _ _ _ Input) Names pick _ Grant)
    (recorded_adaptive _ _ _ _ _ _ _ _ _ _ _ Owner Fresh Input Good Src pick))) as (j & u & Return & Same).
  exists u. exact (proj2 (recorded_return_origin _ _ _ _ _ _ _ _ _ _ _ Owner Fresh Input Good Src pick j u r Return)).
Qed.

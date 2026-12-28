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
From CppL Require Import NativeKernelRunRequests NativeKernelSiteRequests.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.



(* Includes erased receivers, duplicate argument expressions and zero arguments.
   The raw operand observation and the recorded readiness test are retained. *)
Theorem recorded_replays : forall id f i es E env M n d t r,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  valid_environment E env ->
  raw_row_source E f env i es d (State M n) = Some (Returned t r) ->
  let us := entry_roles E (kernel E) f env es in
  replay_orders E t r (NativeCxxOrderBridge.started us (State M n)) us (kernel E i).
Proof.
  intros * Owner Fresh Input Good Src us order run Arr.
  exact (proj2 (finite_permutation _ _ _ _ _ _ _ _ _ _ _ Owner Fresh Input Good Src
    order (arrangement_permutation _ _ _ _ Arr)) run Arr).
Qed.

Theorem recorded_adaptive : forall id f i es E env M n d t r,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  valid_environment E env ->
  raw_row_source E f env i es d (State M n) = Some (Returned t r) ->
  forall pick, finite_replay E t r (State M n) (adaptive_call E f env i es pick).
Proof.
  intros * Owner Fresh Input Good Src.
  pose proof (body_site_clean id f i es Owner (recorded_member _ _ _ _ _ _ Input)) as Clean.
  set (us := entry_roles E (kernel E) f env es).
  exact (proj1 (replay_policies E t r (NativeCxxOrderBridge.started us (State M n)) us (kernel E i)
    (arguments_valid E (scope_of f) env es Good Clean) (kernel_valid E i))
    (recorded_replays _ _ _ _ _ _ _ _ _ _ _ Owner Fresh Input Good Src)).
Qed.

Theorem recorded_uniform : forall id f i es E env M n d t r,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  valid_environment E env ->
  raw_row_source E f env i es d (State M n) = Some (Returned t r) ->
  exists bound, forall pick, exists o, concrete_exit E t r o /\
    forall j, bound <= j -> adaptive_call E f env i es pick j (State M n) = Some o.
Proof.
  intros * Owner Fresh Input Good Src.
  pose proof (body_site_clean id f i es Owner (recorded_member _ _ _ _ _ _ Input)) as Clean.
  set (us := entry_roles E (kernel E) f env es).
  exact (replay_bound E t r (NativeCxxOrderBridge.started us (State M n)) us (kernel E i)
    (arguments_valid E (scope_of f) env es Good Clean) (kernel_valid E i)
    (recorded_replays _ _ _ _ _ _ _ _ _ _ _ Owner Fresh Input Good Src)).
Qed.

Theorem recorded_cutoffs : forall id f i es E env M n d t r,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  valid_environment E env ->
  raw_row_source E f env i es d (State M n) = Some (Returned t r) ->
  exists bound, forall pick, exists m o, m <= bound /\
    cutoff (adaptive_call E f env i es pick) (State M n) m o /\ concrete_exit E t r o.
Proof.
  intros * Owner Fresh Input Good Src.
  pose proof (body_site_clean id f i es Owner (recorded_member _ _ _ _ _ _ Input)) as Clean.
  destruct (recorded_uniform _ _ _ _ _ _ _ _ _ _ _ Owner Fresh Input Good Src) as [bound Uniform].
  exists bound. intro pick. destruct (Uniform pick) as (o & Exit & Done).
  pose proof (Done bound (le_n _)) as Hit.
  destruct (answer_cutoff E _ (adaptive_call_valid E f env i es pick Good Clean)
    _ _ _ Hit) as [m Cut].
  exists m,o. split;[|now split].
  exact (proj1 (proj1 (cutoff_result _ _ _ _ Cut bound o) Hit)).
Qed.

Theorem adaptive_defined : forall id f i es E env M n d t r,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  valid_environment E env ->
  raw_row_source E f env i es d (State M n) = Some (Returned t r) ->
  forall pick j, adaptive_call E f env i es pick j (State M n) <> Some Undefined /\
    adaptive_call E f env i es pick j (State M n) <> Some Terminated.
Proof.
  intros * Owner Fresh Input Good Src pick.
  exact (finite_defined _ _ _ _ _ (recorded_adaptive _ _ _ _ _ _ _ _ _ _ _ Owner Fresh Input Good Src pick)).
Qed.

Theorem adaptive_success : forall id f i es E env M n d t r,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  valid_environment E env ->
  raw_row_source E f env i es d (State M n) = Some (Returned t r) ->
  forall pick j u y, adaptive_call E f env i es pick j (State M n) = Some (Returned u y) ->
    memory u = memory t /\ y = r.
Proof.
  intros * Owner Fresh Input Good Src pick.
  exact (finite_return _ _ _ _ _ (recorded_adaptive _ _ _ _ _ _ _ _ _ _ _ Owner Fresh Input Good Src pick)).
Qed.

Theorem adaptive_refusal : forall id f i es E env M n d t r,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  valid_environment E env ->
  raw_row_source E f env i es d (State M n) = Some (Returned t r) ->
  forall pick j u e, adaptive_call E f env i es pick j (State M n) = Some (Raised u e) ->
    memory u = memory t /\ only_allocation e /\ served E e.
Proof.
  intros * Owner Fresh Input Good Src pick.
  exact (finite_refusal _ _ _ _ _ (recorded_adaptive _ _ _ _ _ _ _ _ _ _ _ Owner Fresh Input Good Src pick)).
Qed.

Theorem adaptive_agreement : forall id f i es E env M n d t r,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  valid_environment E env ->
  raw_row_source E f env i es d (State M n) = Some (Returned t r) ->
  forall p q j h u v x y,
  adaptive_call E f env i es p j (State M n) = Some (Returned u x) ->
  adaptive_call E f env i es q h (State M n) = Some (Returned v y) ->
  memory u = memory v /\ x = y.
Proof.
  intros * Owner Fresh Input Good Src p q.
  pose proof (recorded_adaptive _ _ _ _ _ _ _ _ _ _ _ Owner Fresh Input Good Src) as All.
  exact (finite_agreement _ _ _ _ _ _ (All p) (All q)).
Qed.

Theorem adaptive_uninterrupted : forall id f i es E env M n d t r,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  valid_environment E env ->
  raw_row_source E f env i es d (State M n) = Some (Returned t r) ->
  names_no_trial E -> forall ls, text_names E env ls ->
  exists bound, forall pick, grants_replay E f env ls i es pick (State M n) ->
    exists u, memory u = memory t /\
      forall j, bound <= j -> adaptive_call E f env i es pick j (State M n) = Some (Returned u r).
Proof.
  intros * Owner Fresh Input Good Src Trials ls Names.
  destruct (recorded_uniform _ _ _ _ _ _ _ _ _ _ _ Owner Fresh Input Good Src) as [bound Uniform].
  exists bound. intros pick Grant. destruct (Uniform pick) as (o & [Exit _] & Done).
  destruct Exit as [u Same|u e Same Fail].
  - exists u. now split.
  - exfalso. unfold only_allocation in Fail.
    rewrite (replay_outcome E Trials id f i es env ls Owner (recorded_member _ _ _ _ _ _ Input) Names pick _ Grant
      bound u e (Done bound (le_n _))) in Fail. discriminate Fail.
Qed.

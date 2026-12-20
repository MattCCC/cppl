From Stdlib Require Import List String Bool Arith ZArith Lia Sorting.Permutation.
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
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Independent evidence for the argument expressions also suffices.
   Their successful observations need not come from one common call,
   or from the heap where the predicted outcome is required. *)
Definition tested_children E f env es test :=
  unconditional E (kernel E) f env test \/
  (test = replayable f /\ all_witnessed (roles E (kernel E) f env es)).

Lemma test_reads : forall E f env es, tested_children E f env es simple_site.
Proof. intros. left. apply reads_unconditional. Qed.

Lemma test_probes : forall E f env es d s,
  tested_children E f env es (probe_gate E (kernel E) f env d s).
Proof. intros. left. apply probe_unconditional. Qed.

Lemma test_return : forall E f env i es, witnessed (row_source E f env i es) ->
  tested_children E f env es (replayable f).
Proof.
  intros * Run. right. split;[reflexivity|]. exact (children_witnessed E (kernel E) f env i es Run).
Qed.

Theorem tested_projection : forall E f env i es test pick fuel order run,
  tested_children E f env es test ->
  arranged rv (switched_arguments E (kernel E) f env test pick fuel es) order run ->
  exists m, outer_choice E f env i es m /\ interchangeable m (run (kernel E i)).
Proof.
  intros * Policy Plan.
  assert (Projected : exists src orig, arranged rv (roles E (kernel E) f env es) src orig /\
      same_slots src order /\ same_evaluation rv orig run).
  { destruct Policy as [Always|[-> Seen]].
    - exact (switch_projection E (kernel E) f env test pick fuel es Always order run Plan).
    - exact (replay_orders E (kernel E) f env pick fuel es Seen order run Plan). }
  destruct Projected as (src & orig & Valid & Pairs & Runs).
  exists (orig (kernel E i)). split;[right;now exists src,orig|].
  apply Runs. intros rs d s. reflexivity.
Qed.

Theorem tested_choice : forall E f env i es test pick fuel outer,
  tested_children E f env es test ->
  forall s, exists m, outer_choice E f env i es m /\
    forall d, m d s = switched_call E (kernel E) f env i es test pick fuel outer d s.
Proof.
  intros * Policy s. unfold switched_call.
  destruct (selected_run outer (switched_arguments E (kernel E) f env test pick fuel es)
    (kernel E i) s) as (order & run & Plan & AtDepth).
  destruct (tested_projection E f env i es test pick fuel order run Policy Plan)
    as (m & Choice & Equality).
  exists m. split;[exact Choice|]. intros d. rewrite AtDepth. exact (Equality d s).
Qed.

Lemma transfer_delivery : forall E M n p (m k : exec rv),
  (forall d, m d (State M n) = k d (State M n)) ->
  delivers E M n p m -> delivers E M n p k.
Proof.
  intros * Same (h & o & Cut & Post).
  exists h,o. split;[|exact Post]. intros d. rewrite <- Same. apply Cut.
Qed.

Definition nested_prediction E f env M n i es p :=
  forall test, tested_children E f env es test -> forall pick fuel outer,
    delivers E M n p (switched_call E (kernel E) f env i es test pick fuel outer).

Theorem checked_trees : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  below n M -> comparison_ready id f i es env M -> valid_environment E env ->
  exists p, nested_prediction E f env M n i es p.
Proof.
  intros * Owner Site Fresh Ready Good.
  destruct (orders_deliver id f i es E env M n Owner Site Fresh Ready Good) as [p Calls].
  exists p. intros test Policy pick fuel outer.
  destruct (tested_choice E f env i es test pick fuel outer Policy (State M n))
    as (m & Choice & Same).
  exact (transfer_delivery _ _ _ _ _ _ Same (Calls m Choice)).
Qed.

Theorem checked_permutations : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  below n M -> comparison_ready id f i es env M -> valid_environment E env ->
  exists p, forall test, tested_children E f env es test ->
  forall pick fuel order, let us := switched_arguments E (kernel E) f env test pick fuel es in
  Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run -> delivers E M n p (run (kernel E i)).
Proof.
  intros * Owner Site Fresh Ready Good.
  destruct (orders_deliver id f i es E env M n Owner Site Fresh Ready Good) as [p Calls].
  exists p. intros test Policy pick fuel order us Perm. split;[now apply every_order|].
  intros run Plan.
  destruct (tested_projection E f env i es test pick fuel order run Policy Plan)
    as (m & Choice & Same).
  exact (transfer_delivery _ _ _ _ _ _ (fun d => Same d (State M n)) (Calls m Choice)).
Qed.

Theorem nested_response : forall E f env M n i es p,
  nested_prediction E f env M n i es p -> always_allocates E ->
  forall test, tested_children E f env es test -> forall pick fuel outer,
    exists h t, cutoff (switched_call E (kernel E) f env i es test pick fuel outer)
      (State M n) h (response p t) /\ memory t = M /\ n <= next t.
Proof.
  intros * Predict Grant test Ready pick fuel outer.
  exact (grant_delivery _ _ _ _ _ Grant (Predict test Ready pick fuel outer)).
Qed.

Theorem mixed_trees_agree : forall E f env M n i es p,
  nested_prediction E f env M n i es p ->
  forall test test', tested_children E f env es test -> tested_children E f env es test' ->
  forall pick pick' fuel fuel' outer outer' d h o v,
    switched_call E (kernel E) f env i es test pick fuel outer d (State M n) = Some o ->
    switched_call E (kernel E) f env i es test' pick' fuel' outer' h (State M n) = Some v ->
    ~refusal o -> ~refusal v ->
    exists t u, o = response p t /\ v = response p u /\ memory t = memory u.
Proof.
  intros * Predict test test' A B pick pick' fuel fuel' outer outer' d h o v X Y.
  exact (deliveries_agree _ _ _ _ _ _ _ _ _ _
    (Predict test A pick fuel outer) (Predict test' B pick' fuel' outer') X Y).
Qed.

Theorem nested_all_sites : forall id f i es E env M n d t v,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  valid_environment E env -> row_source E f env i es d (State M n) = Some (Returned t v) ->
  forall test, tested_children E f env es test -> forall pick fuel outer,
    finite_replay E t v (State M n) (switched_call E (kernel E) f env i es test pick fuel outer).
Proof.
  intros * Owner Fresh Input Good Source test Policy pick fuel outer.
  destruct (tested_choice E f env i es test pick fuel outer Policy (State M n))
    as (m & Choice & Same).
  exact (transfer_finite _ _ _ _ _ _ Same
    (finite_direct id f i es E env M n d t v Owner Fresh Input Good Source m Choice)).
Qed.

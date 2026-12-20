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
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition tree_run E f env i es pick fuel outer :=
  selected outer (replay_arguments E (kernel E) f env pick fuel es) (kernel E i).

Lemma witnessed_end : forall (m : exec rv) s t v, ends m s (Returned t v) -> witnessed m.
Proof. intros * [h Run]. exists h,s,t,v. exact (Run h (le_n h)). Qed.

Theorem corresponding_run : forall E f env i es pick fuel order run,
  witnessed (row_source E f env i es) ->
  arranged rv (replay_arguments E (kernel E) f env pick fuel es) order run ->
  exists m, outer_choice E f env i es m /\ interchangeable m (run (kernel E i)).
Proof.
  intros * Seen Plan.
  destruct (replay_order_witness E (kernel E) f env i es pick fuel Seen order run Plan)
    as (src & orig & Schedule & Slots & Same).
  exists (orig (kernel E i)). split;[right;now exists src,orig|exact Same].
Qed.

Theorem corresponding_choice : forall E f env i es pick fuel outer,
  witnessed (row_source E f env i es) ->
  forall s, exists m, outer_choice E f env i es m /\
    forall d, m d s = tree_run E f env i es pick fuel outer d s.
Proof.
  intros * Seen s. unfold tree_run.
  destruct (selected_run outer (replay_arguments E (kernel E) f env pick fuel es) (kernel E i) s)
    as (order & run & Plan & AtDepth).
  destruct (corresponding_run E f env i es pick fuel order run Seen Plan) as (m & Choice & Equal).
  exists m. split;[exact Choice|]. intros d. rewrite AtDepth. exact (Equal d s).
Qed.

Lemma transfer_replay : forall s t v (m k : exec rv), (forall d, m d s = k d s) ->
  replayed t v s m -> replayed t v s k.
Proof.
  intros * Same [o [[h Run] Good]]. exists o. split;[|exact Good].
  exists h. intros d Ge. rewrite <- Same. now apply Run.
Qed.

Lemma transfer_finite : forall E s t v (m k : exec rv), (forall d, m d s = k d s) ->
  finite_replay E t v s m -> finite_replay E t v s k.
Proof.
  intros * Same [[h [o End]] All]. split.
  - exists h,o. now rewrite <- Same.
  - intros d a. rewrite <- Same. exact (All d a).
Qed.

Theorem permutation_replay : forall id f i es E env M n t v,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  ends (row_source E f env i es) (State M n) (Returned t v) ->
  forall pick fuel order, Permutation order (replay_arguments E (kernel E) f env pick fuel es) ->
    (exists run, arranged rv (replay_arguments E (kernel E) f env pick fuel es) order run) /\
    forall run, arranged rv (replay_arguments E (kernel E) f env pick fuel es) order run ->
    replayed t v (State M n) (run (kernel E i)).
Proof.
  intros * Owner Fresh Input Source pick fuel order Perm. split;[now apply every_order|].
  intros run Plan.
  destruct (corresponding_run E f env i es pick fuel order run (witnessed_end _ _ _ _ Source) Plan)
    as (m & Choice & Same).
  exact (transfer_replay _ _ _ _ _ (fun d => Same d (State M n))
    (site_replay id f i es E env M n Owner Fresh Input t v Source m Choice)).
Qed.

Theorem nested_replay : forall id f i es E env M n t v,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  ends (row_source E f env i es) (State M n) (Returned t v) ->
  forall pick fuel outer, replayed t v (State M n) (tree_run E f env i es pick fuel outer).
Proof.
  intros * Owner Fresh Input Source pick fuel outer.
  destruct (corresponding_choice E f env i es pick fuel outer (witnessed_end _ _ _ _ Source)
    (State M n)) as (m & Choice & Same).
  exact (transfer_replay _ _ _ _ _ Same
    (site_replay id f i es E env M n Owner Fresh Input t v Source m Choice)).
Qed.

Theorem nested_finite : forall id f i es E env M n d t v,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  valid_environment E env -> row_source E f env i es d (State M n) = Some (Returned t v) ->
  forall pick fuel outer, finite_replay E t v (State M n) (tree_run E f env i es pick fuel outer).
Proof.
  intros * Owner Fresh Input Good Source pick fuel outer.
  assert (Seen : witnessed (row_source E f env i es)) by now exists d,(State M n),t,v.
  destruct (corresponding_choice E f env i es pick fuel outer Seen (State M n)) as (m & Choice & Same).
  exact (transfer_finite _ _ _ _ _ _ Same
    (finite_direct id f i es E env M n d t v Owner Fresh Input Good Source m Choice)).
Qed.

Theorem replay_threshold : forall id f i es E env M n d t v,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  valid_environment E env -> row_source E f env i es d (State M n) = Some (Returned t v) ->
  forall pick fuel outer, exists j o,
    cutoff (tree_run E f env i es pick fuel outer) (State M n) j o /\ concrete_exit E t v o.
Proof.
  intros * Owner Fresh Input Good Source pick fuel outer.
  pose proof (body_site_clean id f i es Owner (recorded_member _ _ _ _ _ _ Input)) as Clean.
  assert (Seen : witnessed (row_source E f env i es)) by now exists d,(State M n),t,v.
  destruct (corresponding_choice E f env i es pick fuel outer Seen (State M n)) as (m & Choice & Same).
  destruct (replay_cutoff E m t v (State M n) (choice_valid E f env i es Good Clean m Choice)
    (finite_direct id f i es E env M n d t v Owner Fresh Input Good Source m Choice))
    as (j & o & Cut & Post).
  exists j,o. split;[|exact Post]. intros h. rewrite <- Same. apply Cut.
Qed.

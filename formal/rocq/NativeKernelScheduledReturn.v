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
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


(* The outer order is arbitrary. Descendants along chains of direct
   call arguments are independently chosen wherever tree_gate permits. *)
Definition inner_arguments E f env (pick : picker) fuel es :=
  attach_children f env
    (fun j => nested_eval E (kernel E) f env (tree_gate f) pick fuel [j]) 0 es.

Definition chosen_tree E f env i es pick fuel outer :=
  selected outer (inner_arguments E f env pick fuel es) (kernel E i).

Theorem inner_simulation : forall E f env pick fuel es,
  retains_actions (entry_roles E (kernel E) f env es) (inner_arguments E f env pick fuel es).
Proof.
  intros. apply children_retain. intros j e Member. apply nested_gate_return.
Qed.

Theorem inner_depth : forall E f env pick fuel es,
  valid_environment E env -> forallb clean_expr es = true ->
  available E (inner_arguments E f env pick fuel es).
Proof.
  intros * Good Size. apply arguments_available;[|exact Size].
  intros j e Member Clean. now apply nested_depth.
Qed.

Theorem chosen_depth : forall E f env i es pick fuel outer,
  valid_environment E env -> forallb clean_expr es = true ->
  depths_valid E (chosen_tree E f env i es pick fuel outer).
Proof. intros. apply chosen_available. now apply inner_depth. Qed.

Theorem inner_projection : forall E f env i es pick fuel order run,
  arranged rv (inner_arguments E f env pick fuel es) order run ->
  exists src original_run,
    arranged rv (entry_roles E (kernel E) f env es) src original_run /\
    retains_actions src order /\
    retains (original_run (kernel E i)) (run (kernel E i)).
Proof.
  intros * Plan.
  destruct (transport_arrangement _ _ _ _ Plan _ (inner_simulation E f env pick fuel es))
    as (src & orig & Source & Pairs & Runs).
  exists src,orig. split;[exact Source|].
  split;[exact Pairs|]. apply Runs. intros. apply retains_refl.
Qed.

Theorem chosen_projection : forall E f env i es pick fuel outer s,
  exists src original_run,
    arranged rv (entry_roles E (kernel E) f env es) src original_run /\
    forall d t r, original_run (kernel E i) d s = Some (Returned t r) ->
      chosen_tree E f env i es pick fuel outer d s = Some (Returned t r).
Proof.
  intros. unfold chosen_tree.
  destruct (selected_run outer (inner_arguments E f env pick fuel es) (kernel E i) s)
    as (order & run & Plan & AtDepth).
  destruct (inner_projection E f env i es pick fuel order run Plan)
    as (src & orig & Source & _ & Runs).
  exists src,orig. split;[exact Source|]. intros d t r Done.
  rewrite AtDepth. exact (Runs _ _ _ _ Done).
Qed.

Theorem inner_return : forall id f i es E env M n t v,
  In (id,f) kernel_functions -> below n M -> returning_ready id f i es env (State M n) ->
  ends (row_source E f env i es) (State M n) (Returned t v) ->
  forall pick fuel order run, arranged rv (inner_arguments E f env pick fuel es) order run ->
    ends (run (kernel E i)) (State M n) (Returned t v).
Proof.
  intros * Owner Fresh Ready Source pick fuel order run Plan.
  destruct (inner_projection E f env i es pick fuel order run Plan) as
    (src & orig & Outer & Pairs & Runs).
  pose proof (returning_order id f i es Owner E env M n t v Fresh Ready Source src
    (arrangement_permutation _ _ _ _ Outer)) as [_ Result].
  exact (retains_ends _ _ _ _ _ _ Runs (Result _ Outer)).
Qed.

Theorem inner_permutation : forall id f i es E env M n t v,
  In (id,f) kernel_functions -> below n M -> returning_ready id f i es env (State M n) ->
  ends (row_source E f env i es) (State M n) (Returned t v) ->
  forall pick fuel order, Permutation order (inner_arguments E f env pick fuel es) ->
    (exists run, arranged rv (inner_arguments E f env pick fuel es) order run) /\
    forall run, arranged rv (inner_arguments E f env pick fuel es) order run ->
      ends (run (kernel E i)) (State M n) (Returned t v).
Proof.
  intros * Owner Fresh Ready Source pick fuel order Perm.
  split;[now apply every_order|].
  exact (inner_return _ _ _ _ _ _ _ _ _ _ Owner Fresh Ready Source pick fuel order).
Qed.

Theorem chosen_return : forall id f i es E env M n t v,
  In (id,f) kernel_functions -> below n M -> returning_ready id f i es env (State M n) ->
  ends (row_source E f env i es) (State M n) (Returned t v) ->
  forall pick fuel outer, ends (chosen_tree E f env i es pick fuel outer) (State M n) (Returned t v).
Proof.
  intros * Owner Fresh Ready Source pick fuel outer.
  destruct (chosen_projection E f env i es pick fuel outer (State M n)) as (src & orig & Plan & Run).
  destruct (returning_order id f i es Owner E env M n t v Fresh Ready Source src
    (arrangement_permutation _ _ _ _ Plan)) as [_ All].
  destruct (All _ Plan) as [d Exit]. exists d. intros h Ge. exact (Run _ _ _ (Exit h Ge)).
Qed.

Theorem chosen_threshold : forall id f i es E env M n d t v,
  In (id,f) kernel_functions -> below n M -> returning_ready id f i es env (State M n) ->
  valid_environment E env -> row_source E f env i es d (State M n) = Some (Returned t v) ->
  forall pick fuel outer, exists j, cutoff (chosen_tree E f env i es pick fuel outer)
    (State M n) j (Returned t v).
Proof.
  intros * Owner Fresh Ready Good Source pick fuel outer.
  pose proof (body_site_clean id f i es Owner
    (recorded_member id f i es env (State M n) (or_introl Ready))) as Clean.
  pose proof (depth_result _ _ (source_valid E f env i es Good Clean) _ _ _ Source) as End.
  destruct (chosen_return _ _ _ _ _ _ _ _ _ _ Owner Fresh Ready End pick fuel outer) as [j Result].
  exact (answer_cutoff _ _ (chosen_depth E f env i es pick fuel outer Good Clean) _ _ _
    (Result j (le_n j))).
Qed.

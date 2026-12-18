(* The caller observes a normal return of the entire call. Trials may
   reject other evaluations. This direction needs only the actual
   interpreter return and the bound on live cells. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition completed_order f i es :=
  forall E env M n t v, below n M ->
    ends (eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
      (scope_of f) env (ECall (EFunction i) es)) (State M n) (Returned t v) ->
    let us := entry_roles E (kernel E) f env es in
    forall order, Permutation order us ->
      (exists run, arranged rv us order run) /\
      forall run, arranged rv us order run -> ends (run (kernel E i)) (State M n) (Returned t v).

Theorem fact_returns : forall f i es, In (i, es) (variable_sites f) -> completed_order f i es.
Proof.
  intros f i es Member E env M n t v Bound [d Start] us order Perm.
  split; [now apply every_order|].
  assert (Source : ends (in_turn false us (kernel E i)) (State M n) (Returned t v)).
  { exists d. intros j Le. apply (raw_return _ E us (passive_arguments _ _ _ _ _ _ _ _ _)).
    specialize (Start j Le). rewrite eval_function in Start. exact Start. }
  assert (Valid : Forall (fun u => ~invalid_operand u) us).
  { destruct Source as [j H]. exact (no_invalid _ _ _ _ (source_order rv us) _ _ _ _ _ (H j (le_n j))). }
  unfold variable_sites in Member. destruct (fields_of_class _ _) eqn:NoFields; [|contradiction].
  apply filter_In in Member as [_ Args].
  destruct (fact_timing E (scope_of f) env es M n NoFields Bound Args Valid) as [xs Times].
  intros run Plan. exact (timed_reorder rv M n us xs Times _ _ Source _ _ Plan).
Qed.

Definition completed_sites f := stable_sites f ++ variable_sites f.

Theorem completed_returns : forall f i es, In (i, es) (completed_sites f) -> completed_order f i es.
Proof.
  intros f i es Member. apply in_app_iff in Member as [Stable|Fact]; [|now apply fact_returns].
  intros E env M n t v _ [d Start] us order Perm.
  split; [now apply every_order|]. intros run Plan.
  exists d. intros j Le. exact (proj2 (stable_returns f i es Stable E (kernel E) env j _ _ _
    (Start j Le) order Perm) run Plan).
Qed.

Theorem completed_partition : Permutation direct_calls
    (sites_in completed_sites ++ sites_in compound_calls).
Proof.
  eapply Permutation_trans; [apply classified_program|].
  rewrite app_assoc. apply Permutation_app_tail.
  unfold sites_in, completed_sites. generalize kernel_functions.
  intros funcs. induction funcs as [|[i f] fs IH]; [constructor|].
  cbn [flat_map snd]. rewrite <- !app_assoc. apply Permutation_app_head.
  eapply Permutation_trans; [apply Permutation_app_swap_app|].
  now apply Permutation_app_head.
Qed.

Example completed_count :
  (length direct_calls, length (sites_in completed_sites), length (sites_in compound_calls)) =
    (950, 692, 258).
Proof. vm_compute. reflexivity. Qed.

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
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeCxxOrderBridge.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition completed_order f i es :=
  forall E env M n t v, below n M ->
    ends (call_with_modes kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
      (scope_of f) env None i es) (State M n) (Returned t v) ->
    let us := entry_roles E (kernel E) f env es in
    forall order, Permutation order us ->
      (exists run, arranged rv us order run) /\
      forall run, arranged rv us order run ->
        ends (run (kernel E i)) (if free false us then begun us (State M n) else State M n) (Returned t v).

(* Operands of fixed cost: every order ends as one order does, from any later counter. *)
Lemma timed_any : forall M n us xs, Forall2 (timed_operand M n) us xs ->
  forall m (k : list rv -> exec rv) o order0 run0, n <= m -> arranged rv us order0 run0 ->
  ends (run0 k) (State M m) o -> forall order run, arranged rv us order run -> ends (run k) (State M m) o.
Proof.
  intros M n us xs Timed m k o order0 run0 Le Plan0 [d1 Original] order run Plan.
  destruct (timed_evaluation rv _ _ _ Plan0 M n xs Timed m k Le) as [d2 Source].
  destruct (timed_evaluation rv _ _ _ Plan M n xs Timed m k Le) as [d3 Ordered].
  exists (d1 + d2 + d3). intros d Size. rewrite Ordered, <- Source by lia. apply Original. lia.
Qed.

Theorem fact_returns : forall f i es, In (i, es) (variable_sites f) -> completed_order f i es.
Proof.
  intros f i es Member E env M n t v Bound [d Start] us order Perm.
  split; [now apply every_order|].
  unfold variable_sites in Member. destruct (fields_of_class _ _) eqn:NoFields; [|contradiction].
  apply filter_In in Member as [_ Args].
  destruct (free false us) eqn:F.
  - destruct (operands_arranged rv E us (kernel E i) (State M n) (proj1 (free_unspent us) F))
      as (order0 & run0 & Plan0 & Same).
    assert (Source : ends (run0 (kernel E i)) (begun us (State M n)) (Returned t v)).
    { exists d. intros j Le. rewrite <- Same. specialize (Start j Le). unfold call_with_modes in Start. cbn [argument_units] in Start. exact Start. }
    assert (Valid : Forall (fun u => ~invalid_operand u) us).
    { destruct Source as [j H]. exact (no_invalid _ _ _ _ Plan0 _ _ _ _ _ (H j (le_n j))). }
    destruct (fact_timing E (scope_of f) env es M n NoFields Bound Args Valid) as [xs Times].
    intros run Plan. unfold begun in *. destruct (interfere us); cbn [memory next] in *.
    + exact (timed_any M n us xs Times (S n) _ _ _ _ (le_S _ _ (le_n n)) Plan0 Source _ _ Plan).
    + exact (timed_any M n us xs Times n _ _ _ _ (le_n n) Plan0 Source _ _ Plan).
  - assert (Source : ends (in_turn false us (kernel E i)) (State M n) (Returned t v)).
    { exists d. intros j Le. specialize (Start j Le). unfold call_with_modes in Start. cbn [argument_units] in Start.
      pose proof (raw_return _ E us (passive_arguments _ _ _ _ _ _ _ _ _) _ _ _ _ _ Start) as R.
      rewrite F in R. exact R. }
    assert (Valid : Forall (fun u => ~invalid_operand u) us).
    { destruct Source as [j H]. exact (no_invalid _ _ _ _ (source_order rv us) _ _ _ _ _ (H j (le_n j))). }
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
    (965, 704, 261).
Proof. vm_compute. reflexivity. Qed.

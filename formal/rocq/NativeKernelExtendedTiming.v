From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeCxxOrderBridge.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Adding timed subexpressions to the grammar is local. For each
   matched argument the same result and counter delta must hold from
   every later counter. The callee itself need not be a read. *)
Definition extended_facts (test : expr -> bool) es :=
  forallb (fun e => test e || (bare e || variable_argument e)) es.

Definition timed_cases test E sc env M n :=
  forall e, test e = true -> exists x,
    timed_operand M n (fact_arg E sc env e) x.

Theorem extended_timing : forall test E sc env es M n,
  timed_cases test E sc env M n ->
  fields_of_class kernel_names (sc_class sc) = [] -> below n M ->
  extended_facts test es = true ->
  let us := fact_args E sc env es in
  Forall (fun u => ~invalid_operand u) us ->
  exists xs, Forall2 (timed_operand M n) us xs.
Proof.
  intros test E sc env es M n Cases Empty Bound. unfold extended_facts, fact_args, call_roles.
  induction es as [|e es IH]; intros Test.
  - intros. exists []. constructor.
  - apply Bool.andb_true_iff in Test as [One Rest]. specialize (IH Rest).
    cbn [roles_in]. destruct (drops_self env e); [exact IH|].
    intros Good. apply Forall_cons_iff in Good as [Valid Tail].
    destruct (IH Tail) as [xs Times].
    apply Bool.orb_true_iff in One as [Extra|One].
    { destruct (Cases e Extra) as [x T]. exists (x :: xs). now constructor. }
    apply Bool.orb_true_iff in One as [Bare|Var].
    + destruct (bare_argument E (kernel E) sc env e Bare Empty) as [_ [_ [[r Fixed]|Invalid]]].
      * exists ((r,0) :: xs). constructor; [|exact Times].
        intros m _. cbn [snd fst]. rewrite Nat.add_0_r. exists 0. intros. apply Fixed.
      * contradiction.
    + destruct (variable_form _ Var) as [i [z [-> Index]]].
      exists ((index_value z,2) :: xs). constructor; [now apply timed_variable|exact Times].
Qed.

Theorem extended_return : forall test f i es E env M n t v,
  timed_cases test E (scope_of f) env M n ->
  fields_of_class kernel_names (fn_class f) = [] -> below n M ->
  extended_facts test es = true ->
  ends (call_with_modes kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
      (scope_of f) env None i es) (State M n) (Returned t v) ->
  let us := entry_roles E (kernel E) f env es in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run ->
      ends (run (kernel E i)) (if free false us then begun us (State M n) else State M n) (Returned t v).
Proof.
  intros test f i es E env M n t v Cases NoFields Bound Args [d Start] us order Perm.
  split; [now apply every_order|].
  destruct (free false us) eqn:F.
  - destruct (operands_arranged rv E us (kernel E i) (State M n) (proj1 (free_unspent us) F))
      as (order0 & run0 & Plan0 & Same).
    assert (Source : ends (run0 (kernel E i)) (begun us (State M n)) (Returned t v)).
    { exists d. intros j Le. rewrite <- Same. specialize (Start j Le). unfold call_with_modes in Start. cbn [argument_units] in Start. exact Start. }
    assert (Valid : Forall (fun u => ~invalid_operand u) us).
    { destruct Source as [j H]. exact (no_invalid _ _ _ _ Plan0 _ _ _ _ _ (H j (le_n j))). }
    destruct (extended_timing test E (scope_of f) env es M n Cases NoFields Bound Args Valid) as [xs Times].
    intros run Plan. unfold begun in *. destruct (interfere us); cbn [memory next] in *.
    + exact (timed_any M n us xs Times (S n) _ _ _ _ (le_S _ _ (le_n n)) Plan0 Source _ _ Plan).
    + exact (timed_any M n us xs Times n _ _ _ _ (le_n n) Plan0 Source _ _ Plan).
  - assert (Source : ends (in_turn false us (kernel E i)) (State M n) (Returned t v)).
    { exists d. intros j Le. specialize (Start j Le). unfold call_with_modes in Start. cbn [argument_units] in Start.
      pose proof (raw_return _ E us (passive_arguments _ _ _ _ _ _ _ _ _) _ _ _ _ _ Start) as R.
      rewrite F in R. exact R. }
    assert (Valid : Forall (fun u => ~invalid_operand u) us).
    { destruct Source as [j H]. exact (no_invalid _ _ _ _ (source_order rv us) _ _ _ _ _ (H j (le_n j))). }
    destruct (extended_timing test E (scope_of f) env es M n Cases NoFields Bound Args Valid) as [xs Times].
    intros run Plan. exact (timed_reorder rv M n us xs Times _ _ Source _ _ Plan).
Qed.

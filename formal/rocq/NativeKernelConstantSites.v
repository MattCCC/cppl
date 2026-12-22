From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeCxxOrderBridge.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition helpers := [PosZero;NegZero;UnitFloat;Precision].

Definition is_constant e :=
  match e with
  | ECall (EFunction i) [EId name []] =>
    String.eqb name "f" && existsb (fun c => Pos.eqb i (constant_id c)) helpers
  | _ => false end.

Lemma constant_exact : forall e,
  is_constant e = true <-> exists c, e = constant_expr c.
Proof.
  intros e. split.
  - intros H. destruct e; try discriminate. destruct e; try discriminate.
    destruct l as [|a tail]; try discriminate.
    destruct a; try discriminate. destruct l; try discriminate.
    destruct tail; try discriminate.
    apply andb_true_iff in H as [Name Found]. apply String.eqb_eq in Name.
    apply existsb_exists in Found as [c [_ Eq]]. apply Pos.eqb_eq in Eq.
    subst. now exists c.
  - intros [[] ->]; reflexivity.
Qed.

Lemma constant_cases : forall E sc env M n p F, below n M -> fmt_read env M p F ->
  timed_cases is_constant E sc env M n.
Proof.
  intros E sc env M n p F B R e Test.
  apply constant_exact in Test as [c ->]. eexists. exact (timed_constant E sc env M n p F c B R).
Qed.

Definition constant_site f (p : site) :=
  match fields_of_class kernel_names (fn_class f) with
  | [] => extended_facts is_constant (snd p)
  | _ => false
  end.

Definition constant_sites id f := filter (constant_site f) (after_move_calls id f).
Definition after_constant id f :=
  filter (fun p => negb (constant_site f p)) (after_move_calls id f).

Theorem constant_return : forall id f i es, In (i,es) (constant_sites id f) ->
  forall E env M n t v p F, below n M -> fmt_read env M p F ->
  ends (eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
    (scope_of f) env (ECall (EFunction i) es)) (State M n) (Returned t v) ->
  let us := entry_roles E (kernel E) f env es in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run ->
      ends (run (kernel E i)) (if free false us then begun us (State M n) else State M n) (Returned t v).
Proof.
  intros id f i es Site E env M n t v p F B R.
  apply filter_In in Site as [_ Test]. unfold constant_site in Test.
  destruct (fields_of_class _ _) eqn:No; [|discriminate].
  exact (extended_return is_constant f i es E env M n t v
    (constant_cases E _ env M n p F B R) No B Test).
Qed.

Theorem constant_site_counts :
  (length (by_function constant_sites), length (by_function after_constant)) = (19,148).
Proof. vm_compute. reflexivity. Qed.

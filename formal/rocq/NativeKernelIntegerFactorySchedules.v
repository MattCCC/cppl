From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma no_zero_args : forall (a b : expr -> option integer_part) test es,
  (forall e, test e = false -> a e = b e) -> existsb test es = false ->
  scan_args a es = scan_args b es.
Proof.
  intros a b test es Each. induction es as [|e es IH]; [reflexivity|].
  intros Check. apply orb_false_iff in Check as [First Rest].
  cbn [scan_args]. now rewrite (Each e First),(IH Rest).
Qed.

Lemma no_zero_scan : forall d sc w s e, reads_zero d sc e = false ->
  scan_call (guarded_atom false sc) (int_build w s) d e = int_scan sc w s d e.
Proof.
  assert (Gate : forall d sc e, reads_zero d sc e = false ->
      guarded_atom false sc e = integer_atom sc e).
  { intros d sc e H. unfold guarded_atom,need_zero.
    destruct d; cbn [reads_zero] in H; destruct (integer_atom sc e) as [v|];
      try reflexivity; destruct v; try discriminate; reflexivity. }
  induction d as [|d IH]; intros sc w s e Check; unfold int_scan;
    cbn [scan_call]; rewrite (Gate _ _ _ Check); try reflexivity.
  cbn [reads_zero] in Check. destruct (integer_atom sc e); [reflexivity|].
  destruct e; try reflexivity. destruct e; try reflexivity.
  unfold int_scan in IH.
  rewrite (no_zero_args _ _ _ l (IH sc w s) Check). reflexivity.
Qed.

Lemma allow_all_atoms : forall sc, guarded_atom true sc = integer_atom sc.
Proof. reflexivity. Qed.

Theorem guarded_site : forall id f i es, In (i,es) (integer_sites id f) ->
  forall w s, exists a,
  scan_call (guarded_atom (needs_local f (i,es)) (scope_of f))
    (int_build w s) 17 (ECall (EFunction i) es) = Some a.
Proof.
  intros * Site w s. destruct (integer_site_all_widths _ _ _ _ Site w s) as [a Scan].
  exists a. destruct (needs_local f (i,es)) eqn:Needs.
  - rewrite allow_all_atoms. exact Scan.
  - rewrite no_zero_scan; [exact Scan|exact Needs].
Qed.

Definition int_run E f env i es route :=
  run_builder (guarded_atom (needs_local f (i,es)) (scope_of f)) E (scope_of f) env
    17 (indexed_strategy route) [] (ECall (EFunction i) es).

Theorem int_schedules : forall id f i es E env M n p q w s,
  In (i,es) (integer_sites id f) -> below n M -> int_type_frame env M p w s ->
  primitive_clear env -> (needs_local f (i,es) = true -> zero_at env M q w s) ->
  exists a, int_fits a /\ forall route j, n <= j ->
    pure (row_source E f env i es) M j (eq (int_result w s p q a)) only_allocation /\
    pure (int_run E f env i es route) M j (eq (int_result w s p q a)) only_allocation.
Proof.
  intros * Site B Frame Clear Local.
  destruct (guarded_site _ _ _ _ Site w s) as [a Check].
  pose proof (guarded_atom_valid E (scope_of f) env M n p q w s
    (needs_local f (i,es)) B Frame Clear Local) as Atom.
  pose proof (live_build E env M n p q w s B Frame) as Build.
  destruct (scan_call_sound _ _ _ _ _ _ _ _ _ Atom Build _ _ _ Check) as [[Fit _] Good].
  exists a. split; [exact Fit|]. intros route j Size.
  exact (source_and_schedule _ _ _ _ _ _ _ _ (Good _ [] (indexed_strategy_ok route)) j Size).
Qed.

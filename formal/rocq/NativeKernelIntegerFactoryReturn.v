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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* An integer factory call cannot yield the place of either local.
   This fact is independent of the order in which the operands run. *)
Definition integer_value a := exists v, forall w s p q, int_result w s p q a = RVal v.

Lemma numeric_by_value : forall w s i args a, numeric_step w s i args = Some a ->
  integer_value a.
Proof.
  intros * H. unfold numeric_step in H.
  repeat lazymatch type of H with
  | (if ?b then _ else _) = _ => destruct b; try discriminate
  | (match ?x with _ => _ end) = _ => destruct x; try discriminate
  end; injection H as <-; eexists; intros; reflexivity.
Qed.

Lemma int_build_value : forall w s i args a, int_build w s i args = Some a ->
  integer_value a.
Proof.
  intros * H. unfold int_build in H. destruct (numeric_step _ _ _ _) eqn:Step.
  - injection H as <-. exact (numeric_by_value _ _ _ _ _ Step).
  - apply infer_proposition_exact in H. destruct H; eexists; intros; reflexivity.
Qed.

Lemma integer_call_leaf : forall allow sc i es a,
  guarded_atom allow sc (ECall (EFunction i) es) = Some a -> integer_value a.
Proof.
  intros * H. unfold guarded_atom in H. destruct (_ && _); [discriminate|].
  unfold integer_atom in H. destruct (variable_argument _) eqn:V; [|discriminate].
  apply variable_form in V as [k [z [Eq Valid]]]. injection Eq as -> ->.
  injection H as <-. eexists. intros. reflexivity.
Qed.

Theorem guarded_value : forall allow sc w s d i es a,
  scan_call (guarded_atom allow sc) (int_build w s) d (ECall (EFunction i) es) = Some a ->
  integer_value a.
Proof.
  intros * H. destruct d; cbn [scan_call] in H;
    destruct (guarded_atom _ _ _) eqn:Leaf;
    try discriminate; try (injection H as <-; exact (integer_call_leaf _ _ _ _ _ Leaf)).
  destruct (scan_args _ _); [exact (int_build_value _ _ _ _ _ H)|discriminate].
Qed.

Theorem int_locals_value : forall id f i es E M n w s,
  In (i,es) (integer_sites id f) -> below n M -> fits_width w ->
  exists v, forall route,
    pure (with_int_locals w s (fun env => row_source E f env i es)) M n (eq (RVal v)) only_allocation /\
    pure (with_int_locals w s (fun env => int_run E f env i es route)) M n (eq (RVal v)) only_allocation.
Proof.
  intros * Site B W. destruct (int_locals_ready M n w s B W) as [Fresh [TypeAt Zero]].
  destruct (guarded_site _ _ _ _ Site w s) as [a Scan].
  destruct (guarded_value _ _ _ _ _ _ _ _ Scan) as [v Value].
  pose proof (guarded_atom_valid E (scope_of f) _ _ _ _ _ _ _
    (needs_local f (i,es)) Fresh TypeAt (int_locals_clear _ _) (fun _ => Zero)) as Atom.
  pose proof (live_build E _ _ _ _ (at_cell (S n)) _ _ Fresh TypeAt) as Build.
  destruct (scan_call_sound _ _ _ _ _ _ _ _ _ Atom Build _ _ _ Scan) as [_ Good].
  exists v. intros route. rewrite <- (Value w s (at_cell n) (at_cell (S n))).
  destruct (source_and_schedule _ _ _ _ _ _ _ _ (Good _ [] (indexed_strategy_ok route)) _ (le_n _))
    as [A D]. split; apply close_int_locals; assumption.
Qed.

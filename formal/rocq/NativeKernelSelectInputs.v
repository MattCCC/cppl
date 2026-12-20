From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeTypeAdmission NativeKernelSelectConstructor NativeKernelFieldInitializers NativeKernelMotiveOrders NativeKernelIntegerMethod IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelConditionGoals NativeKernelConditionChildren NativeKernelConditionFields NativeKernelRemainingChecks NativeKernelPairPartition NativeKernelIndependentPair NativeKernelPairedResults NativeKernelConnectiveOrders NativeKernelTraversalEquality NativeKernelTraversalChoices NativeKernelPairedTraversal NativeKernelUnchangedArguments NativeKernelTraversalReads NativeKernelCheckedPair NativeKernelCheckedOperands NativeKernelConnectiveConstructors NativeKernelConnectiveSites NativeKernelQuantifiedPublication NativeKernelQuantifiedRefinement NativeKernelIndependentQuantifiers NativeKernelNestedLast NativeKernelQuantifiedSafety NativeKernelQuantifiedConstruction NativeKernelQuantifiedOverflow NativeKernelQuantifiedConstructors NativeKernelQuantifiedMap NativeKernelCheckedChain NativeKernelQuantifiedInvocation NativeKernelQuantifiedExits NativeKernelQuantifiedPartition NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition select_scope sc :=
  match fields_of_class kernel_names (sc_class sc), enumerator kernel_names sc "PrimOp::Select" with
  | [], Some (VEnum t z) => Pos.eqb t E_PrimOp && Z.eqb z 8
  | _, _ => false end.

Lemma check_select_scope : forallb (fun fn =>
    negb (Pos.eqb (fst fn) recursive_id) || select_scope (scope_of (snd fn))) kernel_functions = true.
Proof. vm_compute. reflexivity. Qed.

Theorem last_check_scope : forall id f entry, In (id,f) kernel_functions ->
  In entry (last_checks id f) -> select_scope (scope_of f) = true.
Proof.
  intros * Owner Site. unfold last_checks in Site.
  destruct (Pos.eqb id recursive_id) eqn:Here; [|contradiction].
  pose proof (proj1 (forallb_forall _ _) check_select_scope (id,f) Owner) as Test.
  cbn [fst snd] in Test. now rewrite Here in Test.
Qed.

Lemma select_enum : forall E sc env M,
  select_scope sc = true -> assoc "PrimOp::Select" env = None ->
  named_argument E sc env M (EId "PrimOp::Select" []) (RVal (VEnum E_PrimOp 8)).
Proof.
  intros * Scope Plain. split;[cbn [drops_self];now rewrite Plain|].
  intros d n. unfold fact_arg,argument_role. cbn [operand_of act]. rewrite eval_name.
  unfold variable_named. rewrite Plain. unfold select_scope in Scope.
  destruct (fields_of_class kernel_names (sc_class sc)) as [|field fs];[|discriminate].
  destruct (enumerator kernel_names sc "PrimOp::Select") as [v|];[|discriminate].
  destruct v; try discriminate. apply andb_true_iff in Scope as [Op N].
  apply Pos.eqb_eq in Op. apply Z.eqb_eq in N. subst. reflexivity.
Qed.

Definition select_frame env M w s c t f :=
  assoc "PrimOp::Select" env = None /\ exists obj, condition_pointer env M obj /\
    fetch M (member obj F_type) = Some (enc_type (RawInt w s)) /\
    fetch M (member obj F_condition) = Some (enc_term c) /\
    fetch M (member obj F_when_true) = Some (enc_term t) /\
    fetch M (member obj F_when_false) = Some (enc_term f) /\
    fits_type (RawInt w s) /\ fits_term c /\ fits_term t /\ fits_term f.

Definition select_elements := [branch_member "condition";branch_member "when_true";branch_member "when_false"].

Lemma select_copies : forall E sc env M w s c t f, select_frame env M w s c t f ->
  Forall2 (copied_field E sc env M) select_elements [enc_term c;enc_term t;enc_term f].
Proof.
  intros * (_ & obj & Ptr & _ & C & T & F & _ & FC & FT & FF).
  constructor; [exact (copied_term_field E sc env M obj "condition" F_condition c Ptr eq_refl eq_refl C FC)|].
  constructor; [exact (copied_term_field E sc env M obj "when_true" F_when_true t Ptr eq_refl eq_refl T FT)|].
  constructor; [exact (copied_term_field E sc env M obj "when_false" F_when_false f Ptr eq_refl eq_refl F FF)|constructor].
Qed.

Lemma select_type : forall E sc env M w s c t f n,
  select_frame env M w s c t f -> below n M ->
  argument_contract M n only_allocation (fact_arg E sc env (int_type_method (branch_member "type")))
    (refers M (enc_int w s)).
Proof.
  intros * (_ & obj & (a & Name & Ptr) & Get & _) B.
  exact (int_method_read E sc env M _ _ w s n
    (named_arrow_cell E sc env M "branch" "type" F_type a obj ltac:(discriminate)
      eq_refl eq_refl Name Ptr) Get B).
Qed.

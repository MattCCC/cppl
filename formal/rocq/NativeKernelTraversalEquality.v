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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelTraversalChoices NativeKernelPairedTraversal NativeKernelUnchangedArguments NativeKernelTraversalReads NativeKernelCheckedPair NativeKernelCheckedOperands NativeKernelConnectiveConstructors NativeKernelConnectiveSites NativeKernelQuantifiedPublication NativeKernelQuantifiedRefinement NativeKernelIndependentQuantifiers NativeKernelNestedLast NativeKernelQuantifiedSafety NativeKernelQuantifiedConstruction NativeKernelQuantifiedOverflow NativeKernelQuantifiedConstructors NativeKernelQuantifiedMap NativeKernelCheckedChain NativeKernelQuantifiedInvocation NativeKernelQuantifiedExits NativeKernelQuantifiedPartition NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition equality_frame env M p T x y :=
  cell_named env "equality" p /\ fetch M (member p F_type) = Some (enc_ty T) /\
  fetch M (member p F_lhs) = Some (enc_of_term x) /\
  fetch M (member p F_rhs) = Some (enc_of_term y) /\
  ty_fits T /\ term_fits x /\ term_fits y.

Lemma equality_checked : forall E sc env M k b z i g name key p x n u,
  walk_scope env M k b z i g -> cell_named env "equality" p ->
  intern kernel_names name = Some key -> member_of name (reference_fields kernel_tables) = false ->
  fetch M (member p key) = Some (enc_of_term x) -> term_fits x -> below n M ->
  term_child E sc env k name u ->
  checked_operand M n u (g i x) enc_of_term term_fits.
Proof.
  intros * Scope Name Key Ref Get Fit B Child.
  pose proof (equality_field_read E sc env M p name key Name Key Ref) as Field.
  eapply chosen_operand;[exact Child|]. intros j Le.
  exact (walk_term_orders E sc env M k b z i g _ x _ j Scope Field Get Fit (below_later _ _ _ B Le)).
Qed.

Definition equality_arguments E sc env u v := [fact_arg E sc env (eq_field "type");u;v].

Theorem equality_choices : forall E sc env M k b z i g p T x y n u v,
  walk_scope env M k b z i g -> equality_frame env M p T x y -> below n M ->
  term_child E sc env k "lhs" u -> term_child E sc env k "rhs" v ->
  ordered_checked E M n equal_id (equality_arguments E sc env u v)
    (checked_pwalk index_bound g i (PEq T x y)) enc_of_prop prop_fits.
Proof.
  intros * Scope (Name & Get & Left & Right & Ty & A & D) B L R.
  destruct (equality_field_read E sc env M p "type" F_type Name eq_refl eq_refl) as [_ [_ Read]].
  apply (equality_pair E M n (member p F_type) T _ u v (g i x) (g i y));
    [exact B|exact Get|exact Ty| | | |].
  - intros j Le. exact (Read j).
  - exact (equality_checked E sc env M k b z i g "lhs" F_lhs p x n u Scope Name
      eq_refl eq_refl Left A B L).
  - exact (equality_checked E sc env M k b z i g "rhs" F_rhs p y n v Scope Name
      eq_refl eq_refl Right D B R).
  - cbn [all_spent]. now rewrite (term_unspent _ _ _ _ _ _ L),(term_unspent _ _ _ _ _ _ R).
Qed.

Theorem equality_orders : forall E sc env M k b z i g p T x y n,
  walk_scope env M k b z i g -> equality_frame env M p T x y -> below n M ->
  ordered_checked E M n equal_id (fact_args E sc env (equal_args k))
    (checked_pwalk index_bound g i (PEq T x y)) enc_of_prop prop_fits.
Proof.
  intros * Scope Frame B.
  exact (equality_choices E sc env M k b z i g p T x y n _ _ Scope Frame B
    (ChildSource _ _ _ _ _) (ChildSource _ _ _ _ _)).
Qed.

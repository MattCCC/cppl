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


Definition connective_frame env M c obj P Q :=
  (exists a, cell_named env (connect_name c) a /\ fetch M a = Some (VPtr (Some obj))) /\
  fetch M (member obj (branch_symbol c false)) = Some (box (enc_of_prop P)) /\
  fetch M (member obj (branch_symbol c true)) = Some (box (enc_of_prop Q)) /\
  prop_fits P /\ prop_fits Q.

Lemma branch_checked : forall E sc env M k b z i g c obj rhs P n u,
  walk_scope env M k b z i g ->
  (exists a, cell_named env (connect_name c) a /\ fetch M a = Some (VPtr (Some obj))) ->
  fetch M (member obj (branch_symbol c rhs)) = Some (box (enc_of_prop P)) ->
  prop_fits P -> below n M -> branch_child E sc env k c rhs u ->
  checked_operand M n u (checked_pwalk index_bound g i P) enc_of_prop prop_fits.
Proof.
  intros * Scope [a [Name Ptr]] Get Fit B Child.
  destruct (branch_field_read E sc env M c rhs a obj P Name Ptr Get) as (p & Fetch & _ & Field).
  eapply chosen_operand;[exact Child|]. intros j Le.
  exact (walk_prop_orders E sc env M k b z i g p P _ j Scope Field Fetch Fit (below_later _ _ _ B Le)).
Qed.

Lemma connective_walk : forall m g i c P Q,
  checked_pwalk m g i (connect_prop c P Q) =
    lift2 (connect_prop c) (checked_pwalk m g i P) (checked_pwalk m g i Q).
Proof. intros. destruct c; reflexivity. Qed.

Theorem connective_choices : forall E sc env M k b z i g c obj P Q n u v,
  walk_scope env M k b z i g -> connective_frame env M c obj P Q -> below n M ->
  branch_child E sc env k c false u -> branch_child E sc env k c true v ->
  ordered_checked E M n (connect_id c) [u;v]
    (checked_pwalk index_bound g i (connect_prop c P Q)) enc_of_prop prop_fits.
Proof.
  intros * Scope [Name [Left [Right [A D]]]] B L R.
  rewrite connective_walk. apply connective_pair; [exact B| | |].
  - exact (branch_checked E sc env M k b z i g c obj false P n u Scope Name Left A B L).
  - exact (branch_checked E sc env M k b z i g c obj true Q n v Scope Name Right D B R).
  - cbn [all_spent]. now rewrite (branch_unspent _ _ _ _ _ _ _ L),(branch_unspent _ _ _ _ _ _ _ R).
Qed.

Theorem connective_orders : forall E sc env M k b z i g c obj P Q n,
  walk_scope env M k b z i g -> connective_frame env M c obj P Q -> below n M ->
  ordered_checked E M n (connect_id c) (fact_args E sc env (connect_args k c))
    (checked_pwalk index_bound g i (connect_prop c P Q)) enc_of_prop prop_fits.
Proof.
  intros * Scope Frame B.
  exact (connective_choices E sc env M k b z i g c obj P Q n _ _ Scope Frame B
    (ChildSource _ _ _ _ _) (ChildSource _ _ _ _ _)).
Qed.

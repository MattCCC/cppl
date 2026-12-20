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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelPairPartition NativeKernelIndependentPair NativeKernelPairedResults NativeKernelConnectiveOrders NativeKernelTraversalEquality NativeKernelTraversalChoices NativeKernelPairedTraversal NativeKernelUnchangedArguments NativeKernelTraversalReads NativeKernelCheckedPair NativeKernelCheckedOperands NativeKernelConnectiveConstructors NativeKernelConnectiveSites NativeKernelQuantifiedPublication NativeKernelQuantifiedRefinement NativeKernelIndependentQuantifiers NativeKernelNestedLast NativeKernelQuantifiedSafety NativeKernelQuantifiedConstruction NativeKernelQuantifiedOverflow NativeKernelQuantifiedConstructors NativeKernelQuantifiedMap NativeKernelCheckedChain NativeKernelQuantifiedInvocation NativeKernelQuantifiedExits NativeKernelQuantifiedPartition NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition last_checks id f := if Pos.eqb id recursive_id then after_pairs id f else [].
Definition after_checks id f := if Pos.eqb id recursive_id then [] else after_pairs id f.
Lemma separate_checks : forall id f, after_pairs id f = last_checks id f ++ after_checks id f.
Proof.
  intros id f. unfold last_checks,after_checks.
  destruct (Pos.eqb id recursive_id); [now rewrite app_nil_r|reflexivity].
Qed.
Theorem last_check_counts :
  (length (by_function last_checks),length (by_function after_checks)) = (4,43).
Proof. vm_compute. reflexivity. Qed.

Definition branch_member name := EArrow (EId "branch" []) name.
Definition int_type_method x := ECall (EMethod x false C_Type (header "Type::integer_type" 0)) [].
Definition select_id := in_term "Term::primitive" 0.
Definition select_args :=
  [EId "PrimOp::Select" [];int_type_method (branch_member "type");
   EList [branch_member "condition";branch_member "when_true";branch_member "when_false"]].
Definition predicate_id := proposition_function "predicate" 0.
Definition condition_args pos := [branch_member "condition";EBool pos].
Definition selected_name (pos : bool) := if pos then "when_true" else "when_false".
Definition specialize_args pos :=
  [EUn UDeref (branch_member "motive");branch_member (selected_name pos)].
Definition condition_goal pos := [ECall (EFunction predicate_id) (condition_args pos);
  ECall (EFunction (recursive_prop ReplaceBody)) (specialize_args pos)].
Definition motive_id := goal_function "induction_motive" 0.
Definition motive_args :=
  [int_type_method (EArrow (EId "quantified" []) "binder");body_expr UniversalBody].

Theorem last_checks_exact : by_function last_checks =
  [(select_id,select_args);(connect_id ImplicationCall,condition_goal true);
   (connect_id ImplicationCall,condition_goal false);(motive_id,motive_args)].
Proof. vm_compute. reflexivity. Qed.

Theorem last_check_shape : forall id f i es, In (id,f) kernel_functions ->
  In (i,es) (last_checks id f) ->
  (i = select_id /\ es = select_args) \/
  (i = connect_id ImplicationCall /\ exists pos, es = condition_goal pos) \/
  (i = motive_id /\ es = motive_args).
Proof.
  intros * Owner Site.
  assert (Member : In (i,es) (by_function last_checks)).
  { unfold by_function. apply in_flat_map. exists (id,f). now split. }
  rewrite last_checks_exact in Member. destruct Member as [H|[H|[H|[H|[]]]]];
    injection H as <- <-.
  - left;now split.
  - right;left;split;[reflexivity|now exists true].
  - right;left;split;[reflexivity|now exists false].
  - right;right;now split.
Qed.

Lemma no_check_remainder : forall f, after_checks recursive_id f = [].
Proof. intros. unfold after_checks. now rewrite Pos.eqb_refl. Qed.

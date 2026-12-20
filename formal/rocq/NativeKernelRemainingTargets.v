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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition remaining_calls := by_function after_premises.
Definition remaining_to id := filter (calling id) remaining_calls.
Definition remaining_targets :=
  filter (fun p => negb (Nat.eqb (snd p) 0))
    (map (fun fn => (fn_name (snd fn),length (remaining_to (fst fn)))) kernel_functions).
Definition remaining_owners := owner_sizes (fun _ => after_premises).

Lemma remaining_call : forall i p, In p (remaining_to i) <->
  In p remaining_calls /\ fst p = i.
Proof. intros. unfold remaining_to,calling. rewrite filter_In,Pos.eqb_eq. reflexivity. Qed.

Theorem residual_targets : remaining_targets =
  [("Proposition::equality", 12); ("Proposition::for_all", 7); ("Proposition::implication", 6);
   ("Proposition::conjunction", 2); ("Proposition::disjunction", 2);
   ("Proposition::exists", 2); ("Term::primitive", 1); ("Term::float_primitive", 2);
   ("compare", 1); ("type_of", 1); ("implies", 8); ("float_row_from", 1);
   ("floating::Evaluator::rne_j", 1); ("implies", 5); ("detail::multiply", 1);
   ("Builder::floor_divide", 2); ("Builder::scaled", 1); ("Builder::finish", 1);
   ("induction_motive", 1); ("shift", 2); ("instantiate", 2); ("divide_magnitudes", 2)].
Proof. vm_compute. reflexivity. Qed.

Theorem residual_owners : remaining_owners =
  [("representability", 1); ("check_under", 4); ("f1", 1); ("f2", 1); ("is1", 1);
   ("is0", 1); ("all1", 1); ("mono", 4); ("negation_keeps", 1); ("nan_operand", 1);
   ("finite_not_nan", 2); ("float_row_from", 2); ("float_row", 1);
   ("floating::Evaluator::round_cell", 1); ("is1", 1); ("is0", 1); ("all2", 2);
   ("all3", 1); ("quotient_product_fits", 1); ("toward_zero", 2); ("antitone", 2);
   ("int_row", 1); ("Builder::unbounded", 1); ("Builder::outside", 1);
   ("Builder::define_conversion", 3); ("Builder::bound", 1); ("induction_step", 2);
   ("existential_premise", 1); ("predicate", 3); ("shift", 8); ("instantiate", 8);
   ("divide", 1); ("remainder", 1)].
Proof. vm_compute. reflexivity. Qed.

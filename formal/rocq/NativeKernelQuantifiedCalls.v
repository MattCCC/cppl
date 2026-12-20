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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition quantify_id q := match q with
  | UniversalBody => in_proposition "Proposition::for_all" 0
  | WitnessBody => in_proposition "Proposition::exists" 0 end.
Definition under_call k q := ECall (EFunction (recursive_prop k)) (under_args k q).
Definition quantify_args k q := [EArrow (EId (quant_name q) []) "binder";under_call k q].

Definition transforming id :=
  Pos.eqb id (recursive_prop LiftBody) || Pos.eqb id (recursive_prop ReplaceBody).
Definition quantify_test id p := transforming id &&
  (calling (quantify_id UniversalBody) p || calling (quantify_id WitnessBody) p).
Definition quantify_sites id f := filter (quantify_test id) (after_under id f).
Definition after_quantify id f := filter (fun p => negb (quantify_test id p)) (after_under id f).

Definition quantify_expected :=
  flat_map (fun k => map (fun q => (quantify_id q,quantify_args k q))
    [UniversalBody;WitnessBody]) [LiftBody;ReplaceBody].

Lemma split_quantify : forall id f, Permutation (after_under id f)
  (quantify_sites id f ++ after_quantify id f).
Proof. intros. exact (separate_sites (quantify_test id) (after_under id f)). Qed.

Theorem quantify_exact : by_function quantify_sites = quantify_expected.
Proof. vm_compute. reflexivity. Qed.

Lemma under_shape : forall id f i es, In (id,f) kernel_functions ->
  In (i,es) (under_sites id f) -> exists k q, i = recursive_prop k /\ es = under_args k q.
Proof.
  intros * Owner Site.
  assert (Member : In (i,es) (by_function under_sites)).
  { unfold by_function. apply in_flat_map. exists (id,f). now split. }
  rewrite under_exact in Member. unfold under_expected in Member.
  apply in_flat_map in Member as [k [_ H]]. apply in_map_iff in H as [q [Eq _]].
  injection Eq as <- <-. exists k,q; now split.
Qed.

Lemma quantify_shape : forall id f i es, In (id,f) kernel_functions ->
  In (i,es) (quantify_sites id f) -> exists k q, i = quantify_id q /\ es = quantify_args k q.
Proof.
  intros * Owner Site.
  assert (Member : In (i,es) (by_function quantify_sites)).
  { unfold by_function. apply in_flat_map. exists (id,f). now split. }
  rewrite quantify_exact in Member. unfold quantify_expected in Member.
  apply in_flat_map in Member as [k [_ H]]. apply in_map_iff in H as [q [Eq _]].
  injection Eq as <- <-. exists k,q; now split.
Qed.

Theorem quantify_counts :
  (length (by_function quantify_sites), length (by_function after_quantify)) = (4,55).
Proof. vm_compute. reflexivity. Qed.

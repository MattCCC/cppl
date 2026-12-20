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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelQuantifiedConstructors NativeKernelQuantifiedMap NativeKernelCheckedChain NativeKernelQuantifiedInvocation NativeKernelQuantifiedExits NativeKernelQuantifiedPartition NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition binder_type env M q t T :=
  (exists a obj, cell_named env (quant_name q) a /\ fetch M a = Some (VPtr (Some obj)) /\
    t = member obj F_binder) /\ fetch M t = Some (enc_ty T) /\ ty_fits T.

Definition construct_after E sc env k q t :=
  chain (recursive_source E sc env (recursive_prop k) (under_args k q))
    (fun r => kernel E (quantify_id q) [RLoc t;r]).

Theorem quantify_direct : forall E sc env M k q t T j, binder_type env M q t T ->
  same_tail (State M j)
    (recursive_source E sc env (quantify_id q) (quantify_args k q))
    (construct_after E sc env k q t).
Proof.
  intros * [(a & obj & Name & Ptr & ->) _].
  pose proof (quant_binder_field E sc env M q a obj Name Ptr) as [_ Read].
  destruct (quantify_last E sc env k q) as [Clean [Trials [U Prefix]]].
  exists 0. intros d _.
  assert (Harmless : Forall (harmless_at d (State M j)) (quantify_prefix E sc env q)).
  { constructor; [|constructor]. split;[reflexivity|]. exists (RLoc (member obj F_binder)).
    exact (Read d j). }
  transitivity (in_turn false (quantify_prefix E sc env q ++ [fact_arg E sc env (under_call k q)])
    (kernel E (quantify_id q)) d (State M j)).
  - exact (final_trial_source rv E _ _ d (State M j) Clean Trials U Harmless (kernel E (quantify_id q))).
  - unfold quantify_prefix. cbn [app in_turn]. unfold chain at 1. rewrite Read. reflexivity.
Qed.

Definition quantified_value q T f i P :=
  checked_bind (under_value f i P) (fun R => Some (quantified_prop q T R)).

Theorem construct_checked : forall E sc env M k q p b i P f t T n,
  nested_setup env M k q p b i P -> traversal_map M b k f -> binder_type env M q t T ->
  below n M -> checked_run (construct_after E sc env k q t)
    M n (quantified_value q T f i P) enc_of_prop prop_fits.
Proof.
  intros * Ready Map [_ [Get Ty]] B.
  unfold construct_after,quantified_value. eapply checked_chain.
  - exact (under_checked E sc env M k q p b i P f n Ready Map B).
  - intros R Eq Fit j Le. exact (construct_quantifier E q (RLoc t) T R M j
      (below_later _ _ _ B Le) Get Ty Fit).
Qed.

Theorem quantify_checked : forall E sc env M k q p b i P f t T n,
  nested_setup env M k q p b i P -> traversal_map M b k f -> binder_type env M q t T ->
  below n M -> checked_run (recursive_source E sc env (quantify_id q) (quantify_args k q))
    M n (quantified_value q T f i P) enc_of_prop prop_fits.
Proof.
  intros * Ready Map Ty B.
  apply (proj2 (same_tail_wp _ _ _ _ (quantify_direct E sc env M k q t T n Ty) _ _)).
  exact (construct_checked E sc env M k q p b i P f t T n Ready Map Ty B).
Qed.

Theorem quantify_permuted : forall E sc env M k q p b i P f t T n,
  nested_setup env M k q p b i P -> traversal_map M b k f -> binder_type env M q t T ->
  below n M -> let us := fact_args E sc env (quantify_args k q) in
  forall order run, Permutation order us -> arranged rv us order run ->
  checked_run (run (kernel E (quantify_id q)))
    M n (quantified_value q T f i P) enc_of_prop prop_fits.
Proof.
  intros * Ready Map Ty B us order run Perm Plan.
  assert (Frame := nested_ready_frame _ _ _ _ _ _ _ _ Ready).
  pose proof (quantify_orders E sc env M k q Frame) as H.
  apply (proj1 (orders_wp E sc env M _ _ H n B order run Perm Plan _ _)).
  exact (quantify_checked E sc env M k q p b i P f t T n Ready Map Ty B).
Qed.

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

(* Left to right, the operands read the binder, then construct after the
   nested call, at any counter. *)
Lemma quantify_in_turn : forall E sc env M k q t T j d, binder_type env M q t T ->
  in_turn false (quantify_prefix E sc env q ++ [fact_arg E sc env (under_call k q)])
    (kernel E (quantify_id q)) d (State M j) = construct_after E sc env k q t d (State M j).
Proof.
  intros * [(a & obj & Name & Ptr & ->) _].
  pose proof (quant_binder_field E sc env M q a obj Name Ptr) as [_ Read].
  unfold quantify_prefix. cbn [app in_turn]. unfold chain at 1. rewrite Read. reflexivity.
Qed.

(* The call runs its operands in the order the platform takes, from the
   state the group begins them in. *)
Theorem quantify_direct : forall E sc env M k q j,
  let us := quantify_prefix E sc env q ++ [fact_arg E sc env (under_call k q)] in
  exists order run, arranged rv us order run /\
  same_tail (State M j)
    (recursive_source E sc env (quantify_id q) (quantify_args k q))
    (fun d s => run (kernel E (quantify_id q)) d (NativeCxxOrderBridge.begun us s)).
Proof.
  intros E sc env M k q j us. destruct (quantify_last E sc env k q) as [Clean _].
  destruct (NativeCxxOrderBridge.operands_arranged rv E us (kernel E (quantify_id q)) (State M j) Clean)
    as (order' & run' & Plan' & Same).
  exists order', run'. split; [exact Plan'|]. exists 0. intros d _. exact (Same d).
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
  destruct (quantify_orders E sc env M k q (nested_ready_frame _ _ _ _ _ _ _ _ Ready)) as [c Orders].
  destruct (begun_state (fact_args E sc env (quantify_args k q)) M n) as [n' [Start Le]].
  destruct (pure_later _ _ _ _ _ _ _ Le (construct_checked E sc env M k q p b i P f t T n' Ready Map Ty
    (below_later _ _ _ B Le))) as [o [[m Run] Post]].
  exists o. split; [|exact Post]. exists (c + m). intros d D.
  rewrite (Orders d ltac:(lia) _ _ (source_order rv _) n B), Start, <- (Run d ltac:(lia)).
  exact (quantify_in_turn E sc env M k q t T n' d Ty).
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
  destruct (final_trial_turn rv (live_heap M) 2 (quantify_prefix E sc env q)
    (fact_arg E sc env (under_call k q)) (binder_read E sc env M k q (quantified_setup _ _ _ _ Frame))
    (under_preserves E sc env M k q Frame)) as [m Orders].
  eapply checked_tail; [|exact (construct_checked E sc env M k q p b i P f t T n Ready Map Ty B)].
  exists m. intros d D. rewrite (Orders d D order run Plan _ (State M n) (conj eq_refl B)).
  symmetry. exact (quantify_in_turn E sc env M k q t T n d Ty).
Qed.

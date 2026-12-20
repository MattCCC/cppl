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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelQuantifiedExits NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition nested_increment E k p x b :=
  chain (kernel E increment_id (inc_values p))
    (fun c => kernel E (recursive_prop k) [RLoc x;RLoc b;c]).

Definition nested_setup env M k q p b i P :=
  (exists a obj, cell_named env (quant_name q) a /\ fetch M a = Some (VPtr (Some obj)) /\
    fetch M (member obj F_body) = Some (box (enc_of_prop P))) /\
  prop_fits P /\ cell_named env (param_name k) b /\ traversal_input M k b /\ binder_cell env M k p i.

Lemma nested_ready_frame : forall env M k q p b i P, nested_setup env M k q p b i P ->
  quantified_frame env M k q.
Proof.
  intros * [(a & obj & Name & Ptr & Box) [Fit [Arg [Input Cell]]]].
  exists a,obj,P,b,p,i. auto 8.
Qed.

Lemma nested_extract : forall env M k q, quantified_frame env M k q ->
  exists p b i P, nested_setup env M k q p b i P.
Proof.
  intros * (a & obj & P & b & p & i & Name & Ptr & Box & Fit & Arg & Input & Cell).
  exists p,b,i,P. split; [now exists a,obj|auto].
Qed.

Lemma under_direct : forall E sc env M k q, under_setup env M k q ->
  forall j, below j M -> same_tail (State M j)
    (recursive_source E sc env (recursive_prop k) (under_args k q))
    (in_turn false (under_prefix E sc env k q ++ [fact_arg E sc env (increment_call k)])
      (kernel E (recursive_prop k))).
Proof.
  intros * Ready j B. destruct (under_last E sc env k q) as [Clean [Tests [U Prefix]]].
  destruct (stable_list _ _ (under_reads E sc env M k q Ready)) as [m Reads].
  exists m. intros d D.
  change (operands E false (fact_args E sc env (under_args k q)) (kernel E (recursive_prop k))
    d (State M j) = in_turn false (under_prefix E sc env k q ++ [fact_arg E sc env (increment_call k)])
      (kernel E (recursive_prop k)) d (State M j)).
  rewrite (under_roles E sc env M k q Ready).
  exact (final_trial_source rv E _ _ d (State M j) Clean Tests U
    (harmless_stable (live_heap M) d (State M j) _ (conj eq_refl B) Prefix (Reads d D)) _).
Qed.

Theorem under_invocation : forall E sc env M k q p b i P, nested_setup env M k q p b i P ->
  exists x, fetch M x = Some (enc_of_prop P) /\
  forall j, below j M -> same_tail (State M j)
    (recursive_source E sc env (recursive_prop k) (under_args k q))
    (nested_increment E k p x b).
Proof.
  intros * Setup. pose proof (quantified_setup _ _ _ _ (nested_ready_frame _ _ _ _ _ _ _ _ Setup)) as Ready.
  destruct Setup as [(a & obj & Name & Ptr & Box) [Fit [Arg [Input Cell]]]].
  destruct (boxed_place E sc env M _ _ (enc_of_prop P)
    (quant_body_field E sc env M q a obj Name Ptr) Box) as [_ [x [Fetch [_ Read]]]].
  destruct (quant_parameter E sc env M k b Arg) as [_ Param].
  exists x. split;[exact Fetch|]. intros j B.
  destruct (under_direct E sc env M k q Ready j B) as [m Direct].
  exists (2+m). intros d D. rewrite (Direct d ltac:(lia)).
  unfold under_prefix,body_expr. cbn [app in_turn].
  unfold chain at 1. rewrite (Read d j ltac:(lia)). cbv beta iota zeta.
  unfold chain at 1. rewrite Param. cbv beta iota zeta.
  unfold nested_increment,chain. rewrite (increment_invocation E sc env M k p i Cell).
  reflexivity.
Qed.

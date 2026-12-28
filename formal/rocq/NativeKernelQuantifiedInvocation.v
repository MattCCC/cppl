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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelQuantifiedExits NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps
  NativeCxxOrderBridge.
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
    (raw_source E sc env (recursive_prop k) (under_args k q))
    (fun d s => in_turn false (under_prefix E sc env k q ++ [fact_arg E sc env (increment_call k)])
      (kernel E (recursive_prop k)) d
      (begun (under_prefix E sc env k q ++ [fact_arg E sc env (increment_call k)]) s)).
Proof.
  intros * Ready j B. destruct (under_orders E sc env M k q Ready) as [m Orders].
  exists m. intros d D. cbv beta.
  pose proof (Orders d D _ _ (source_order rv _) j B) as Run.
  rewrite (under_roles E sc env M k q Ready) in Run. exact Run.
Qed.

(* Left to right, the operands read the body and the parameter, then
   increment the binder, at any counter. *)
Lemma under_in_turn : forall E sc env M k q p b i P, nested_setup env M k q p b i P ->
  exists x, fetch M x = Some (enc_of_prop P) /\
  forall j d, 2 <= d ->
    in_turn false (under_prefix E sc env k q ++ [fact_arg E sc env (increment_call k)])
      (kernel E (recursive_prop k)) d (State M j) = nested_increment E k p x b d (State M j).
Proof.
  intros * Setup.
  destruct Setup as [(a & obj & Name & Ptr & Box) [Fit [Arg [Input Cell]]]].
  destruct (boxed_place E sc env M _ _ (enc_of_prop P)
    (quant_body_field E sc env M q a obj Name Ptr) Box) as [_ [x [Fetch [_ Read]]]].
  destruct (quant_parameter E sc env M k b Arg) as [_ Param].
  exists x. split;[exact Fetch|]. intros j d D.
  unfold under_prefix,body_expr. cbn [app in_turn].
  unfold chain at 1. rewrite (Read d j D). cbv beta iota zeta.
  unfold chain at 1. rewrite Param. cbv beta iota zeta.
  unfold nested_increment,chain. rewrite (increment_invocation E sc env M k p i Cell).
  reflexivity.
Qed.

Theorem under_invocation : forall E sc env M k q p b i P, nested_setup env M k q p b i P ->
  exists x, fetch M x = Some (enc_of_prop P) /\
  forall j, below j M -> same_tail (State M j)
    (recursive_source E sc env (recursive_prop k) (under_args k q))
    (fun d s => nested_increment E k p x b d
      (begun (under_prefix E sc env k q ++ [fact_arg E sc env (increment_call k)]) s)).
Proof.
  intros * Setup. pose proof (quantified_setup _ _ _ _ (nested_ready_frame _ _ _ _ _ _ _ _ Setup)) as Ready.
  destruct (under_in_turn E sc env M k q p b i P Setup) as [x [Fetch Turn]].
  exists x. split;[exact Fetch|]. intros j B.
  destruct (under_direct E sc env M k q Ready j B) as [m Direct].
  exists (2+m). intros d D.
  rewrite (prepared_under E sc env M k q (nested_ready_frame _ _ _ _ _ _ _ _ Setup)
    d j ltac:(lia) B), (Direct d ltac:(lia)). cbv beta.
  destruct (begun_state (under_prefix E sc env k q ++ [fact_arg E sc env (increment_call k)]) M j)
    as [j' [-> _]].
  exact (Turn j' d ltac:(lia)).
Qed.

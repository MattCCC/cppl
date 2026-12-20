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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma get_live_box : forall E call M p v q d n,
  fetch M (member p F_own) = Some (VUniq (Some v)) ->
  part (member p F_own) POwn d (State M n) = Some (Returned (State M n) q) ->
  kernel_body E call (box_member "Box::get") [RLoc p] d (State M n) =
    Some (Returned (State M n) (RLoc q)).
Proof.
  intros * Get Part.
  let body := residual_body E call (box_member "Box::get") [RLoc p] in
    change (body d (State M n) = Some (Returned (State M n) (RLoc q))).
  cbv beta iota zeta delta [located field_access then_ truth dereference pointee read
    load chain truthy NativeCxxMachine.ret memory]. rewrite !Get.
  cbv beta iota zeta delta [truthy NativeCxxMachine.ret VBool Z.b2z Z.eqb negb finish]. rewrite ?Get.
  cbv beta iota zeta. rewrite ?Get. cbv beta iota zeta. rewrite ?Part. reflexivity.
Qed.

Lemma star_live_box : forall E (call : positive -> list rv -> exec rv) M p q d n v,
  fetch M p = Some (box v) ->
  call (box_member "Box::get") [RLoc p] d (State M n) =
    Some (Returned (State M n) (RLoc q)) ->
  kernel_body E call (box_member "Box::operator*") [RLoc p] d (State M n) =
    Some (Returned (State M n) (RLoc q)).
Proof.
  intros * Box Get.
  let body := residual_body E call (box_member "Box::operator*") [RLoc p] in
    change (body d (State M n) = Some (Returned (State M n) (RLoc q))).
  cbv beta iota zeta delta [located field_access then_ call_member peek chain
    NativeCxxMachine.ret arrow read pointee memory]. rewrite Box. cbv beta iota zeta delta [box Pos.eqb]. rewrite ?Get. reflexivity.
Qed.

Lemma box_read_depth : forall E M p v q d n, 2 <= d ->
  fetch M p = Some (box v) ->
  fetch M (member p F_own) = Some (VUniq (Some v)) ->
  part (member p F_own) POwn d (State M n) = Some (Returned (State M n) q) ->
  kernel E (box_member "Box::operator*") [RLoc p] d (State M n) =
    Some (Returned (State M n) (RLoc q)).
Proof.
  intros E M p v q [|[|d]] n Size Box Get Part; try lia.
  unfold kernel. cbn [kernel_at]. eapply star_live_box; [exact Box|].
  exact (get_live_box _ _ _ _ _ _ _ _ Get Part).
Qed.

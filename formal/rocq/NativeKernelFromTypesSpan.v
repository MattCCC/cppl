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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
From CppL Require Import NativeKernelFloatFactoryStrategy NativeKernelFactoryRoutes NativeKernelFloatFactoryResults NativeKernelIntegerFactoryParts NativeKernelPremiseHeap NativeKernelPremisePlaces NativeKernelPredicateLiteral.
From CppL Require Import NativeKernelQuantifierPartition NativeKernelQuantifierSites NativeKernelPropositions NativeKernelSubstitution NativeKernelConnectiveConstructors NativeKernelFactoryTypeCalls NativeKernelBoxedField NativeKernelSpendingOrders NativeKernelCleanActions NativeKernelCleanInterleave NativeKernelTwoEvaluations NativeKernelRecursiveExits NativeKernelRowOwners.
From CppL Require Import CheckedSubstitution.
From CppL Require Import NativeKernelExistentialSite.
From CppL Require Import NativeKernelExistentialReads.
From CppL Require Import NativeKernelGoalShift.
From CppL Require Import NativeKernelExistentialOrders NativeKernelMaskedExact NativeKernelLateReplay NativeKernelMemberOrders.
From CppL Require Import NativeKernelExistentialNested.
From CppL Require Import NativeKernelNanPartition NativeKernelExistentialFinish NativeKernelExistentialSchedule.
From CppL Require Import NativeKernelEqualityPartition NativeKernelRemainingChecks NativeKernelIntegerMethod NativeKernelFacts NativeKernelRelativeOrder NativeKernelRelativeDepth NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelFinalTrial NativeKernelFinalDepth.
From CppL Require Import NativeKernelRowEqualitySites NativeKernelFromTypesSite.
From CppL Require Import NativeTypeAdmission.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition pair_window M a base before after x y :=
  fetch M a = Some (VSpan base (List.length before) 2) /\
  fetch M base = Some (VVec (RClass C_Type) (window before [x;y] after)).

Lemma span_second : forall E sc env M a base before after x y,
  cell_named env "types" a -> pair_window M a base before after x y ->
  exists q, fetch M q = Some y /\ root q = root base /\
    named_argument E sc env M second_type (RLoc q).
Proof.
  intros * Name [Span Vec].
  pose proof (proj2 (named_cell E sc env M "types" a ltac:(discriminate) Name)) as Read.
  assert (Pick : step_get (PIdx (List.length before + 1))
    (VVec (RClass C_Type) (window before [x;y] after)) = Some y).
  { cbn [step_get]. exact (window_nth before [x;y] after 1 y eq_refl). }
  destruct (part_place M base _ _ _ Vec Pick) as [q [At [Root Part]]].
  exists q. split;[exact At|]. split;[exact Root|]. split;[reflexivity|].
  intros d n. unfold second_type,fact_arg,argument_role in *;cbn [operand_of act] in *.
  rewrite eval_index. unfold chain at 1. rewrite Read.
  change (index_any kernel_layout E (kernel E) (functors kernel_tables)
    (RLoc a) (RVal (VInt (KI 32) 1%Z)) d (State M n) =
    Some (Returned (State M n) (RLoc q))).
  cbv beta iota zeta delta [index_any chain read load memory NativeCxxMachine.ret].
  rewrite Span. cbv beta iota zeta.
  change (subscript (RLoc a) (VInt (KI 32) 1%Z) d (State M n) =
    Some (Returned (State M n) (RLoc q))).
  unfold subscript.
  replace (NativeCxxMachine.index_value (VInt (KI 32) 1%Z)) with (Some 1) by reflexivity.
  cbv beta iota zeta delta [chain load memory NativeCxxMachine.ret of_option].
  rewrite Span. cbv beta iota zeta. cbn [Nat.ltb Nat.leb]. rewrite (Part d n). reflexivity.
Qed.

Lemma integer_method_stable : forall E sc env M e p w s,
  named_argument E sc env M e (RLoc p) -> fetch M p = Some (enc_type (RawInt w s)) ->
  maintains (live_heap M) (fact_arg E sc env (int_type_method e)).
Proof.
  intros * Name Get d [N n] t r [Mem B] Run. cbn in Mem,B. subst N.
  pose proof (integer_type_spec E p w s M M n Get (extends_refl _) B) as Good.
  rewrite (int_method_step E sc env M e p _ Name Get) in Run.
  destruct Good as [o [[b End] Post]].
  pose proof (kernel_deeper E _ _ _ d (d+b) _ ltac:(lia) Run) as Later.
  rewrite (End (d+b) ltac:(lia)) in Later. injection Later as ->.
  destruct Post as [Heap [Le _]].
  exact (conj Heap (below_later _ _ _ B Le)).
Qed.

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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition binder_cell env M k p i :=
  cell_named env (under_name k) p /\ fetch M p = Some (V_index i) /\ fits_index i.

Lemma increment_parameter : forall E sc env M k p i, binder_cell env M k p i ->
  named_argument E sc env M (EId (under_name k) []) (RLoc p).
Proof.
  intros * [Name _]. apply named_cell; [destruct k;discriminate|exact Name].
Qed.

Definition increment_id := substitution_function "checked_index_add" 0.
Definition inc_values p := [RLoc p;RVal (VInt (KI 32) 1)].

Lemma increment_invocation : forall E sc env M k p i, binder_cell env M k p i ->
  forall d n, act (fact_arg E sc env (increment_call k)) d (State M n) =
    kernel E increment_id (inc_values p) d (State M n).
Proof.
  intros * Cell d n.
  destruct (increment_parameter E sc env M k p i Cell) as [Keep Read].
  unfold increment_call,binder_args,fact_arg,argument_role in *.
  cbn [operand_of act] in *. rewrite direct_with_modes.
  destruct Cell as [_ [Get Fit]].
  unfold call_with_modes,call_roles. cbn [roles_in filter]. rewrite Keep.
  change (chain
    (chain (eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
        sc env (EId (under_name k) []))
      (NativeCxxUnits.settle E kernel_layout (NativeCxxUnits.ByValue (RInt (KU 32)))))
    (fun r => kernel E increment_id [r;RVal (V_index 1)])
    d (State M n) = kernel E increment_id (inc_values p) d (State M n)).
  unfold NativeCxxUnits.settle,chain. rewrite Read. cbv beta iota.
  change (RInt (KU 32)) with NativeKernelIndexParameterOrder.index_type.
  rewrite (index_conversion E M n (RLoc p) (KU 32) (Z.of_nat i) Get d).
  cbv beta iota delta [NativeCxxMachine.ret].
  assert (Range : convert (KU 32) (Z.of_nat i) = Z.of_nat i).
  { apply convert_in_kind, in_range. cbn [lowest highest]. unfold fits_index in Fit. numerals. lia. }
  rewrite Range. destruct d as [|d]; [reflexivity|].
  change (bind_two E (RVal (V_index i)) (RVal (V_index 1)) (index_finish E (kernel_at E d))
    (S d) (State M n) =
    bind_two E (RLoc p) (RVal (VInt (KI 32) 1)) (index_finish E (kernel_at E d))
      (S d) (State M n)).
  unfold bind_two,chain.
  rewrite (index_conversion E M n (RLoc p) (KU 32) (Z.of_nat i) Get (S d)),
    (index_conversion E M n (RVal (V_index i)) (KU 32) (Z.of_nat i) eq_refl (S d)).
  reflexivity.
Qed.

Lemma increment_pure : forall E env M k p i, binder_cell env M k p i ->
  forall n, below n M -> pure (kernel E increment_id (inc_values p)) M n
    (computes (checked_index_add index_bound i 1) (fun j => V_index j) fits_index)
    (overflows (checked_index_add index_bound i 1)).
Proof.
  intros * [_ [Get Fit]] n B.
  exact (checked_index_add_spec E (RLoc p) (RVal (VInt (KI 32) 1)) i 1 (KU 32) (KI 32) M n
    B Get eq_refl Fit ltac:(unfold fits_index;lia) eq_refl (or_intror eq_refl)).
Qed.

Lemma increment_return : forall E sc env M k p i, binder_cell env M k p i ->
  forall d n t a, below n M ->
  act (fact_arg E sc env (increment_call k)) d (State M n) = Some (Returned t a) ->
  live_heap M t /\ computes (checked_index_add index_bound i 1) (fun j => V_index j) fits_index a.
Proof.
  intros * Cell d n t a B R. rewrite (increment_invocation E sc env M k p i Cell) in R.
  destruct (increment_pure E env M k p i Cell n B) as [o [[m End] Post]].
  specialize (End (d+m) ltac:(lia)).
  rewrite (kernel_deeper _ _ _ _ d (d+m) _ ltac:(lia) R) in End.
  injection End as <-. destruct Post as [Heap [Le Done]].
  exact (conj (conj Heap (below_later _ _ _ B Le)) Done).
Qed.

Lemma increment_preserves : forall E sc env M k p i, binder_cell env M k p i ->
  maintains (live_heap M) (fact_arg E sc env (increment_call k)).
Proof.
  intros * C d [N n] t a [Eq B] Run. cbn in Eq. subst N.
  exact (proj1 (increment_return E sc env M k p i C d n t a B Run)).
Qed.

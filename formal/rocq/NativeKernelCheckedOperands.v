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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelConnectiveSites NativeKernelQuantifiedPublication NativeKernelQuantifiedRefinement NativeKernelIndependentQuantifiers NativeKernelNestedLast NativeKernelQuantifiedSafety NativeKernelQuantifiedConstruction NativeKernelQuantifiedOverflow NativeKernelQuantifiedConstructors NativeKernelQuantifiedMap NativeKernelCheckedChain NativeKernelQuantifiedInvocation NativeKernelQuantifiedExits NativeKernelQuantifiedPartition NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition ordered_checked {A} E M n i us (o : option A) enc fit :=
  checked_run (operands E false us (kernel E i)) M n o enc fit /\
  all_orders us (kernel E i) (returns M n (computes o enc fit)) (returns M n (overflows o))
    (State M n).

Definition checked_operand {A} M n u (o : option A) enc fit :=
  forall j, n <= j -> checked_run (act u) M j o enc fit.

Lemma checked_argument : forall A B M n u (a : option A) (b : option B) enc fit,
  checked_operand M n u a enc fit -> (a = None -> b = None) ->
  argument_contract M n (overflows b) u (computes a enc fit).
Proof.
  intros * Run Fail j Le. eapply wp_pure; [exact (Run j Le)| |].
  - intros m r L Good. exact (conj eq_refl (conj L Good)).
  - intros m e L Bad. exact (conj eq_refl (conj L (overflows_mono A B a b e Bad Fail))).
Qed.

Lemma fixed_argument : forall M n u r,
  (forall j, n <= j -> exists d, forall h, d <= h -> act u h (State M j) = Some (Returned (State M j) r)) ->
  forall X, argument_contract M n X u (eq r).
Proof.
  intros * Read X j Le. exists (Returned (State M j) r). split; [exact (Read j Le)|].
  exact (conj eq_refl (conj (Nat.le_refl j) eq_refl)).
Qed.

Theorem checked_operands : forall A E M n i us (o : option A) enc fit Ps,
  contracts M n (overflows o) us Ps -> all_spent us = [] ->
  (forall j rs, n <= j -> NativeCxxPermutations.results Ps rs -> checked_run (kernel E i rs) M j o enc fit) ->
  ordered_checked E M n i us o enc fit.
Proof.
  intros * Args Clean Body.
  eapply argument_orders;[exact Args|exact Clean| |].
  - intros j rs Le Values. eapply wp_pure;[exact (Body j rs Le Values)| |].
    + intros m r L Got. exact (conj eq_refl (conj (Nat.le_trans _ _ _ Le L) Got)).
    + intros m e L Err. exact (conj eq_refl (conj (Nat.le_trans _ _ _ Le L) Err)).
  - intros j e Le Fail. exact (conj eq_refl (conj Le Fail)).
Qed.

Lemma checked_values_two : forall (P Q : rv -> Prop) rs, NativeCxxPermutations.results [P;Q] rs ->
  exists a b, rs = [a;b] /\ P a /\ Q b.
Proof.
  intros * H. inversion H as [|p a ps vs A T];subst.
  inversion T as [|q b qs ws B U];subst. inversion U;subst. now exists a,b.
Qed.

Lemma checked_values_three : forall (P Q R : rv -> Prop) rs, NativeCxxPermutations.results [P;Q;R] rs ->
  exists a b c, rs = [a;b;c] /\ P a /\ Q b /\ R c.
Proof.
  intros * H. inversion H as [|p a ps vs A T];subst.
  destruct (checked_values_two Q R vs T) as (b & c & -> & B & C). now exists a,b,c.
Qed.

Lemma checked_permutation : forall A E M n i us (o : option A) enc fit,
  ordered_checked E M n i us o enc fit ->
  forall order run, arranged rv us order run -> checked_run (run (kernel E i)) M n o enc fit.
Proof.
  intros * [_ All] order run Plan.
  exact (proj2 (All order (arrangement_permutation rv _ _ _ Plan)) run Plan).
Qed.

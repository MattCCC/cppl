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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelCheckedChain NativeKernelQuantifiedInvocation NativeKernelQuantifiedExits NativeKernelQuantifiedPartition NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Inductive traversal_map M b : traversal_mode -> (nat -> prop -> option prop) -> Prop :=
| ShiftMap : forall n, fetch M b = Some (V_index n) -> fits_index n ->
    traversal_map M b LiftBody (checked_pshift index_bound n)
| InstMap : forall u, fetch M b = Some (enc_of_term u) -> term_fits u ->
    traversal_map M b ReplaceBody (checked_pinst index_bound u).

Lemma has_traversal_map : forall M k b, traversal_input M k b -> exists f, traversal_map M b k f.
Proof.
  intros * Input; destruct Input as [b n Get Fit|b u Get Fit].
  - exists (checked_pshift index_bound n); now constructor.
  - exists (checked_pinst index_bound u); now constructor.
Qed.

Lemma recursive_run : forall E M k b f x P h j, traversal_map M b k f ->
  fetch M x = Some (enc_of_prop P) -> prop_fits P -> fits_index h -> below j M ->
  checked_run (kernel E (recursive_prop k) [RLoc x;RLoc b;RVal (V_index h)])
    M j (f h P) enc_of_prop prop_fits.
Proof.
  intros * Map Body Fit Index B. destruct Map as [n Get N|u Get U].
  - exact (shift_proposition_spec E (RLoc x) (RLoc b) (RVal (V_index h)) P n h M j
      B Body Get eq_refl Fit N Index).
  - exact (instantiate_proposition_spec E (RLoc x) (RLoc b) (RVal (V_index h)) P u h M j
      B Body Get eq_refl Fit U Index).
Qed.

Definition under_value (f : nat -> prop -> option prop) i P :=
  checked_bind (checked_index_add index_bound i 1) (fun h => f h P).

Theorem nested_checked : forall E env M k q p b i P f x n,
  nested_setup env M k q p b i P -> traversal_map M b k f ->
  fetch M x = Some (enc_of_prop P) -> below n M ->
  checked_run (nested_increment E k p x b) M n (under_value f i P) enc_of_prop prop_fits.
Proof.
  intros * [_ [Fit [_ [_ Cell]]]] Map Body B.
  unfold nested_increment,under_value. eapply checked_chain; [exact (increment_pure E env M k p i Cell n B)|].
  intros h Eq Index j Le. exact (recursive_run E M k b f x P h j Map Body Fit Index (below_later _ _ _ B Le)).
Qed.

Theorem under_checked : forall E sc env M k q p b i P f n,
  nested_setup env M k q p b i P -> traversal_map M b k f -> below n M ->
  checked_run (recursive_source E sc env (recursive_prop k) (under_args k q))
    M n (under_value f i P) enc_of_prop prop_fits.
Proof.
  intros * Setup Map B.
  destruct (under_invocation E sc env M k q p b i P Setup) as [x [Fetch Same]].
  apply (proj2 (same_tail_wp _ _ _ _ (Same n B) _ _)).
  destruct (begun_state (under_prefix E sc env k q ++ [fact_arg E sc env (increment_call k)]) M n)
    as [n' [Start Le]].
  destruct (pure_later _ _ _ _ _ _ _ Le (nested_checked E env M k q p b i P f x n' Setup Map Fetch
    (below_later _ _ _ B Le))) as [o [[m Run] Post]].
  exists o. split; [|exact Post]. exists m. intros d D. cbv beta. rewrite Start. exact (Run d D).
Qed.

Theorem under_permuted : forall E sc env M k q p b i P f n,
  nested_setup env M k q p b i P -> traversal_map M b k f -> below n M ->
  let us := fact_args E sc env (under_args k q) in
  forall order run, Permutation order us -> arranged rv us order run ->
  checked_run (run (kernel E (recursive_prop k))) M n (under_value f i P) enc_of_prop prop_fits.
Proof.
  intros * Setup Map B us order run Perm Plan.
  assert (Ready := quantified_setup _ _ _ _ (nested_ready_frame _ _ _ _ _ _ _ _ Setup)).
  pose proof Setup as [_ [_ [_ [_ Cell]]]].
  destruct (under_in_turn E sc env M k q p b i P Setup) as [x [Fetch Turn]].
  destruct (final_trial_turn rv (live_heap M) 0 _ (fact_arg E sc env (increment_call k))
    (under_reads E sc env M k q Ready)
    (fun d _ j s t r G R => increment_preserves E sc env M k p i Cell d s t r G R)) as [m Orders].
  unfold us in Plan. rewrite (under_roles E sc env M k q Ready) in Plan.
  eapply checked_tail; [|exact (nested_checked E env M k q p b i P f x n Setup Map Fetch B)].
  exists (2+m). intros d D. rewrite (Orders d ltac:(lia) order run Plan _ (State M n) (conj eq_refl B)).
  symmetry. exact (Turn n d ltac:(lia)).
Qed.

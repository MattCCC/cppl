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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition live_heap M (s : state) := memory s = M /\ below (next s) M.

Definition named_argument E sc env M e r :=
  drops_self env e = false /\ forall d j,
  act (fact_arg E sc env e) d (State M j) = Some (Returned (State M j) r).

Lemma named_constant : forall E sc env M e r,
  named_argument E sc env M e r -> constant_on (live_heap M) (fact_arg E sc env e).
Proof.
  intros * [_ Run]. exists r. intros d [N j] [Eq B]. cbn in Eq. subst. apply Run.
Qed.

Definition keeps_frame E M i vs :=
  forall d j t r, below j M ->
  kernel E i vs d (State M j) = Some (Returned t r) -> live_heap M t.

Lemma pure_keeps_frame : forall E M i vs P X,
  (forall j, below j M -> pure (kernel E i vs) M j P X) ->
  keeps_frame E M i vs.
Proof.
  intros * Body d j t r B Step. destruct (Body j B) as [o [[n End] Post]].
  specialize (End (d+n) ltac:(lia)).
  rewrite (kernel_deeper E i vs (State M j) d (d+n) _ ltac:(lia) Step) in End.
  injection End as <-. destruct Post as [Heap [Le _]].
  split; [exact Heap|exact (below_later _ _ _ B Le)].
Qed.

Lemma constant_start : forall A E M us (k : list rv -> exec A) d j t r,
  Forall passive_names us -> Forall (constant_on (live_heap M)) us -> below j M ->
  operands E false us k d (State M j) = Some (Returned t r) ->
  exists s, live_heap M s /\ in_turn false us k d s = Some (Returned t r).
Proof.
  intros * Names C B Step. pose proof (raw_return _ E us Names k d (State M j) t r Step) as Run.
  destruct (free false us).
  - destruct Run as (order & run & Plan & Run).
    assert (Live : live_heap M (NativeCxxOrderBridge.begun us (State M j))).
    { unfold NativeCxxOrderBridge.begun. destruct (interfere us).
      - exact (conj eq_refl (below_later _ _ _ B (Nat.le_succ_diag_r j))).
      - exact (conj eq_refl B). }
    exists (NativeCxxOrderBridge.begun us (State M j)). split; [exact Live|].
    rewrite <- (relative_order (live_heap M) A us order run Plan (constants_only _ _ C)
      ltac:(eapply Forall_impl; [apply constant_maintains|exact C]) k d _ Live).
    exact Run.
  - exists (State M j). split; [exact (conj eq_refl B)|exact Run].
Qed.

Lemma two_reads_preserve : forall E sc env M i x y a b,
  named_argument E sc env M x a -> named_argument E sc env M y b ->
  keeps_frame E M i [a;b] ->
  forall d j t r, below j M ->
  call_with_modes kernel_names kernel_global kernel_layout E kernel_tables
    (kernel E) sc env None i [x;y] d (State M j) = Some (Returned t r) -> live_heap M t.
Proof.
  intros * [One A] [Two B] Body d j t r Good Step.
  unfold call_with_modes in Step. cbn [argument_units] in Step.
  assert (C : Forall (constant_on (live_heap M)) (fact_args E sc env [x;y])).
  { unfold fact_args,call_roles. cbn [roles_in]. rewrite One,Two.
    constructor; [exact (named_constant E sc env M x a (conj One A))|].
    constructor; [exact (named_constant E sc env M y b (conj Two B))|constructor]. }
  destruct (constant_start _ E M (fact_args E sc env [x;y]) (kernel E i) d j t r
    (passive_arguments _ _ _ _ _ _ _ _ _) C Good Step) as [[N n] [[Eq Low] Run]].
  cbn in Eq,Low. subst N.
  unfold fact_args,call_roles in Run. cbn [roles_in] in Run. rewrite One,Two in Run. cbn [in_turn] in Run.
  apply chain_returned in Run as [s [v [Left More]]].
  apply chain_returned in More as [u [w [Right Last]]].
  change (act (fact_arg E sc env x) d (State M n) = Some (Returned s v)) in Left.
  rewrite A in Left. injection Left as <- <-.
  change (act (fact_arg E sc env y) d (State M n) = Some (Returned u w)) in Right.
  rewrite B in Right. injection Right as <- <-.
  exact (Body d n t r Low Last).
Qed.

Inductive premise_data M : premise_kind -> rv -> rv -> Prop :=
| BaseData : forall a b w s P, gives M a (V_int w s) -> gives M b (enc_of_prop P) ->
    fits_width w -> prop_fits P -> premise_data M BaseCase a b
| StepData : forall a b w s P, gives M a (V_int w s) -> gives M b (enc_of_prop P) ->
    fits_width w -> prop_fits P -> (int_ok w = true /\ s = false \/ w = 0 /\ s = true) ->
    premise_data M StepCase a b
| OpenData : forall a b T P Q,
    gives M a (VObj C_Exists [(F_binder,enc_ty T);(F_body,box (enc_of_prop P))]) ->
    gives M b (enc_of_prop Q) -> ty_fits T -> prop_fits P -> prop_fits Q ->
    premise_data M OpenCase a b.

Theorem premise_preserves : forall E M k a b, premise_data M k a b ->
  keeps_frame E M (premise_callee k) [a;b].
Proof.
  intros * Data. destruct Data.
  - eapply pure_keeps_frame. intros j Low. exact (induction_base_spec E a b w s P M j Low H H0 H1 H2).
  - eapply pure_keeps_frame. intros j Low. exact (induction_step_spec E a b w s P M j Low H H0 H1 H2 H3).
  - eapply pure_keeps_frame. intros j Low. exact (existential_premise_spec E a b T P Q M j Low H H0 H1 H2 H3).
Qed.

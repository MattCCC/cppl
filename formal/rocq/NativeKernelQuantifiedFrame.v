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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Inductive traversal_input M : traversal_mode -> place -> Prop :=
| LiftInput : forall b n, fetch M b = Some (V_index n) ->
    fits_index n -> traversal_input M LiftBody b
| ReplaceInput : forall b u, fetch M b = Some (enc_of_term u) ->
    term_fits u -> traversal_input M ReplaceBody b.

Definition quantified_frame env M k q :=
  exists a obj P b p i,
    cell_named env (quant_name q) a /\ fetch M a = Some (VPtr (Some obj)) /\
    fetch M (member obj F_body) = Some (box (enc_of_prop P)) /\ prop_fits P /\
    cell_named env (param_name k) b /\ traversal_input M k b /\ binder_cell env M k p i.

Lemma quantified_setup : forall env M k q, quantified_frame env M k q -> under_setup env M k q.
Proof.
  intros * (a & obj & P & b & p & i & Name & Ptr & Box & _ & Arg & _ & Cell).
  split.
  - exists a,obj,(enc_of_prop P). auto.
  - split;[now exists b|now exists p,i].
Qed.

Lemma recursive_frame : forall E M k a b P i,
  fetch M a = Some (enc_of_prop P) -> prop_fits P -> traversal_input M k b -> fits_index i ->
  keeps_frame E M (recursive_prop k) [RLoc a;RLoc b;RVal (V_index i)].
Proof.
  intros * Body Fit Input Index. destruct Input as [b n Get N|b u Get U].
  - eapply pure_keeps_frame. intros j Low.
    exact (shift_proposition_spec E (RLoc a) (RLoc b) (RVal (V_index i)) P n i M j
      Low Body Get eq_refl Fit N Index).
  - eapply pure_keeps_frame. intros j Low.
    exact (instantiate_proposition_spec E (RLoc a) (RLoc b) (RVal (V_index i)) P u i M j
      Low Body Get eq_refl Fit U Index).
Qed.

Lemma under_turn : forall E sc env M k q d n t a, under_setup env M k q ->
  act (fact_arg E sc env (under_call k q)) d (State M n) = Some (Returned t a) ->
  let us := under_prefix E sc env k q ++ [fact_arg E sc env (increment_call k)] in
  if free false us
  then exists order run, arranged rv us order run /\
    run (kernel E (recursive_prop k)) d (NativeCxxOrderBridge.begun us (State M n)) = Some (Returned t a)
  else in_turn false us (kernel E (recursive_prop k)) d (State M n) = Some (Returned t a).
Proof.
  intros * Setup Run. cbv zeta. rewrite <- (under_roles E sc env M k q Setup).
  exact (raw_return _ E _ (passive_arguments kernel_names kernel_global kernel_layout E
    kernel_tables (kernel E) sc env (under_args k q))
    (kernel E (recursive_prop k)) d (State M n) t a Run).
Qed.

Theorem under_preserves : forall E sc env M k q, quantified_frame env M k q ->
  forall d, 2 <= d -> maintains (live_heap M) (at_depth d (fact_arg E sc env (under_call k q))).
Proof.
  intros * Frame d D j [N n] t r [Eq B] Run. cbn in Eq. subst N.
  pose proof (under_turn E sc env M k q d n t r (quantified_setup _ _ _ _ Frame) Run) as Turn.
  destruct Frame as (a & obj & P & b & p & i & Name & Ptr & Box & Fit & Arg & Input & Cell).
  destruct (boxed_place E sc env M _ _ (enc_of_prop P)
    (quant_body_field E sc env M q a obj Name Ptr) Box) as [Keep [x [Fetch [_ Read]]]].
  pose proof (quant_parameter E sc env M k b Arg) as Named. destruct Named as [Drop Param].
  cbv zeta in Turn.
  set (us := under_prefix E sc env k q ++ [fact_arg E sc env (increment_call k)]) in Turn.
  assert (Ordered : exists m, below m M /\
    in_turn false us (kernel E (recursive_prop k)) d (State M m) = Some (Returned t r)).
  { destruct (free false us).
    - destruct Turn as (order & run & Plan & Turn).
      assert (Start : exists m, below m M /\ NativeCxxOrderBridge.begun us (State M n) = State M m).
      { unfold NativeCxxOrderBridge.begun. destruct (interfere us).
        - exists (S n). split; [exact (below_later _ _ _ B (Nat.le_succ_diag_r n))|reflexivity].
        - exists n. split; [exact B|reflexivity]. }
      destruct Start as [m [Low Same]]. rewrite Same in Turn.
      assert (One : at_most_one (live_heap M) (map (at_depth d) us)).
      { left. split.
        - exists (RLoc x). intros h [N' n'] [Eq' _]. cbn in Eq'. subst N'. exact (Read d n' D).
        - left. split; [|right; constructor].
          exact (freeze_read _ d _ (named_constant E sc env M _ _ (conj Drop Param))). }
      assert (Keeps : Forall (maintains (live_heap M)) us).
      { constructor; [exact Keep|]. constructor.
        - exact (constant_maintains _ _ (named_constant E sc env M _ _ (conj Drop Param))).
        - constructor; [exact (increment_preserves E sc env M k p i Cell)|constructor]. }
      exists m. split; [exact Low|].
      rewrite <- (relative_at_depth _ _ d _ _ _ Plan One Keeps (kernel E (recursive_prop k))
        (State M m) (conj eq_refl Low)).
      exact Turn.
    - exists n. split; [exact B|exact Turn]. }
  destruct Ordered as [m [Low Turn']]. unfold us in Turn'. clear Turn.
  unfold under_prefix,body_expr in Turn'. cbn [app in_turn] in Turn'.
  unfold chain at 1 in Turn'. rewrite (Read d m D) in Turn'.
  cbv beta iota zeta in Turn'. unfold chain at 1 in Turn'. rewrite Param in Turn'.
  cbv beta iota zeta in Turn'. apply chain_returned in Turn' as [u [v [Add Call]]].
  destruct (increment_return E sc env M k p i Cell d m u v Low Add)
    as [[Memory Bound] [h [_ [-> Ok]]]].
  destruct u as [U m']. cbn in Memory. subst U.
  exact (recursive_frame E M k x b P h Fetch Fit Input Ok d m' t r Bound Call).
Qed.

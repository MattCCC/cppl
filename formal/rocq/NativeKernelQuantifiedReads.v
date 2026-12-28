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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps NativeCxxOrderBridge.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition under_setup env M k q :=
  (exists a obj v, cell_named env (quant_name q) a /\ fetch M a = Some (VPtr (Some obj)) /\
    fetch M (member obj F_body) = Some (box v)) /\
  (exists b, cell_named env (param_name k) b) /\ exists p i, binder_cell env M k p i.

Definition body_expr q := EUn UDeref (EArrow (EId (quant_name q) []) "body").

Lemma quant_body_field : forall E sc env M q a obj,
  cell_named env (quant_name q) a -> fetch M a = Some (VPtr (Some obj)) ->
  named_argument E sc env M (EArrow (EId (quant_name q) []) "body") (RLoc (member obj F_body)).
Proof.
  intros * Name Ptr.
  exact (named_arrow_cell E sc env M (quant_name q) "body" F_body a obj
    ltac:(destruct q;discriminate) eq_refl eq_refl Name Ptr).
Qed.

Lemma quant_binder_field : forall E sc env M q a obj,
  cell_named env (quant_name q) a -> fetch M a = Some (VPtr (Some obj)) ->
  named_argument E sc env M (EArrow (EId (quant_name q) []) "binder") (RLoc (member obj F_binder)).
Proof.
  intros * Name Ptr.
  exact (named_arrow_cell E sc env M (quant_name q) "binder" F_binder a obj
    ltac:(destruct q;discriminate) eq_refl eq_refl Name Ptr).
Qed.

Definition under_prefix E sc env k q :=
  [fact_arg E sc env (body_expr q);fact_arg E sc env (EId (param_name k) [])].

Lemma quant_parameter : forall E sc env M k b, cell_named env (param_name k) b ->
  named_argument E sc env M (EId (param_name k) []) (RLoc b).
Proof. intros. apply named_cell;[destruct k;discriminate|assumption]. Qed.

Theorem under_reads : forall E sc env M k q, under_setup env M k q ->
  Forall (stable_read (live_heap M)) (under_prefix E sc env k q).
Proof.
  intros * [[a [obj [v [Name [Ptr Box]]]]] [[b B] _]].
  constructor.
  - exact (stable_boxed_place E sc env M _ _ v (quant_body_field E sc env M q a obj Name Ptr) Box).
  - constructor;[|constructor]. exact (stable_named E sc env M _ _ (quant_parameter E sc env M k b B)).
Qed.

Lemma under_roles : forall E sc env M k q, under_setup env M k q ->
  fact_args E sc env (under_args k q) =
  under_prefix E sc env k q ++ [fact_arg E sc env (increment_call k)].
Proof.
  intros * [_ [[b B] _]]. destruct (quant_parameter E sc env M k b B) as [Keep _].
  unfold fact_args,under_args,call_roles. cbn [roles_in]. rewrite Keep. reflexivity.
Qed.

Lemma under_last : forall E sc env k q,
  final_trial (under_prefix E sc env k q) (fact_arg E sc env (increment_call k)).
Proof. intros. destruct k,q; repeat constructor. Qed.

Definition raw_source E sc env i es :=
  call_with_modes kernel_names kernel_global kernel_layout E kernel_tables
    (kernel E) sc env None i es.

Theorem under_orders : forall E sc env M k q, under_setup env M k q ->
  let us := fact_args E sc env (under_args k q) in
  exists cutoff, forall d, cutoff <= d -> forall order run, arranged rv us order run ->
  forall j, below j M ->
    raw_source E sc env (recursive_prop k) (under_args k q) d (State M j) =
    run (kernel E (recursive_prop k)) d (begun us (State M j)).
Proof.
  intros * Setup us. destruct Setup as [A [B [p [i Cell]]]].
  assert (Ready : under_setup env M k q) by (split;[exact A|split;[exact B|now exists p,i]]).
  destruct (final_trial_orders rv E (live_heap M) _ _ (under_last E sc env k q)
    (under_reads E sc env M k q Ready) (increment_preserves E sc env M k p i Cell)) as [m Orders].
  exists m. intros d D order run Plan j Bound.
  change (operands E false us (kernel E (recursive_prop k)) d (State M j) =
    run (kernel E (recursive_prop k)) d (begun us (State M j))).
  unfold us in *. rewrite (under_roles E sc env M k q Ready) in Plan |- *.
  apply (Orders d D order run Plan (kernel E (recursive_prop k)) (State M j)).
  unfold live_heap, begun. destruct (interfere _); cbn [memory next];
    split; [reflexivity | eapply below_later; [exact Bound | lia] | reflexivity | exact Bound].
Qed.

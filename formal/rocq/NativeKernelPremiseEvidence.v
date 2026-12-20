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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition evidence_pointer k := match k with OpenCase => "opening" | _ => "induction" end.
Definition evidence_member k :=
  match k with BaseCase => "base" | StepCase => "step" | OpenCase => "consequence" end.
Definition evidence_key k :=
  match k with BaseCase => F_base | StepCase => F_step | OpenCase => F_consequence end.

Lemma evidence_field_resolves : forall k,
  intern kernel_names (evidence_member k) = Some (evidence_key k) /\
  member_of (evidence_member k) (reference_fields kernel_tables) = false.
Proof. intros []; split; reflexivity. Qed.

Definition arrow_arg k := EArrow (EId (evidence_pointer k) []) (evidence_member k).

Lemma read_evidence_field : forall E sc env M k addr obj,
  cell_named env (evidence_pointer k) addr -> fetch M addr = Some (VPtr (Some obj)) ->
  named_argument E sc env M (arrow_arg k) (RLoc (member obj (evidence_key k))).
Proof.
  intros * Name Ptr.
  assert (Diff : evidence_pointer k <> "std::is_same_v") by (destruct k; discriminate).
  destruct (named_cell E sc env M _ _ Diff Name) as [_ Eval].
  destruct (evidence_field_resolves k) as [Field Ref].
  split; [reflexivity|]. intros d n.
  unfold arrow_arg,fact_arg,argument_role in *. cbn [operand_of act] in *. rewrite eval_arrow.
  unfold chain at 1. rewrite Eval,Field,Ref.
  cbv beta iota zeta delta [arrow read load memory chain pointee NativeCxxMachine.ret].
  rewrite Ptr. cbv beta iota zeta. now rewrite Ptr.
Qed.

Definition boxed_evidence env M k := exists addr obj v,
  cell_named env (evidence_pointer k) addr /\ fetch M addr = Some (VPtr (Some obj)) /\
  fetch M (member obj (evidence_key k)) = Some (box v).

Lemma evidence_read : forall E sc env M k, boxed_evidence env M k ->
  let u := fact_arg E sc env (premise_evidence k) in
  maintains (live_heap M) u /\ forall d, 2 <= d -> constant_on (live_heap M) (at_depth d u).
Proof.
  intros E sc env M k [addr [obj [v [Name [Ptr Box]]]]] u.
  destruct (read_evidence_field E sc env M k addr obj Name Ptr) as [_ Field].
  destruct (live_box_location E M _ _ Box) as [q [_ [_ Read]]].
  assert (Equation : forall d n, act u d (State M n) =
    dereference (kernel E) (stars kernel_tables) (RLoc (member obj (evidence_key k))) d (State M n)).
  { intros d n. unfold u,premise_evidence,fact_arg,argument_role.
    cbn [operand_of act]. rewrite eval_unary. unfold chain at 1.
    unfold arrow_arg,evidence_pointer,evidence_member,fact_arg,argument_role in Field.
    cbn [operand_of act] in Field. now rewrite Field. }
  split.
  - intros d [N j] t a [Eq Bound] Step. cbn in Eq. subst N. rewrite Equation in Step.
    assert (Stable : forall p, observes (kernel E (box_member "Box::operator*") [RLoc p])).
    { intros p h s t' r Run. exact (proj1 (box_reads E h) p h s t' r Run). }
    rewrite (dereference_location (kernel E) Stable _ d _ _ _ Step). now split.
  - intros d Size. exists (RLoc q). intros j [N m] [Eq _]. cbn in Eq. subst N.
    cbn [at_depth act]. rewrite Equation. exact (Read d m Size).
Qed.

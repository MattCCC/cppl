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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Freeze only the evaluation depth. State is still threaded in the
   selected order, so only heap-relative reads may commute. *)
Definition at_depth d (u : operand) :=
  Operand (kind u) (fun _ => act u d) (spent u).

Lemma frozen_turn : forall A d us (k : list rv -> exec A) s,
  in_turn false (map (at_depth d) us) k d s = in_turn false us k d s.
Proof.
  intros A d us. induction us as [|u us IH]; intros k s; [reflexivity|].
  cbn [map in_turn at_depth act]. unfold chain at 1 2.
  destruct (act u d s) as [[t r| | |]|]; try reflexivity. apply IH.
Qed.

Lemma frozen_plan : forall A d us order run, arranged A us order run ->
  exists run', arranged A (map (at_depth d) us) (map (at_depth d) order) run' /\
    forall k s, run' k d s = run k d s.
Proof.
  intros A d us order run Plan. induction Plan as [|left u right rest run Pick [run' [New Same]]].
  - exists (fun k => k []). split; [constructor|reflexivity].
  - rewrite map_app in New. rewrite map_app. cbn [map].
    eexists. split; [exact (choose_argument A _ _ _ _ _ New)|].
    intros k s. cbn [at_depth act]. rewrite length_map. unfold chain at 1 2.
    destruct (act u d s) as [[t r| | |]|]; try reflexivity. apply Same.
Qed.

Theorem relative_at_depth : forall A P d us order run, arranged A us order run ->
  at_most_one P (map (at_depth d) us) -> Forall (maintains P) us ->
  forall k s, P s -> run k d s = in_turn false us k d s.
Proof.
  intros * Plan One All k s Good. destruct (frozen_plan _ d _ _ _ Plan) as [run' [New Same]].
  rewrite <- Same, <- frozen_turn. apply (relative_order _ _ _ _ _ New One); [|exact Good].
  clear New One Same Plan. induction All; cbn [map]; constructor; auto.
  intros j a b r At Run. exact (H d a b r At Run).
Qed.

Lemma freeze_read : forall P d u, constant_on P u -> constant_on P (at_depth d u).
Proof. intros * [r Run]. exists r. intros j s Good. exact (Run d s Good). Qed.

(* The two executions may agree only on states that persist between
   operands. Transport an arrangement by position, including duplicate
   operands and exceptional exits. *)
Lemma relative_slots : forall A (P : state -> Prop) vs order run,
  arranged A vs order run -> forall us,
  Forall2 (fun u v => forall d s, P s -> act u d s = act v d s) us vs ->
  Forall (maintains P) us ->
  exists original raw, arranged A us original raw /\
    forall k d s, P s -> run k d s = raw k d s.
Proof.
  intros * Plan. induction Plan as [|l v r rest run Pick IH]; intros us Pairs Keep.
  - inversion Pairs; subst. exists [], (fun k => k []). split; [constructor|reflexivity].
  - apply Forall2_app_inv_r in Pairs as (before & tail & Left & Right & ->).
    inversion Right as [|u w after t Step Remaining]; subst.
    apply Forall_app in Keep as [Head More]. apply Forall_cons_iff in More as [Hold Tail].
    destruct (IH _ (Forall2_app Left Remaining) (proj2 (Forall_app _ _ _) (conj Head Tail)))
      as (src & orig & Taken & Same).
    do 2 eexists. split; [exact (choose_argument A before u after src orig Taken)|].
    intros k d s Live. rewrite (Forall2_length Left).
    unfold chain at 1 2. rewrite <- (Step d s Live).
    destruct (act u d s) as [[q x| | |]|] eqn:StepU; try reflexivity.
    exact (Same _ d q (Hold d s q x Live StepU)).
Qed.

Theorem relative_return : forall E sc env M n i es t r, below n M ->
  let us := fact_args E sc env es in
  Forall (maintains (live_heap M)) us ->
  (exists bound, forall d, bound <= d -> at_most_one (live_heap M) (map (at_depth d) us)) ->
  ends (call_with_modes kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
    sc env None i es) (State M n) (Returned t r) ->
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run ->
      ends (run (kernel E i)) (if free false us then NativeCxxOrderBridge.begun us (State M n)
        else State M n) (Returned t r).
Proof.
  intros * B us Keep [cutoff One] [d Source] order Perm. split; [now apply every_order|].
  intros run Plan. exists (cutoff+d). intros j Le.
  specialize (Source j ltac:(lia)). unfold call_with_modes in Source. cbn [argument_units] in Source.
  pose proof (raw_return _ E us (passive_arguments _ _ _ _ _ _ _ _ _) _ _ _ _ _ Source) as Run.
  destruct (free false us).
  - destruct Run as (order' & run' & Plan' & Run).
    assert (Start : live_heap M (NativeCxxOrderBridge.begun us (State M n))).
    { unfold NativeCxxOrderBridge.begun. destruct (interfere us).
      - exact (conj eq_refl (below_later _ _ _ B (Nat.le_succ_diag_r n))).
      - exact (conj eq_refl B). }
    rewrite (relative_at_depth _ _ j _ _ _ Plan (One j ltac:(lia)) Keep (kernel E i) _ Start).
    rewrite <- (relative_at_depth _ _ j _ _ _ Plan' (One j ltac:(lia)) Keep (kernel E i) _ Start).
    exact Run.
  - rewrite (relative_at_depth _ _ j _ _ _ Plan (One j ltac:(lia)) Keep (kernel E i) (State M n) (conj eq_refl B)).
    exact Run.
Qed.

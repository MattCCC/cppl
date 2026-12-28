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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelNestedLast NativeKernelQuantifiedSafety NativeKernelQuantifiedConstruction NativeKernelQuantifiedOverflow NativeKernelQuantifiedConstructors NativeKernelQuantifiedMap NativeKernelCheckedChain NativeKernelQuantifiedInvocation NativeKernelQuantifiedExits NativeKernelQuantifiedPartition NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


(* The nested call with its operands in the order run, from the state the
   group begins them in. *)
Definition ordered_body E sc env k q (run : evaluation rv) :=
  Operand Action (fun d s => run (kernel E (recursive_prop k)) d
    (NativeCxxOrderBridge.begun (fact_args E sc env (under_args k q)) s)) [].

Definition ordered_quantifier_args E sc env k q run :=
  quantify_prefix E sc env q ++ [ordered_body E sc env k q run].

Lemma body_agreement : forall E sc env M k q, quantified_frame env M k q ->
  forall order run, arranged rv (fact_args E sc env (under_args k q)) order run ->
  child_agreement (live_heap M) (fact_arg E sc env (under_call k q)) (ordered_body E sc env k q run).
Proof.
  intros * Frame order run Plan. pose proof (quantified_setup _ _ _ _ Frame) as Ready.
  destruct (under_orders E sc env M k q Ready) as [m Orders].
  exists (2+m). intros d D [N j] [Eq B]. cbn in Eq. subst N.
  transitivity (raw_source E sc env (recursive_prop k) (under_args k q) d (State M j)).
  - exact (prepared_under E sc env M k q Frame d j ltac:(lia) B).
  - exact (Orders d ltac:(lia) order run Plan j B).
Qed.

Lemma ordered_body_trial : forall E sc env k q run,
  final_trial (quantify_prefix E sc env q) (ordered_body E sc env k q run).
Proof. intros. destruct q; repeat constructor. Qed.

Theorem independent_quantifiers : forall E sc env M k q, quantified_frame env M k q ->
  forall child_order child, arranged rv (fact_args E sc env (under_args k q)) child_order child ->
  exists cutoff, forall d, cutoff <= d -> forall order run,
    arranged rv (ordered_quantifier_args E sc env k q child) order run ->
    forall n, below n M ->
      raw_source E sc env (quantify_id q) (quantify_args k q) d (State M n) =
      run (kernel E (quantify_id q)) d
        (NativeCxxOrderBridge.begun (fact_args E sc env (quantify_args k q)) (State M n)).
Proof.
  intros * Frame child_order child Plan.
  pose proof (quantified_setup _ _ _ _ Frame) as Ready.
  destruct (independent_last rv E (live_heap M) 2 _ _ _
    (quantify_last E sc env k q) (ordered_body_trial E sc env k q child)
    (binder_read E sc env M k q Ready) (under_preserves E sc env M k q Frame)
    (body_agreement E sc env M k q Frame child_order child Plan)) as [m Same].
  exists m. intros d D order run Outer n B.
  exact (Same d D order run Outer (kernel E (quantify_id q)) (State M n) (live_begun M _ n B)).
Qed.

Theorem independent_checked : forall E sc env M k q p b i P f t T n,
  nested_setup env M k q p b i P -> traversal_map M b k f -> binder_type env M q t T ->
  below n M -> forall child_order child,
  arranged rv (fact_args E sc env (under_args k q)) child_order child ->
  forall order run, arranged rv (ordered_quantifier_args E sc env k q child) order run ->
  checked_run (run (kernel E (quantify_id q)))
    M n (quantified_value q T f i P) enc_of_prop prop_fits.
Proof.
  intros * Setup Map Ty B child_order child Inner order run Outer.
  pose proof (nested_ready_frame _ _ _ _ _ _ _ _ Setup) as Frame.
  pose proof (quantified_setup _ _ _ _ Frame) as Ready.
  destruct (body_agreement E sc env M k q Frame child_order child Inner) as [a Agree].
  destruct (quantify_last E sc env k q) as [_ [_ [_ Clean]]].
  destruct (stable_list _ _ (binder_read E sc env M k q Ready)) as [r Reads].
  destruct (final_trial_turn rv (live_heap M) (2+a) (quantify_prefix E sc env q)
    (ordered_body E sc env k q child) (binder_read E sc env M k q Ready)
    (fun d D => child_maintains (live_heap M) d _ _ (Agree d ltac:(lia))
      (under_preserves E sc env M k q Frame d ltac:(lia)))) as [m Orders].
  eapply checked_tail; [|exact (construct_checked E sc env M k q p b i P f t T n Setup Map Ty B)].
  exists (r+m+a+2). intros d D.
  rewrite (Orders d ltac:(lia) order run Outer (kernel E (quantify_id q)) (State M n) (conj eq_refl B)).
  rewrite <- (prefix_replacement rv _ (fact_arg E sc env (under_call k q)) _ d (State M n)
    (harmless_stable (live_heap M) d (State M n) _ (conj eq_refl B) Clean (Reads d ltac:(lia)))
    (Agree d ltac:(lia) (State M n) (conj eq_refl B))).
  symmetry. exact (quantify_in_turn E sc env M k q t T n d Ty).
Qed.

(* Choose the nested parameter order independently of whether the binder
   is copied first or last. Its copy may fail before the child is called. *)
Theorem independent_prepared : forall E sc env M k q p b i P f t T n,
  nested_setup env M k q p b i P -> traversal_map M b k f -> binder_type env M q t T ->
  below n M ->
  let ws := prepared (value_unit E kernel_layout) (under_modes k) (fact_args E sc env (under_args k q)) in
  forall child_order, Permutation child_order ws ->
    (exists child, arranged rv ws child_order child) /\
    forall child, arranged rv ws child_order child ->
    let us := statement_pair E C_Type
      (fact_arg E sc env (EArrow (EId (quant_name q) []) "binder")) (ordered_body E sc env k q child) in
    let result := quantified_value q T f i P in
    checked_run (operands E false us (kernel E (quantify_id q))) M n result enc_of_prop prop_fits /\
    all_orders us (kernel E (quantify_id q))
      (returns M n (computes result enc_of_prop prop_fits)) (returns M n (overflows result))
      (NativeCxxOrderBridge.begun us (State M n)).
Proof.
  intros * Setup Map Ty B ws child_order Order. split; [now apply every_order|].
  intros child Plan us result.
  pose proof (nested_ready_frame _ _ _ _ _ _ _ _ Setup) as Frame.
  destruct (under_argument_units E sc env M k q (quantified_setup _ _ _ _ Frame))
    as (_ & _ & Same & _).
  assert (Child : forall j, n <= j ->
    checked_run (act (ordered_body E sc env k q child)) M j (under_value f i P) enc_of_prop prop_fits).
  { intros j Le. pose proof (below_later _ _ _ B Le) as Fresh.
    eapply checked_tail; [|exact (under_checked E sc env M k q p b i P f j Setup Map Fresh)].
    exists 2. intros d D.
    pose proof (proj2 (prepared_under_runs E sc env M k q Frame d j D Fresh) _ _ Plan) as Run.
    unfold NativeCxxOrderBridge.begun in Run. rewrite Same in Run. exact Run. }
  pose proof (fun j (Le : n <= j) => quantify_child E sc env M q i P f t T j
    (ordered_body E sc env k q child) Ty (below_later _ _ _ B Le) eq_refl
    (fun h L => Child h (Nat.le_trans _ _ _ Le L))) as Schedules.
  split; [exact (proj1 (Schedules n (le_n n)))|].
  destruct (begun_state us M n) as (j & -> & Le). intros order Perm.
  destruct (proj2 (Schedules j Le) order Perm) as [Exists All]. split; [exact Exists|].
  intros run Pick. exact (pure_later _ _ _ _ _ _ _ Le (All run Pick)).
Qed.

Theorem independent_plans : forall E sc env k q child_order,
  Permutation child_order (fact_args E sc env (under_args k q)) ->
  exists child, arranged rv (fact_args E sc env (under_args k q)) child_order child /\
    forall order, Permutation order (ordered_quantifier_args E sc env k q child) ->
      exists run, arranged rv (ordered_quantifier_args E sc env k q child) order run.
Proof.
  intros * Perm. destruct (every_order rv _ _ Perm) as [child Plan].
  exists child. split;[exact Plan|]. intros. now apply every_order.
Qed.

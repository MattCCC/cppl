From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeTypeAdmission NativeKernelIntegerMethod IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelConditionGoals NativeKernelConditionChildren NativeKernelConditionFields NativeKernelRemainingChecks NativeKernelPairPartition NativeKernelIndependentPair NativeKernelPairedResults NativeKernelConnectiveOrders NativeKernelTraversalEquality NativeKernelTraversalChoices NativeKernelPairedTraversal NativeKernelUnchangedArguments NativeKernelTraversalReads NativeKernelCheckedPair NativeKernelCheckedOperands NativeKernelConnectiveConstructors NativeKernelConnectiveSites NativeKernelQuantifiedPublication NativeKernelQuantifiedRefinement NativeKernelIndependentQuantifiers NativeKernelNestedLast NativeKernelQuantifiedSafety NativeKernelQuantifiedConstruction NativeKernelQuantifiedOverflow NativeKernelQuantifiedConstructors NativeKernelQuantifiedMap NativeKernelCheckedChain NativeKernelQuantifiedInvocation NativeKernelQuantifiedExits NativeKernelQuantifiedPartition NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
From CppL Require Import NativeKernelRightReads NativeKernelMotiveOrders NativeKernelCleanActions NativeKernelSpendingOrders NativeKernelCheckOutcomes NativeKernelCheckPartition NativeKernelCheckPlans NativeKernelCheckedModes NativeKernelCheckedPosts NativeKernelCheckedExits NativeKernelAllSiteCases NativeKernelReturningSites NativeKernelComparisonExits NativeKernelComparisonRuns NativeKernelConversionSupply NativeKernelComparisonSites NativeKernelComparisonPlans NativeKernelCheckExits NativeKernelPredicateRuns NativeKernelClassifiedSites NativeKernelCondition NativeKernelPredicateDispatch NativeKernelPredicateSites NativeKernelNanPartition NativeKernelEqualityExits NativeKernelEqualitySchedules NativeKernelCheckedOperands.
From CppL Require Import NativeKernelMotiveExact NativeKernelPredictedCalls NativeKernelConditionObject NativeKernelCheckPayloads NativeKernelSelectOrders NativeKernelSelectInputs NativeKernelSelectConstructor NativeKernelFieldInitializers NativeKernelPredicateLiteral NativeKernelDynamicSchedule NativeKernelDynamicParts NativeKernelNanLocals NativeKernelScaleSites NativeKernelNanSites NativeKernelNanTests NativeKernelNanPlans NativeKernelNanCases NativeKernelPredicatePartition NativeKernelScalePartition NativeKernelPredicateSelection.
From CppL Require Import NativeKernelMotivePrediction.
From CppL Require Import NativeKernelOuterPrediction.
From CppL Require Import NativeKernelPlanPrediction.
From CppL Require Import NativeKernelScanInputs.
From CppL Require Import NativeKernelRowInputs.
From CppL Require Import NativeKernelClassifiedInputs NativeKernelBitSites NativeKernelBitScope NativeKernelBracedInteger NativeKernelRowEqualitySites NativeKernelRowEqualityNames NativeKernelBracedEquality NativeKernelNegationEquality NativeKernelDivisionEquality NativeKernelRemainingFive NativeKernelConversionPlans NativeKernelEqualityPartition.
From CppL Require Import NativeKernelExpressionInputs.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.



Lemma cast_comparison_arguments : forall E sc env M n p a F w s,
  below n M -> comparison_scope sc -> monotone_input env M p a F w s ->
  factory_inputs E sc env M n nan_id monotone_arguments
    (RVal (enc_of_prop (monotone_prop F w s))).
Proof.
  intros * B Scope (Read & Clear & W & Name & Get & Clean).
  destruct (comparison_operations _ Scope) as (Cast & Le & _ & Less).
  pose proof (less_plan E sc env M n p F B 14 a w s W Name Get Clean Less) as L.
  pose proof (compare_plan E sc env M n p F B Read Clear Cast 13 Le) as R.
  refine (implied_inputs E sc env M n p F 16 (true_expr less_expr) (true_expr compare_expr)
    (FloatFacts.is1 (less_term w s)) (FloatFacts.is1 (compare_term F)) B Read _ _).
  - refine (dynamic_build E sc env M n p F 15 _ [less_expr] _ _ B Read eq_refl
      (BuildTrue F (less_term w s)) _). constructor;[exact L|constructor].
  - refine (dynamic_build E sc env M n p F 15 _ [compare_expr] _ _ B Read eq_refl
      (BuildTrue F (compare_term F)) _). constructor;[exact R|constructor].
Qed.

Lemma trunc_comparison_arguments : forall E sc env M n p a F w s,
  below n M -> comparison_scope sc -> trunc_input env M p a F w s ->
  factory_inputs E sc env M n equation_id round_trip_arguments (RVal (enc_of_prop (round_trip_prop F w s))).
Proof.
  intros * B Scope (Read & Clear & W & Name & Get).
  destruct (comparison_operations _ Scope) as (Cast & _ & Trunc & _).
  destruct (trunc_plan E sc env M n p F B Read Clear Cast 15 a w s W Name Get Trunc) as [Fit T].
  destruct (dynamic_index E sc env M n p F 16 0%Z B eq_refl) as [Size V].
  exists [RLoc a;RVal (enc_of_term (trunc_term F w s));RVal (enc_of_term (Var 0))].
  split;[|exact (equality_factory E M n a (TInt w s) (trunc_term F w s) (Var 0) B Get W Fit Size)].
  apply (planned_inputs E sc env M n F 16).
  constructor;[apply planned_name;exact (cell_supplies E sc env M n "t" a ltac:(discriminate) Name)|].
  constructor;[exact T|]. constructor;[exact V|constructor].
Qed.

Theorem comparison_site_inputs : forall id f i es E env M n F P,
  In (id,f) kernel_functions -> In (i,es) (comparison_sites id f) ->
  below n M -> comparison_input env M F i es P ->
  factory_inputs E (scope_of f) env M n i es (RVal (enc_of_prop P)).
Proof.
  intros * Owner Site B Input. pose proof (comparison_resolves _ _ _ Owner Site) as Scope.
  clear Site. destruct Input as [p a w s Frame|p t w s Frame].
  - exact (cast_comparison_arguments E _ _ _ _ p a F w s B Scope Frame).
  - exact (trunc_comparison_arguments E _ _ _ _ p t F w s B Scope Frame).
Qed.

Theorem checked_outer_prediction : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  below n M -> comparison_ready id f i es env M ->
  outer_prediction E f env M n i es.
Proof.
  intros * Owner Site B [[[Early|[Copy|[F [Entry Inputs]]]]|[Entry [F [P Inputs]]]]|[Entry [F [P Inputs]]]].
  - exact (first_checked_prediction id f i es E env M n Owner Site B Early).
  - exact (copied_prediction id f i es E env M n Owner B Copy).
  - destruct (nan_site_inputs id f i es E env M n F Owner Entry B Inputs) as [r Ready].
    exact (factory_prediction E f env M n i es r Ready n (le_n n)).
  - exact (factory_prediction E f env M n i es _
      (equality_site_inputs id f i es E env M n F P Owner Entry B Inputs) n (le_n n)).
  - exact (factory_prediction E f env M n i es _
      (comparison_site_inputs id f i es E env M n F P Owner Entry B Inputs) n (le_n n)).
Qed.

(* Both kinds of evidence give a common observation after a successful
   source evaluation. The fresh-cell counters may differ.
   A storage exception is retained with its exact machine state. *)
Inductive replay_exit (t : state) (r : rv) : outcome state rv -> Prop :=
| ReplayValue : forall u, memory u = memory t -> replay_exit t r (Returned u r)
| ReplayStorage : forall u e, memory u = memory t -> only_allocation e -> replay_exit t r (Raised u e).

Definition replayed t r s (m : exec rv) :=
  exists o, ends m s o /\ replay_exit t r o.

Theorem replay_exits : forall t r s m, replayed t r s m ->
  forall result, ends m s result -> replay_exit t r result.
Proof.
  intros * [o [[h Run] Good]] result [d End].
  specialize (Run (h+d) ltac:(lia)). rewrite (End (h+d) ltac:(lia)) in Run.
  injection Run as ->. exact Good.
Qed.

Lemma replay_source : forall m s t r, ends m s (Returned t r) -> replayed t r s m.
Proof. intros. exists (Returned t r). split;[assumption|constructor;reflexivity]. Qed.

Theorem replay_prediction : forall m k M j p t r,
  predicted_call M j p m -> predicted_call M j p k ->
  ends m (State M j) (Returned t r) -> replayed t r (State M j) k.
Proof.
  intros * Source Choice Done.
  destruct (predict_result _ _ _ _ _ _ Source Done) as [Mem [_ ->]].
  destruct Choice as [[u y|u e| |] [End Post]];try contradiction.
  - destruct Post as [Heap [_ Value]]. unfold predicts in Value. injection Value as ->.
    exists (Returned u y). split;[exact End|constructor;congruence].
  - destruct Post as [Heap [_ [Alloc|[_ Bad]]]];[|discriminate].
    exists (Raised u e). split;[exact End|constructor;congruence].
Qed.

Theorem replay_outer : forall E f env M j i es,
  outer_prediction E f env M j i es ->
  forall t r, ends (row_source E f env i es) (State M j) (Returned t r) ->
  forall m, outer_choice E f env i es m -> replayed t r (State M j) m.
Proof.
  intros * [p Runs] t r Done m Plan.
  exact (replay_prediction _ _ _ _ _ _ _ (Runs _ (or_introl eq_refl)) (Runs m Plan) Done).
Qed.

(* The old permutation theorem is about operand actions.  Initializing a parameter
   can copy, move or convert before dispatch.  Keep the raw experiment explicit,
   with the real evaluator as the action of each operand and of the callee. *)
Definition raw_row_source E f env i es :=
  operands E false (entry_roles E (kernel E) f env es) (kernel E i).

Definition raw_choice E f env i es (m : exec rv) :=
  m = raw_row_source E f env i es \/
  exists order run, arranged rv (entry_roles E (kernel E) f env es) order run /\
    m = NativeCxxOrderBridge.begun_run (entry_roles E (kernel E) f env es) run (kernel E i).

Lemma raw_occurs : forall E f env i es s t r,
  ends (raw_row_source E f env i es) s (Returned t r) ->
  exists order run, arranged rv (entry_roles E (kernel E) f env es) order run /\
    ends (NativeCxxOrderBridge.begun_run (entry_roles E (kernel E) f env es) run (kernel E i))
      s (Returned t r).
Proof.
  intros * [h End]. set (us := entry_roles E (kernel E) f env es).
  destruct (free false us) eqn:Free.
  - destruct (NativeCxxOrderBridge.operands_arranged rv E us (kernel E i) s
      (proj1 (NativeCxxOrderBridge.free_unspent _) Free)) as (order & run & Plan & Eq).
    exists order,run. split;[exact Plan|]. exists h. intros d Ge.
    unfold NativeCxxOrderBridge.begun_run,NativeCxxOrderBridge.started. rewrite Free,<- Eq. apply End,Ge.
  - exists us,(in_turn false us). split; [apply source_order|]. exists h. intros d Ge.
    unfold NativeCxxOrderBridge.begun_run,NativeCxxOrderBridge.started. rewrite Free.
    pose proof (raw_return _ E us (passive_arguments kernel_names kernel_global kernel_layout E
      kernel_tables (kernel E) (scope_of f) env es) (kernel E i) d s t r (End d Ge)) as Run.
    rewrite Free in Run. exact Run.
Qed.

Lemma raw_prediction : forall E f env M j i es,
  outer_prediction E f env M j i es ->
  forall t r, ends (raw_row_source E f env i es) (State M j) (Returned t r) ->
  forall m, raw_choice E f env i es m -> replayed t r (State M j) m.
Proof.
  intros * [p Runs] t r Done m [->|Plan];[exact (replay_source _ _ _ _ Done)|].
  destruct (raw_occurs _ _ _ _ _ _ _ _ Done) as (order & run & Arr & End).
  exact (replay_prediction _ _ _ _ _ _ _
    (Runs _ (or_intror (ex_intro _ order (ex_intro _ run (conj Arr eq_refl)))))
    (Runs _ (or_intror Plan)) End).
Qed.

Theorem ordered_replay : forall E f env M j i es,
  returned_in_order E f env M j i es ->
  forall t r, ends (raw_row_source E f env i es) (State M j) (Returned t r) ->
  forall m, raw_choice E f env i es m -> replayed t r (State M j) m.
Proof.
  intros * Orders t r Source m [->|(order & run & Plan & ->)];apply replay_source.
  - exact Source.
  - exact (proj2 (NativeCxxOrderBridge.begun_ends rv (entry_roles E (kernel E) f env es) run
        (kernel E i) (State M j) (Returned t r))
      (proj2 (Orders t r Source order (arrangement_permutation _ _ _ _ Plan)) run Plan)).
Qed.

Theorem predicted_plan_replay : forall E f env M j i es mode,
  plan_prediction E f env M j i es mode ->
  forall t r, ends (row_source E f env i es) (State M j) (Returned t r) ->
  forall m, checked_plan E f env i es mode m -> replayed t r (State M j) m.
Proof.
  intros * [p Runs] t r Source m Plan.
  exact (replay_prediction _ _ _ _ _ _ _ (Runs _ (proj1 (coverage_complete E f env i es mode)))
    (Runs m Plan) Source).
Qed.

Theorem replay_memory : forall t r s m, replayed t r s m ->
  forall u y, ends m s (Returned u y) -> memory u = memory t /\ y = r.
Proof.
  intros * Good u y Done.
  pose proof (replay_exits _ _ _ _ Good _ Done) as R. inversion R;subst;auto.
Qed.

Theorem replay_allocation : forall t r s m, replayed t r s m ->
  forall u e, ends m s (Raised u e) -> memory u = memory t /\ only_allocation e.
Proof.
  intros * Good u e Done.
  pose proof (replay_exits _ _ _ _ Good _ Done) as R. inversion R;subst;auto.
Qed.

Theorem replay_defined : forall t r s m, replayed t r s m ->
  ~ ends m s Undefined /\ ~ ends m s Terminated.
Proof.
  intros * Good. split;intro Done;pose proof (replay_exits _ _ _ _ Good _ Done) as R;inversion R.
Qed.

Theorem replay_has_exit : forall t r s m, replayed t r s m ->
  (exists u, memory u = memory t /\ ends m s (Returned u r)) \/
  (exists u e, memory u = memory t /\ only_allocation e /\ ends m s (Raised u e)).
Proof.
  intros * [o [Done Good]]. destruct Good as [u Same|u e Same Storage].
  - left. exists u. now split.
  - right. exists u,e. auto.
Qed.

Lemma replay_pair : forall t r s m k, replayed t r s m -> replayed t r s k ->
  forall u v x y, ends m s (Returned u x) -> ends k s (Returned v y) ->
    x = y /\ memory u = memory v.
Proof.
  intros * A B u v x y Left Right.
  destruct (replay_memory _ _ _ _ A _ _ Left).
  destruct (replay_memory _ _ _ _ B _ _ Right). split;congruence.
Qed.

(* The two occurrence classes are counted with multiplicity. A signature
   can occur in more than one place. Retain the class in the premise. *)
Definition recorded_site id f i es env st :=
  returning_ready id f i es env st \/
  (In (i,es) (comparison_class id f) /\ comparison_ready id f i es env (memory st)).

Lemma recorded_member : forall id f i es env st,
  recorded_site id f i es env st -> In (i,es) (body_sites f).
Proof.
  intros * [Earlier|[New Ready]];apply (proj2 (NativeKernelReturningSites.classified_member id f (i,es))).
  - left. exact (returning_member id f i es env st Earlier).
  - now right.
Qed.

Definition argument_replay E f env M n i es :=
  forall t r, ends (raw_row_source E f env i es) (State M n) (Returned t r) ->
    forall m, raw_choice E f env i es m -> replayed t r (State M n) m.

Theorem every_direct_site : forall id f i es,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  (In (i,es) (returning_calls id f) /\
    forall E env M j, below j M -> returning_ready id f i es env (State M j) ->
      argument_replay E f env M j i es) \/
  (In (i,es) (comparison_class id f) /\
    forall E env M j, below j M -> comparison_ready id f i es env M ->
      argument_replay E f env M j i es).
Proof.
  intros * Owner Site. destruct (all_site_cases id f i es Owner Site) as [[R Orders]|[C _]].
  - left. split;[exact R|]. intros E env M j B Ready.
    exact (ordered_replay _ _ _ _ _ _ _ (Orders E env M j B Ready)).
  - right. split;[exact C|]. intros E env M j B Ready.
    exact (raw_prediction _ _ _ _ _ _ _ (checked_outer_prediction id f i es E env M j Owner Site B Ready)).
Qed.

Theorem site_replay : forall id f i es E env M n,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  argument_replay E f env M n i es.
Proof.
  intros * Owner Fresh [Returns|[Member Ready]].
  - refine (ordered_replay E f env M n i es _). intros t r.
    exact (returning_order id f i es Owner E env M n t r Fresh Returns).
  - pose proof (proj2 (NativeKernelReturningSites.classified_member id f (i,es)) (or_intror Member)) as Site.
    exact (raw_prediction _ _ _ _ _ _ _ (checked_outer_prediction id f i es E env M n Owner Site Fresh Ready)).
Qed.

Theorem every_permutation : forall id f i es E env M n t r,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  ends (raw_row_source E f env i es) (State M n) (Returned t r) ->
  let us := entry_roles E (kernel E) f env es in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run ->
      replayed t r (State M n) (NativeCxxOrderBridge.begun_run us run (kernel E i)).
Proof.
  intros * Owner Fresh Ready Done us order Perm. split;[now apply every_order|].
  intros run Plan.
  apply (site_replay id f i es E env M n Owner Fresh Ready t r Done).
  right. exists order,run. now split.
Qed.

Theorem site_value : forall id f i es E env M n t r,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  ends (raw_row_source E f env i es) (State M n) (Returned t r) ->
  let us := entry_roles E (kernel E) f env es in
  forall order run, arranged rv us order run ->
  forall u y, ends (NativeCxxOrderBridge.begun_run us run (kernel E i)) (State M n) (Returned u y) ->
    memory u = memory t /\ y = r.
Proof.
  intros * Owner Fresh Input End us order run Plan u y Result.
  pose proof (every_permutation id f i es E env M n t r Owner Fresh Input End order
    (arrangement_permutation _ _ _ _ Plan)) as All.
  exact (replay_memory _ _ _ _ (proj2 All run Plan) u y Result).
Qed.

Theorem site_exception : forall id f i es E env M n t r,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  ends (raw_row_source E f env i es) (State M n) (Returned t r) ->
  let us := entry_roles E (kernel E) f env es in
  forall order run, arranged rv us order run ->
  forall u e, ends (NativeCxxOrderBridge.begun_run us run (kernel E i)) (State M n) (Raised u e) ->
    memory u = memory t /\ only_allocation e.
Proof.
  intros * Owner Fresh Input End us order run Plan u e Result.
  pose proof (every_permutation id f i es E env M n t r Owner Fresh Input End order
    (arrangement_permutation _ _ _ _ Plan)) as All.
  exact (replay_allocation _ _ _ _ (proj2 All run Plan) u e Result).
Qed.

Theorem site_defined : forall id f i es E env M n t r,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  ends (raw_row_source E f env i es) (State M n) (Returned t r) ->
  let us := entry_roles E (kernel E) f env es in
  forall order run, arranged rv us order run ->
    ~ ends (NativeCxxOrderBridge.begun_run us run (kernel E i)) (State M n) Undefined /\
    ~ ends (NativeCxxOrderBridge.begun_run us run (kernel E i)) (State M n) Terminated.
Proof.
  intros * Owner Fresh Input End us order run Plan.
  pose proof (every_permutation id f i es E env M n t r Owner Fresh Input End order
    (arrangement_permutation _ _ _ _ Plan)) as All.
  exact (replay_defined _ _ _ _ (proj2 All run Plan)).
Qed.

Theorem site_two_orders : forall id f i es E env M n,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  (exists t r, ends (raw_row_source E f env i es) (State M n) (Returned t r)) ->
  let us := entry_roles E (kernel E) f env es in
  forall l a h b, arranged rv us l a -> arranged rv us h b ->
  forall u x v y,
    ends (NativeCxxOrderBridge.begun_run us a (kernel E i)) (State M n) (Returned u x) ->
    ends (NativeCxxOrderBridge.begun_run us b (kernel E i)) (State M n) (Returned v y) ->
    x = y /\ memory u = memory v.
Proof.
  intros * Owner B Ready [t [r End]] us l a h b Left Right u x v y First Second.
  destruct (site_value _ _ _ _ _ _ _ _ _ _ Owner B Ready End _ _ Left _ _ First) as [L X].
  destruct (site_value _ _ _ _ _ _ _ _ _ _ Owner B Ready End _ _ Right _ _ Second) as [R Y].
  split;congruence.
Qed.

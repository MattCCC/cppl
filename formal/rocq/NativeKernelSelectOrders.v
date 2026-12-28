From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeTypeAdmission NativeKernelSelectInputs NativeKernelSelectConstructor NativeKernelFieldInitializers NativeKernelMotiveOrders NativeKernelIntegerMethod IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelConditionGoals NativeKernelConditionChildren NativeKernelConditionFields NativeKernelRemainingChecks NativeKernelPairPartition NativeKernelIndependentPair NativeKernelPairedResults NativeKernelConnectiveOrders NativeKernelTraversalEquality NativeKernelTraversalChoices NativeKernelPairedTraversal NativeKernelUnchangedArguments NativeKernelTraversalReads NativeKernelCheckedPair NativeKernelCheckedOperands NativeKernelConnectiveConstructors NativeKernelConnectiveSites NativeKernelQuantifiedPublication NativeKernelQuantifiedRefinement NativeKernelIndependentQuantifiers NativeKernelNestedLast NativeKernelQuantifiedSafety NativeKernelQuantifiedConstruction NativeKernelQuantifiedOverflow NativeKernelQuantifiedConstructors NativeKernelQuantifiedMap NativeKernelCheckedChain NativeKernelQuantifiedInvocation NativeKernelQuantifiedExits NativeKernelQuantifiedPartition NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Lemma select_contracts : forall E sc env M w s c t f n,
  select_frame env M w s c t f -> select_scope sc = true -> below n M ->
  contracts M n only_allocation (fact_args E sc env select_args)
    [eq (RVal select_operation);refers M (enc_int w s);eq (RVal (select_init c t f))].
Proof.
  intros * Frame Scope B.
  destruct (select_enum E sc env M Scope (proj1 Frame)) as [Keep Read].
  unfold select_args,fact_args,call_roles. cbn [roles_in]. rewrite Keep.
  constructor.
  - apply fixed_argument. intros j Le. exists 0. intros. apply Read.
  - constructor;[exact (select_type E sc env M w s c t f n Frame B)|].
    constructor; [|constructor].
    exact (copied_list E sc env M _ _ (select_copies E sc env M w s c t f Frame) n).
Qed.

Lemma select_unspent : forall E sc env, assoc "PrimOp::Select" env = None ->
  all_spent (fact_args E sc env select_args) = [].
Proof.
  intros * H. unfold select_args,fact_args,call_roles.
  cbn [roles_in drops_self]. now rewrite H.
Qed.

Definition result_select w s c t f := enc_term (NPrim 8 w s [c;t;f]).

Theorem select_orders : forall E sc env M w s c t f n,
  select_frame env M w s c t f -> select_scope sc = true -> below n M ->
  ordered_post E M n select_id (fact_args E sc env select_args)
    (yields (result_select w s c t f)).
Proof.
  intros * Frame Scope B.
  eapply orders_post;[exact (select_contracts E sc env M w s c t f n Frame Scope B)|
    exact (select_unspent E sc env (proj1 Frame))|].
  intros j rs Le Values.
  destruct (checked_values_three _ _ _ _ Values) as (a & b & d & -> & <- & Ref & <-).
  destruct Ref as (p & -> & Fetch).
  destruct Frame as (_ & obj & Ptr & _ & _ & _ & _ & Ty & C & T & F).
  exact (select_constructor E (RVal select_operation) (RLoc p) w s c t f M j
    (below_later _ _ _ B Le) eq_refl Fetch Ty C T F).
Qed.

Lemma select_unit_orders : forall E sc env M w s c t f n,
  select_frame env M w s c t f -> select_scope sc = true -> below n M ->
  pure (recursive_source E sc env select_id select_args) M n
    (yields (result_select w s c t f)) only_allocation.
Proof.
  intros * Frame Scope B.
  destruct (select_enum E sc env M Scope (proj1 Frame)) as [Keep Read].
  set (u := fact_arg E sc env (EId "PrimOp::Select" [])).
  set (v := fact_arg E sc env (int_type_method (branch_member "type"))).
  set (z := fact_arg E sc env (EList select_elements)).
  set (ws := [value_unit E kernel_layout u (NativeCxxUnits.ByValue (REnum E_PrimOp));
              value_unit E kernel_layout v (NativeCxxUnits.ByValue (RClass C_IntType));
              value_unit E kernel_layout z (NativeCxxUnits.ByValue (RVec (RClass C_Term)))]).
  assert (Call : recursive_source E sc env select_id select_args = operands E false ws (kernel E select_id)).
  { unfold recursive_source. rewrite eval_function.
    unfold select_args. cbn [filter roles_in]. rewrite Keep. reflexivity. }
  rewrite Call.
  set (vs := [enc_term c;enc_term t;enc_term f]).
  refine (proj1 (orders_post E M n select_id ws (yields (result_select w s c t f))
    [eq (RVal select_operation);eq (RVal (enc_int w s));eq (RVal (VVec (RClass C_Term) vs))]
    _ eq_refl _)).
  - constructor.
    + apply fixed_argument. intros j Le. exists 0. intros h Large. unfold u.
      cbn [value_unit NativeCxxUnits.unit_of act]. unfold chain at 1. rewrite Read. reflexivity.
    + constructor.
      * intros j Le. apply wp_chain. eapply wp_pure.
        -- exact (select_type E sc env M w s c t f n Frame B j Le).
        -- intros l r H (p & -> & Get).
           pose proof (delivery_cell E M n (RClass C_IntType) p (enc_int w s)
             ltac:(discriminate) Get eq_refl eq_refl ltac:(split;[intros;discriminate|reflexivity])) as D.
           eapply wp_pure;[exact (D (int_type_method (branch_member "type")) ltac:(intros;discriminate) l ltac:(lia))| |];
             intros m x L V; (split;[reflexivity|split;[cbn;lia|exact V]]).
        -- intros m e H Bad. exact (conj eq_refl (conj H Bad)).
      * constructor; [|constructor].
        apply (delivered E sc env M n (EList select_elements) (false,Some (RVec (RClass C_Term)))
          (RVal (VInit vs)) (RVal (VVec (RClass C_Term) vs))).
        -- split;[reflexivity|]. split;[reflexivity|].
           exact (copied_list E sc env M _ _ (select_copies E sc env M w s c t f Frame) n).
        -- unfold vs. apply delivery_vector; [reflexivity|].
           destruct Frame as (_ & obj & Ptr & _ & _ & _ & _ & Ty & C & T & F). copying_tac.
  - intros j rs Le Values.
    destruct (checked_values_three _ _ _ _ Values) as (a & b & d & -> & <- & <- & <-).
    destruct Frame as (_ & obj & Ptr & _ & _ & _ & _ & Ty & C & T & F).
    exact (select_prepared E (RVal select_operation) (RVal (enc_int w s)) w s c t f M j
      (below_later _ _ _ B Le) eq_refl eq_refl Ty C T F).
Qed.

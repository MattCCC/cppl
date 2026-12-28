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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelUnchangedArguments NativeKernelTraversalReads NativeKernelCheckedPair NativeKernelCheckedOperands NativeKernelConnectiveConstructors NativeKernelConnectiveSites NativeKernelQuantifiedPublication NativeKernelQuantifiedRefinement NativeKernelIndependentQuantifiers NativeKernelNestedLast NativeKernelQuantifiedSafety NativeKernelQuantifiedConstruction NativeKernelQuantifiedOverflow NativeKernelQuantifiedConstructors NativeKernelQuantifiedMap NativeKernelCheckedChain NativeKernelQuantifiedInvocation NativeKernelQuantifiedExits NativeKernelQuantifiedPartition NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Inductive walk_parameter M b : traversal_mode -> (nat -> term -> option term) -> Prop :=
| WalkShift : forall h, fetch M b = Some (V_index h) -> fits_index h -> h <> 0 ->
    walk_parameter M b LiftBody (checked_shift index_bound h)
| WalkInst : forall u, fetch M b = Some (enc_of_term u) -> term_fits u ->
    walk_parameter M b ReplaceBody (checked_inst index_bound u).

Lemma walk_matches : forall M b k g, walk_parameter M b k g ->
  exists f, entered_body M b k f /\ forall i P, f i P = checked_pwalk index_bound g i P.
Proof.
  intros * W. destruct W as [h Get Fit NZ|u Get Fit].
  - exists (checked_pshift index_bound h). split; [now constructor|].
    intros; now apply checked_pshift_walk.
  - exists (checked_pinst index_bound u). split;[now constructor|reflexivity].
Qed.

Definition walk_scope env M k b z i g := cell_named env (param_name k) b /\
  walk_parameter M b k g /\ binder_cell env M k z i.

Lemma walk_term_run : forall E env M k b z i g p t n,
  walk_scope env M k b z i g -> fetch M p = Some (enc_of_term t) ->
  term_fits t -> below n M ->
  checked_run (kernel E (recursive_term k) [RLoc p;RLoc b;RLoc z]) M n (g i t) enc_of_term term_fits.
Proof.
  intros * [_ [W [_ [Index I]]]] Term Fit B. destruct W as [h Get H NZ|u Get U].
  - exact (shift_spec E (RLoc p) (RLoc b) (RLoc z) t h i M n B Term Get Index Fit H I).
  - exact (instantiate_spec E (RLoc p) (RLoc b) (RLoc z) t u i M n B Term Get Index Fit U I).
Qed.

Lemma walk_prop_run : forall E env M k b z i g p P n,
  walk_scope env M k b z i g -> fetch M p = Some (enc_of_prop P) ->
  prop_fits P -> below n M ->
  checked_run (kernel E (recursive_prop k) [RLoc p;RLoc b;RLoc z]) M n
    (checked_pwalk index_bound g i P) enc_of_prop prop_fits.
Proof.
  intros * [_ [W [_ [Index I]]]] Body Fit B. destruct W as [h Get H NZ|u Get U].
  - rewrite <- (checked_pshift_walk index_bound h i P NZ).
    exact (shift_proposition_spec E (RLoc p) (RLoc b) (RLoc z) P h i M n B Body Get Index Fit H I).
  - exact (instantiate_proposition_spec E (RLoc p) (RLoc b) (RLoc z) P u i M n B Body Get Index Fit U I).
Qed.

Theorem walk_term_orders : forall E sc env M k b z i g p t e n,
  walk_scope env M k b z i g -> field_read E sc env M e p ->
  fetch M p = Some (enc_of_term t) -> term_fits t -> below n M ->
  ordered_checked E M n (recursive_term k) (fact_args E sc env (unchanged_args k e))
    (g i t) enc_of_term term_fits.
Proof.
  intros * Scope Read Get Fit B. pose proof Scope as [Name [_ Cell]].
  eapply unchanged_order;[exact Read|exact Name|exact Cell|].
  intros j Le. exact (walk_term_run E env M k b z i g p t j Scope Get Fit (below_later _ _ _ B Le)).
Qed.

Theorem walk_prop_orders : forall E sc env M k b z i g p P e n,
  walk_scope env M k b z i g -> field_read E sc env M e p ->
  fetch M p = Some (enc_of_prop P) -> prop_fits P -> below n M ->
  ordered_checked E M n (recursive_prop k) (fact_args E sc env (unchanged_args k e))
    (checked_pwalk index_bound g i P) enc_of_prop prop_fits.
Proof.
  intros * Scope Read Get Fit B. pose proof Scope as [Name [_ Cell]].
  eapply unchanged_order;[exact Read|exact Name|exact Cell|].
  intros j Le. exact (walk_prop_run E env M k b z i g p P j Scope Get Fit (below_later _ _ _ B Le)).
Qed.

Lemma walk_index : forall E sc env M e b h,
  named_argument E sc env M e (RLoc b) -> fetch M b = Some (V_index h) -> fits_index h ->
  forall j, let u := value_unit E kernel_layout (fact_arg E sc env e)
    (NativeCxxUnits.ByValue (RInt (KU 32))) in
  ends (act u) (State M j) (Returned (State M j) (RVal (V_index h))).
Proof.
  intros * [_ Read] Get Fit j u. exists 0. intros d _.
  unfold u. cbn [value_unit NativeCxxUnits.unit_of act]. unfold chain at 1. rewrite Read.
  cbv beta iota zeta delta [NativeCxxUnits.settle chain].
  rewrite (index_conversion E M j (RLoc b) (KU 32) (Z.of_nat h) Get). cbv beta iota.
  rewrite (convert_in_kind (KU 32) (Z.of_nat h)); [reflexivity|].
  apply in_range. cbn [lowest highest]. unfold fits_index in Fit. numerals. lia.
Qed.

Lemma walk_units : forall A E sc env M k z i e p id n r (o : option A) enc fit,
  let u := value_unit E kernel_layout (fact_arg E sc env e) NativeCxxUnits.ByReference in
  let v := value_unit E kernel_layout (fact_arg E sc env (EId (param_name k) []))
    (match k with LiftBody => NativeCxxUnits.ByValue (RInt (KU 32))
      | ReplaceBody => NativeCxxUnits.ByReference end) in
  let w := value_unit E kernel_layout (fact_arg E sc env (EId (under_name k) []))
    (NativeCxxUnits.ByValue (RInt (KU 32))) in
  field_read E sc env M e p -> binder_cell env M k z i ->
  (forall j, ends (act v) (State M j) (Returned (State M j) r)) ->
  (forall j, n <= j ->
    checked_run (kernel E id [RLoc p;r;RVal (V_index i)]) M j o enc fit) ->
  checked_run (operands E false [u;v;w] (kernel E id)) M n o enc fit.
Proof.
  intros * [_ [Empty Read]] Cell Param Body.
  refine (proj1 (checked_operands A E M n id [u;v;w] o enc fit
    [eq (RLoc p);eq r;eq (RVal (V_index i))] _ _ _)).
  - constructor.
    + apply fixed_argument. intros j Le. destruct (Read j) as [d R]. exists d. intros.
      unfold u. rewrite <- reference_action. now apply R.
    + constructor; [apply fixed_argument;intros;apply Param|]. constructor;[|constructor].
      apply fixed_argument. intros j Le. exact (walk_index E sc env M _ z i
        (increment_parameter E sc env M k z i Cell) (proj1 (proj2 Cell)) (proj2 (proj2 Cell)) j).
  - unfold u,v,w,fact_arg,argument_role. destruct k;
      cbn [all_spent spent operand_of value_unit NativeCxxUnits.unit_of]; now rewrite Empty.
  - intros j rs Le Values.
    destruct (checked_values_three _ _ _ _ Values) as (x & y & a & -> & <- & <- & <-).
    exact (Body j Le).
Qed.

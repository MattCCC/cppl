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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition same_tail {A} (s : state) (p q : exec A) :=
  exists n, forall d, n <= d -> p d s = q d s.

Lemma same_tail_ends : forall A s (p q : exec A), same_tail s p q ->
  forall o, ends p s o <-> ends q s o.
Proof.
  intros * [n Eq] o. split; intros [m Run]; exists (n+m); intros d D.
  - rewrite <- Eq by lia. apply Run;lia.
  - rewrite Eq by lia. apply Run;lia.
Qed.

Lemma same_tail_wp : forall A s (p q : exec A), same_tail s p q ->
  forall Q X, wp p Q X s <-> wp q Q X s.
Proof.
  intros * H Q X. split; intros [o [Run Post]]; exists o; split; try exact Post.
  - exact (proj1 (same_tail_ends _ _ _ _ H o) Run).
  - exact (proj2 (same_tail_ends _ _ _ _ H o) Run).
Qed.

Definition recursive_source E sc env i es :=
  eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
    sc env (ECall (EFunction i) es).

Theorem recursive_orders : forall E sc env M n i k,
  below n M -> check_setup env M k ->
  let us := fact_args E sc env (premise_args k) in
  exists cutoff, forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run -> forall d, cutoff <= d ->
      call_with_modes kernel_names kernel_global kernel_layout E kernel_tables
        (kernel E) sc env None i (premise_args k) d (State M n) =
      run (kernel E i) d (NativeCxxOrderBridge.begun us (State M n)).
Proof.
  intros * B Ready us. destruct (check_arguments E sc env M k Ready) as [Keep [m One]].
  assert (Live : live_heap M (NativeCxxOrderBridge.begun us (State M n))).
  { unfold NativeCxxOrderBridge.begun. destruct (interfere us).
    - exact (conj eq_refl (below_later _ _ _ B (Nat.le_succ_diag_r n))).
    - exact (conj eq_refl B). }
  exists (2+m). intros order Perm. split; [now apply every_order|].
  intros run Plan d D.
  pose proof (premise_source E sc env M n i k d Ready B ltac:(lia)) as Source.
  cbv zeta in Source. rewrite Source.
  symmetry. exact (relative_at_depth _ _ d _ _ _ Plan (One d ltac:(lia)) Keep
    (kernel E i) _ Live).
Qed.

(* The six named or computed reference arguments keep their locations.
   The seventh parameter holds the result of unsigned addition, including wraparound. *)
Definition check_modes := (List.repeat NativeCxxUnits.ByReference 6 ++
  [NativeCxxUnits.ByValue (RInt (KU 32))])%list.

Lemma reference_action : forall E u d s,
  act u d s = act (value_unit E kernel_layout u NativeCxxUnits.ByReference) d s.
Proof.
  intros E u d s. change (act u d s = chain (act u) (@NativeCxxMachine.ret rv) d s).
  unfold chain. destruct (act u d s) as [[q r| | |]|]; reflexivity.
Qed.

Lemma index_action : forall E M u z,
  (forall d j, act u d (State M j) = Some (Returned (State M j) (RVal (VInt (KU 32) (advanced_index z))))) ->
  forall d s, live_heap M s ->
    act u d s = act (value_unit E kernel_layout u (NativeCxxUnits.ByValue (RInt (KU 32)))) d s.
Proof.
  intros E M u z Read d [N j] [Eq _]. cbn in Eq. subst N.
  change (act u d (State M j) = chain (act u)
    (NativeCxxUnits.settle E kernel_layout (NativeCxxUnits.ByValue (RInt (KU 32)))) d (State M j)).
  unfold chain at 1. rewrite Read.
  let t := constr:((convert (KU 32) (Z.of_nat z) + convert (KU 32) 1)%Z) in
  change (Some (Returned (State M j) (RVal (VInt (KU 32) (convert (KU 32) t)))) =
    Some (Returned (State M j) (RVal (VInt (KU 32) (convert (KU 32) (convert (KU 32) t)))))).
  now rewrite NativeCxxUnits.convert_idem.
Qed.

Lemma check_units : forall E sc env M k, check_setup env M k ->
  let us := fact_args E sc env (premise_args k) in
  let ws := prepared (value_unit E kernel_layout) check_modes us in
  all_spent ws = [] /\ interfere ws = interfere us /\
  Forall2 (fun u v => forall d s, live_heap M s -> act u d s = act v d s) us ws /\
  recursive_source E sc env recursive_id (premise_args k) = operands E false ws (kernel E recursive_id).
Proof.
  intros * [_ [_ [[p [z [Name Get]]] Cells]]] us ws.
  destruct (stable_check_cell E sc env M "context" ltac:(discriminate)
    (Cells _ (or_introl eq_refl))) as [C _].
  destruct (stable_check_cell E sc env M "locals" ltac:(discriminate)
    (Cells _ (or_intror (or_introl eq_refl)))) as [L _].
  destruct (stable_check_cell E sc env M "assumptions" ltac:(discriminate)
    (Cells _ (or_intror (or_intror (or_introl eq_refl))))) as [S _].
  destruct (stable_check_cell E sc env M "limits" ltac:(discriminate)
    (Cells _ (or_intror (or_intror (or_intror (or_introl eq_refl)))))) as [T _].
  assert (Kept : filter (fun e => negb (drops_self env e)) (premise_args k) = premise_args k).
  { unfold premise_args. cbn [filter]. rewrite C,L,S,T. reflexivity. }
  assert (Modes : modes_for (param_kinds kernel_tables) recursive_id (premise_args k) = Some check_modes)
    by (destruct k; vm_compute; reflexivity).
  assert (Layout : all_spent ws = [] /\ interfere ws = interfere us).
  { unfold ws, us, fact_args, call_roles, premise_args. cbn [roles_in].
    rewrite C,L,S,T. destruct k; split; reflexivity. }
  destruct Layout as [Clean Same]. split; [exact Clean|]. split; [exact Same|]. split.
  - unfold ws, us, fact_args, call_roles, premise_args. cbn [roles_in]. rewrite C,L,S,T.
    do 6 (constructor; [intros; apply reference_action|]).
    constructor; [|constructor]. exact (index_action E M _ z (proj2 (depth_read E sc env M p z Name Get))).
  - unfold recursive_source. rewrite direct_with_modes, Kept, Modes.
    unfold call_with_modes, argument_units. cbv beta zeta. unfold fact_args in us. fold us ws. unfold operands.
    now rewrite (proj2 (NativeCxxOrderBridge.free_unspent ws) Clean).
Qed.

Lemma checked_premise : forall E sc env M n k, below n M -> check_setup env M k ->
  exists cutoff, forall d, cutoff <= d ->
    recursive_source E sc env recursive_id (premise_args k) d (State M n) =
    call_with_modes kernel_names kernel_global kernel_layout E kernel_tables
      (kernel E) sc env None recursive_id (premise_args k) d (State M n).
Proof.
  intros * B Ready. destruct (check_units E sc env M k Ready) as (Clean & Same & Related & Call).
  destruct (check_arguments E sc env M k Ready) as [Keep _].
  destruct (NativeCxxOrderBridge.operands_arranged rv E _ (kernel E recursive_id) (State M n) Clean)
    as (order & run & Plan & Run).
  destruct (relative_slots _ _ _ _ _ Plan _ Related Keep) as (orig & raw & Pick & Eq).
  destruct (recursive_orders E sc env M n recursive_id k B Ready) as [cutoff All].
  exists cutoff. intros d D. rewrite Call, Run.
  rewrite (proj2 (All orig (arrangement_permutation _ _ _ _ Pick)) raw Pick d D).
  unfold NativeCxxOrderBridge.begun. rewrite Same. apply Eq.
  destruct (interfere (fact_args E sc env (premise_args k))).
  - exact (conj eq_refl (below_later _ _ _ B (Nat.le_succ_diag_r n))).
  - exact (conj eq_refl B).
Qed.

Theorem premise_site_agreement : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (premise_sites id f) ->
  (forall k, es = premise_args k -> check_setup env M k) -> below n M ->
  let us := entry_roles E (kernel E) f env es in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run ->
      same_tail (State M n) (recursive_source E (scope_of f) env i es)
        (fun d s => run (kernel E i) d (if free false us then NativeCxxOrderBridge.begun us s else s)).
Proof.
  intros * Owner Site Ready B.
  destruct (premise_shape id f i es Owner Site) as [-> [k Eq]]. subst es.
  destruct (recursive_orders E (scope_of f) env M n recursive_id k B (Ready k eq_refl)) as [d All].
  destruct (checked_premise E (scope_of f) env M n k B (Ready k eq_refl)) as [h Checked].
  intros us order Perm. destruct (All order Perm) as [Plan Eq]. split;[exact Plan|].
  destruct (check_no_moves E (scope_of f) env M k (Ready k eq_refl)) as [Clean _].
  intros run R. exists (d+h). intros j J. cbv beta. rewrite Checked by lia.
  replace (free false us) with true by (symmetry; exact (proj2 (NativeCxxOrderBridge.free_unspent _) Clean)).
  apply (Eq run R j). lia.
Qed.

Theorem premise_site_exits : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (premise_sites id f) ->
  (forall k, es = premise_args k -> check_setup env M k) -> below n M ->
  let us := entry_roles E (kernel E) f env es in
  forall order run, arranged rv us order run -> Permutation order us ->
  forall o, ends (recursive_source E (scope_of f) env i es) (State M n) o <->
    ends (run (kernel E i)) (if free false us then NativeCxxOrderBridge.begun us (State M n) else State M n) o.
Proof.
  intros * Owner Site Ready B us order run Plan Perm o.
  exact (same_tail_ends _ _ _ _
    (proj2 (premise_site_agreement id f i es E env M n Owner Site Ready B order Perm) run Plan) o).
Qed.

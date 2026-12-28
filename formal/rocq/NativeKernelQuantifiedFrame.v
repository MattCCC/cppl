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

Local Abbreviation index_kind := NativeKernelIndexParameterOrder.index_type.
Definition scalar_argument k :=
  match k with
  | LiftBody => NativeCxxUnits.ByValue index_kind
  | ReplaceBody => NativeCxxUnits.ByReference
  end.

(* The reference to the proposition introduces no parameter cell. The
   conversion of amount therefore sees the same heap at entry. *)
Definition shift_bind E call x c v :=
  match kernel_function (recursive_prop LiftBody) with
  | Some f =>
    match fn_body f with
    | Some body =>
      let sc := scope_of f in
      with_cell v (fun p =>
        bind_params kernel_names kernel_layout E sc (skipn 2 (fn_params f)) [c]
          [("amount",BObj index_kind p);("proposition",BRef (RClass C_Proposition) x)]
          (NativeKernelImmediateCall.continue_body kernel_names kernel_global kernel_layout E
            kernel_tables call sc (ByValue (RClass C_Proposition)) body))
    | None => undefined end
  | None => undefined end.

Lemma lifted_parameter : forall E M n x b c i,
  fetch M b = Some (V_index i) ->
  forall d, kernel E (recursive_prop LiftBody) [RLoc x;RVal (V_index i);c] d (State M n) =
    kernel E (recursive_prop LiftBody) [RLoc x;RLoc b;c] d (State M n).
Proof.
  intros * Get [|d]; [reflexivity|].
  change (bind_reference E kernel_layout (RClass C_Proposition) (RLoc x)
    (fun p => chain (into E kernel_layout index_kind (RVal (V_index i))) (shift_bind E (kernel_at E d) p c))
    (S d) (State M n) =
    bind_reference E kernel_layout (RClass C_Proposition) (RLoc x)
    (fun p => chain (into E kernel_layout index_kind (RLoc b)) (shift_bind E (kernel_at E d) p c))
    (S d) (State M n)).
  cbn [bind_reference]. unfold chain,peek. cbn [memory].
  destruct (fetch M x) as [v|];[|reflexivity].
  match goal with |- context [if ?c then _ else _] => destruct c; [|reflexivity] end.
  cbv beta iota. rewrite (index_conversion E M n (RLoc b) (KU 32) (Z.of_nat i) Get),
    (index_conversion E M n (RVal (V_index i)) (KU 32) (Z.of_nat i) eq_refl).
  reflexivity.
Qed.

Lemma parameter_unit : forall E M k b, traversal_input M k b ->
  exists r,
    (forall d n, NativeCxxUnits.settle E kernel_layout (scalar_argument k) (RLoc b)
      d (State M n) = Some (Returned (State M n) r)) /\
    (forall d n x c, kernel E (recursive_prop k) [RLoc x;r;c] d (State M n) =
      kernel E (recursive_prop k) [RLoc x;RLoc b;c] d (State M n)).
Proof.
  intros * Input. destruct Input as [b i Get Fit|b t Get Fit].
  - exists (RVal (V_index i)). split;[|intros;now apply lifted_parameter].
    intros d n. cbn [scalar_argument NativeCxxUnits.settle]. unfold chain.
    rewrite (index_conversion E M n (RLoc b) (KU 32) (Z.of_nat i) Get). cbv beta iota.
    rewrite (convert_in_kind (KU 32) (Z.of_nat i)); [reflexivity|].
    apply in_range. cbn [lowest highest]. unfold fits_index in Fit. numerals. lia.
  - exists (RLoc b). split;reflexivity.
Qed.

Lemma increment_unit : forall E sc env M k p i, binder_cell env M k p i ->
  let u := fact_arg E sc env (increment_call k) in
  forall d n, below n M ->
    act (value_unit E kernel_layout u (NativeCxxUnits.ByValue index_kind)) d (State M n) =
    act u d (State M n).
Proof.
  intros * Cell u d n B. rewrite unit_shape. cbn [act]. unfold chain at 1.
  destruct (act u d (State M n)) as [[t r| | |]|] eqn:Step;try reflexivity.
  destruct (increment_return E sc env M k p i Cell d n t r B Step)
    as [[Memory Bound] [h [_ [-> Fit]]]].
  change (Some (Returned t (RVal (VInt (KU 32) (convert (KU 32) (Z.of_nat h))))) =
    Some (Returned t (RVal (V_index h)))).
  rewrite (convert_in_kind (KU 32) (Z.of_nat h)); [reflexivity|].
  apply in_range. cbn [lowest highest]. unfold fits_index in Fit. numerals. lia.
Qed.

Definition under_modes k :=
  [NativeCxxUnits.ByReference;scalar_argument k;NativeCxxUnits.ByValue index_kind].

Lemma under_argument_units : forall E sc env M k q, under_setup env M k q ->
  let us := fact_args E sc env (under_args k q) in
  let ws := prepared (value_unit E kernel_layout) (under_modes k) us in
  all_spent us = [] /\ all_spent ws = [] /\ interfere ws = interfere us /\
  recursive_source E sc env (recursive_prop k) (under_args k q) =
    operands E false ws (kernel E (recursive_prop k)).
Proof.
  intros * Ready. cbv zeta.
  destruct Ready as [Source [[b Named] Rest]].
  destruct (quant_parameter E sc env M k b Named) as [Keep _].
  assert (Kept : filter (fun e => negb (drops_self env e)) (under_args k q) = under_args k q).
  { unfold under_args. cbn [filter]. now rewrite Keep. }
  assert (Modes : modes_for (param_kinds kernel_tables) (recursive_prop k) (under_args k q) =
    Some (under_modes k)) by (destruct k;reflexivity).
  unfold recursive_source. rewrite direct_with_modes, Kept, Modes.
  unfold call_with_modes,fact_args,call_roles,under_args. cbn [roles_in]. rewrite Keep.
  destruct k,q; repeat split;reflexivity.
Qed.

(* For the actual traversal inputs, parameter preparation can be moved
   through the nested increment at any depth where the box is accessible.
   No step relies on successful return of the increment or the traversal. *)
Theorem prepared_under_runs : forall E sc env M k q, quantified_frame env M k q ->
  forall d n, 2 <= d -> below n M ->
  let us := fact_args E sc env (under_args k q) in
  let ws := prepared (value_unit E kernel_layout) (under_modes k) us in
  let result := recursive_source E sc env (recursive_prop k) (under_args k q) d (State M n) in
  result = raw_source E sc env (recursive_prop k) (under_args k q) d (State M n) /\
  forall order run, arranged rv ws order run ->
    result = run (kernel E (recursive_prop k)) d (NativeCxxOrderBridge.begun ws (State M n)).
Proof.
  intros * Frame d n D B. cbv zeta.
  pose proof (quantified_setup _ _ _ _ Frame) as Ready.
  destruct (under_argument_units E sc env M k q Ready) as (Empty & Clean & Same & Call).
  rewrite Call. unfold raw_source,call_with_modes. cbn [argument_units].
  change (call_roles kernel_names kernel_global kernel_layout E kernel_tables
    (kernel E) sc env) with (fact_args E sc env).
  rewrite (under_roles E sc env M k q Ready) in Empty,Clean,Same |- *.
  destruct Frame as (a & obj & P & b & p & i & Name & Ptr & Box & Fit & Arg & Input & Cell).
  destruct (boxed_place E sc env M _ _ (enc_of_prop P)
    (quant_body_field E sc env M q a obj Name Ptr) Box) as [Keep [x [Fetch [_ Read]]]].
  destruct (quant_parameter E sc env M k b Arg) as [Drop Param].
  destruct (parameter_unit E M k b Input) as [y [Settles Entry]].
  set (u := fact_arg E sc env (body_expr q)).
  set (v := fact_arg E sc env (EId (param_name k) [])).
  set (r := fact_arg E sc env (increment_call k)).
  set (u' := value_unit E kernel_layout u NativeCxxUnits.ByReference).
  set (v' := value_unit E kernel_layout v (scalar_argument k)).
  set (r' := value_unit E kernel_layout r (NativeCxxUnits.ByValue index_kind)).
  set (us := [u;v;r]). set (ws := [u';v';r']).
  change (operands E false ws (kernel E (recursive_prop k)) d (State M n) =
    operands E false us (kernel E (recursive_prop k)) d (State M n) /\
    forall order run, arranged rv ws order run ->
      operands E false ws (kernel E (recursive_prop k)) d (State M n) =
      run (kernel E (recursive_prop k)) d (NativeCxxOrderBridge.begun ws (State M n))).
  change (interfere ws = interfere us) in Same.
  assert (Left : forall m, act u' d (State M m) = Some (Returned (State M m) (RLoc x))).
  { intros m. rewrite <- (reference_action E u). exact (Read d m D). }
  assert (Mid : forall h m, act v' h (State M m) = Some (Returned (State M m) y)).
  { intros h m. unfold v'. rewrite unit_shape. cbn [act]. unfold chain at 1.
    unfold v. rewrite Param. cbv beta iota.
    assert (NotSpan : pending_view (scalar_argument k) (RLoc b) = false) by (destruct k;reflexivity).
    rewrite NotSpan. apply Settles. }
  assert (One : at_most_one (live_heap M) (map (at_depth d) us)).
  { left. split.
    - exists (RLoc x). intros h [N m] [Eq _]. cbn in Eq. subst N. exact (Read d m D).
    - left. split; [|right;constructor]. exists (RLoc b).
      intros h [N m] [Eq _]. cbn in Eq. subst N. exact (Param d m). }
  assert (All : Forall (maintains (live_heap M)) us).
  { constructor; [exact Keep|]. constructor.
    - exact (constant_maintains _ _ (named_constant E sc env M _ _ (conj Drop Param))).
    - constructor; [exact (increment_preserves E sc env M k p i Cell)|constructor]. }
  assert (One' : at_most_one (live_heap M) (map (at_depth d) ws)).
  { left. split.
    - exists (RLoc x). intros h [N m] [Eq _]. cbn in Eq. subst N. exact (Left m).
    - left. split; [|right;constructor]. exists y.
      intros h [N m] [Eq _]. cbn in Eq. subst N. exact (Mid d m). }
  assert (Inc : forall h m, below m M -> act r' h (State M m) = act r h (State M m))
    by exact (increment_unit E sc env M k p i Cell).
  assert (All' : Forall (maintains (live_heap M)) ws).
  { constructor.
    - intros h s t z P0 Step. rewrite <- (reference_action E u) in Step. exact (Keep h s t z P0 Step).
    - constructor.
      + apply constant_maintains. exists y. intros h [N m] [Eq _]. cbn in Eq. subst N. apply Mid.
      + constructor; [|constructor]. intros h [N m] t z [Eq Low] Step. cbn in Eq. subst N.
        rewrite (Inc h m Low) in Step.
        exact (increment_preserves E sc env M k p i Cell h (State M m) t z (conj eq_refl Low) Step). }
  destruct (NativeCxxOrderBridge.operands_arranged rv E us (kernel E (recursive_prop k))
    (State M n) Empty) as (o & run & Plan & Run).
  destruct (NativeCxxOrderBridge.operands_arranged rv E ws (kernel E (recursive_prop k))
    (State M n) Clean) as (o' & run' & Plan' & Run').
  rewrite Run, Run'. unfold NativeCxxOrderBridge.begun. rewrite Same.
  assert (Start : exists m, below m M /\
      (if interfere us then State M (S n) else State M n) = State M m).
  { destruct (interfere us).
    - exists (S n). split; [exact (below_later _ _ _ B (Nat.le_succ_diag_r n))|reflexivity].
    - exists n. now split. }
  destruct Start as [m [Bound Eq]]. cbn [memory next]. rewrite Eq.
  rewrite (relative_at_depth _ _ d _ _ _ Plan One All _ (State M m) (conj eq_refl Bound)),
    (relative_at_depth _ _ d _ _ _ Plan' One' All' _ (State M m) (conj eq_refl Bound)).
  split.
  2: { intros order chosen Pick. symmetry.
       exact (relative_at_depth _ _ d _ _ _ Pick One' All' _ (State M m) (conj eq_refl Bound)). }
  unfold us,ws. cbn [in_turn]. unfold chain. rewrite Left. cbv beta iota. rewrite Mid. cbv beta iota.
  assert (L : act u d (State M m) = Some (Returned (State M m) (RLoc x))) by exact (Read d m D).
  assert (R : act v d (State M m) = Some (Returned (State M m) (RLoc b))) by exact (Param d m).
  rewrite L. cbv beta iota. rewrite R. cbv beta iota. rewrite (Inc d m Bound).
  destruct (act r d (State M m)) as [[[N z] c| | |]|] eqn:Step; try reflexivity.
  destruct (increment_return E sc env M k p i Cell d m _ _ Bound Step) as [[Memory _] _].
  cbn in Memory. subst N. apply Entry.
Qed.

Theorem prepared_under : forall E sc env M k q, quantified_frame env M k q ->
  forall d n, 2 <= d -> below n M ->
    recursive_source E sc env (recursive_prop k) (under_args k q) d (State M n) =
    raw_source E sc env (recursive_prop k) (under_args k q) d (State M n).
Proof. intros * Frame d n D B. exact (proj1 (prepared_under_runs E sc env M k q Frame d n D B)). Qed.

Lemma under_turn : forall E sc env M k q d n t a, under_setup env M k q ->
  raw_source E sc env (recursive_prop k) (under_args k q) d (State M n) = Some (Returned t a) ->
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
  change (recursive_source E sc env (recursive_prop k) (under_args k q)
    d (State M n) = Some (Returned t r)) in Run.
  rewrite (prepared_under E sc env M k q Frame d n D B) in Run.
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

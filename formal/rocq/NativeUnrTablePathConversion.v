(* The conversion operand in the same captured selector. *)
From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Sorted.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrTableBuilder NativeUnrTableBirth NativeUnrTableArguments NativeUnrTableDepth NativeUnrTableRegistration
  NativeUnrTableRegistrationInput NativeUnrTableRegistrationFlow NativeUnrTableRegistrationBound
  NativeUnrTableRegistrationClient NativeUnrTableRegistrationConstrain NativeUnrTableRegistrationTerms
  NativeUnrTableRegistrationHost NativeUnrTableRegistrationPhysical NativeUnrTableRegistrationNext
  NativeUnrTableClientPath
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableInsertCalls NativeUnrTableParked NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Linear Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferAgreement NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource NativeUnrTableDispatch
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeKernelSubtractDiagnostic.
From CppL Require Import NativeUnrTablePathStep NativeUnrTablePathRecurse NativeUnrTablePathFind
  NativeUnrTablePathMove NativeUnrTablePathEmplace NativeUnrTablePathWrite NativeUnrTablePathRepeat.
From CppL Require NativeKernelLinearConstraints NativeKernelLinearMembers NativeKernelLinearFactors
  NativeCxxOrderBridge NativeKernelCheckRefinement Normalize.
From CppL Require Import NativeUnrTablePathBorrow NativeUnrTablePathCoverage NativeUnrTablePathState.
From CppL Require Import NativeUnrTablePathProduct NativeUnrTableRegistrationReads NativeUnrTableRegistrationRange.
From CppL Require NativeUnrTablePathValue NativeKernelLinearVariable NativeKernelLinearLevels NativeKernelLinearSteps
  NativeKernelLinearValueModel NativeKernelLinearConversion.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).

Definition convert_index_call := linear_function "Builder::define_conversion" 0.
Definition conversion_branch result yes no :=
  SBlock (SIf false
    (SDecl TyAuto "defined" (IEq
      (ECall (EMethod EThis true 89 convert_index_call) [EId "index" []; EUn UDeref (EId "primitive" [])])))
    result yes no).
Definition final_index := SReturn (Some (EId "index" [])).

Lemma variable_branches : forall test ok bad result yes no,
  kernel_function 443 = Some (variable_method (SSeq find_stmt
    (index_code (SSeq (division_selection (conversion_branch test ok bad) result yes no) final_index)))) ->
  test = definition_test /\ ok = definition_error /\ bad = SSkip /\
  result = definition_test /\ yes = definition_error /\ no = SSkip.
Proof.
  intros * Site.
  assert (Captured : kernel_function 443 = Some (variable_method (SSeq find_stmt
    (index_code (SSeq (division_selection (conversion_branch definition_test definition_error SSkip)
      definition_test definition_error SSkip) final_index))))) by (vm_compute; reflexivity).
  rewrite Captured in Site. injection Site as <- <- <- <- <- <-. repeat split.
Qed.

Import SelectorSteps.

Definition convert_entry a ix p k := Invoke convert_index_call [RLoc (at_cell a);RVal (V_index ix);RLoc p] k.
Definition conversion_clock n := S (S (S n)).

Lemma conversion_crosses_exact : forall a index key frame t ty factors term single kind cur
    test ok bad result yes no cont ret M n K cl w s x factor fields ix,
  let c := select_code a index key frame t ty factors term single kind cur
    (conversion_branch test ok bad) result yes no cont ret in
  let p := prim_at term (generation cl) in
  lookup (root term) M = Some cl ->
  fetch M term = Some (enc_of_term (Syntax.Prim Syntax.OConvert w s [x])) ->
  fetch M factors = Some (VVec (RClass C_Term) [factor]) ->
  fetch M ty = Some (type_value w s) ->
  fetch M index = Some (V_index ix) -> fits_index ix ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  NativeCxxLogic.below n M ->
  exists j,
    let k := define_after false a index key frame t ty factors term single kind cur test ok bad cont ret n in
    let after := State ((n,Cell 0 (VPtr (Some p))) :: M) (conversion_clock n) in
    crosses_factors factors c K (State M n) (Choose j) (Automatic n :: K) after /\
    forall E, passage E [] (Running (Choose j) (Automatic n :: K) after)
      (Running (convert_entry a ix p k) (Automatic n :: K) (tick after)).
Proof.
  intros * Get Term Factors Ty Index Fit Builder Low.
  assert (Node : fetch M (NativeCxxValue.member term F_node) =
      Some (VAlt 3 (NativeKernelLinear.enc_prim Syntax.OConvert w s [x]))).
  { eapply NativeCxxLogic.fetch_member; [exact Term|reflexivity]. }
  pose proof (NativeCxxLogic.fetch_extend M (NativeCxxValue.member term F_node) (PAlt 3) _
      (NativeKernelLinear.enc_prim Syntax.OConvert w s [x]) cl Get Node eq_refl) as Primitive.
  assert (TypeField : fetch M (NativeCxxValue.member p F_type) = Some (type_value w s))
    by (eapply NativeCxxLogic.fetch_member; [exact Primitive|reflexivity]).
  assert (Children : fetch M (NativeCxxValue.member p F_arguments) = Some (factor_vector [x]))
    by (eapply NativeCxxLogic.fetch_member; [exact Primitive|reflexivity]).
  assert (Root : root p < n) by exact (Low _ _ Get).
  assert (Valid : current (NativeCxxValue.member term F_node) cl = true).
  { unfold fetch in Node. change (root (NativeCxxValue.member term F_node)) with (root term) in Node.
    rewrite Get in Node. destruct (current _ _); [reflexivity|discriminate]. }
  eexists. cbv zeta. split. 1: { do 4 eexists. split.
  { next_command. eapply paired_load; [exact Node|reflexivity|intros; discriminate|].
    next_command. eapply paired_part; [exact Get|exact Valid|].
    next_command. apply paired_begin.
    remember NativeUnrRun.kernel_marks as marks eqn:Marks.
    next_command.
    assert (Plain : NativeUnrMarks.declared_class marks division_scope "factors" = None).
    { rewrite Marks. vm_compute. reflexivity. }
    assert (Vector : NativeUnrMarks.table_here marks division_scope (EId "factors" []) = false).
    { rewrite Marks. vm_compute. reflexivity. }
    lazymatch goal with |- context [NativeUnrSource.object_class _ _ ?env ?e] =>
      change (NativeUnrSource.object_class marks division_scope env e) with
        (NativeUnrMarks.declared_class marks division_scope "factors")
    end. rewrite Plain,Vector.
    subst marks. next_command. apply paired_rest. }
  split.
  { cbn [born memory next]. rewrite NativeCxxLogic.fetch_there by exact
      (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Factors Low)). exact Factors. }
  remember NativeUnrRun.kernel_marks as marks eqn:Marks.
  local_pointer.
  assert (Ptr : NativeUnrMarks.iterator_here marks division_scope (EId "primitive" []) = false)
    by (rewrite Marks; vm_compute; reflexivity).
  scalar_order. read_pointer Ptr.
  next_command. eapply paired_load;
    [cbn [born memory next tick]; rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Root);
      exact TypeField|reflexivity|intros; discriminate|].
  next_command. eapply paired_load;
    [cbn [born memory next tick]; rewrite NativeCxxLogic.fetch_there by exact
      (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Ty Low)); exact Ty|reflexivity|intros; discriminate|].
  destruct (NativeKernelValues.int_compares w (sign_number s) w (sign_number s)) as (b & B & [_ Yes]).
  specialize (Yes (conj eq_refl eq_refl)). subst b. next_command. unfold type_value. rewrite B.
  scalar_order. read_pointer Ptr. read_operation Root Primitive.
  all: next_command; rewrite Ptr; local_pointer; local_pointer.
  all: assert (Args : NativeUnrMarks.table_here marks division_scope
       (EArrow (EId "primitive" []) "arguments") = false) by (rewrite Marks; vm_compute; reflexivity).
  all: next_command; rewrite Args.
  all: next_command; eapply paired_vector;
    [|cbn [born memory next tick]; rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Root);
      exact Children|].
  all: try solve [unfold NativeCxxValue.member,extend; cbn [NativeCxxValue.path];
    destruct (NativeCxxValue.path term); discriminate].
  subst marks. next_command. apply paired_rest. }
  intro E. eapply pass_order. intro pick.
  lazymatch goal with |- context [in_any_order _ ?us _ _] =>
    let head := eval hnf in us in
    let args := lazymatch head with ?first :: ?tail =>
         let rest := eval hnf in tail in
         lazymatch rest with ?second :: _ => constr:([first;second]) end end in
    change us with args
  end.
  assert (Order : pick mod 2 = 0 \/ pick mod 2 = 1)
    by (pose proof (Nat.mod_upper_bound pick 2 ltac:(discriminate)); lia).
  unfold in_any_order. cbn [map List.length NativeCxxOperands.indexed NativeCxxOperands.ordered].
  destruct Order as [-> | ->]; cbn [NativeCxxOperands.taken_out].
  all: lazymatch goal with |- passage _ _ (Running ?cmd _ _) _ =>
    let c := eval hnf in cmd in change cmd with c end.

  1: eapply pass_load; [cbn [memory tick]; rewrite NativeCxxLogic.fetch_there by exact
    (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Index Low)); exact Index|reflexivity|reflexivity|].
  2: eapply pass_load; [unfold fetch; cbn [born memory next tick root at_cell lookup];
    rewrite Nat.eqb_refl; reflexivity|reflexivity|reflexivity|].
  1: eapply pass_load; [unfold fetch; cbn [born memory next tick root at_cell lookup];
    rewrite Nat.eqb_refl; reflexivity|reflexivity|reflexivity|].
  2: eapply pass_load; [unfold fetch; cbn [born memory next tick root at_cell lookup];
    rewrite Nat.eqb_refl; reflexivity|reflexivity|reflexivity|].
  1: eapply pass_load; [unfold fetch; cbn [born memory next tick root at_cell lookup];
    rewrite Nat.eqb_refl; reflexivity|reflexivity|reflexivity|].
  2: eapply pass_load; [cbn [memory tick]; rewrite NativeCxxLogic.fetch_there by exact
    (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Index Low)); exact Index|reflexivity|reflexivity|].
  all: eapply pass_peek; [cbn [memory tick]; rewrite NativeCxxLogic.fetch_there by exact
    (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Builder Low)); exact Builder|reflexivity|].
  all: cbv beta; rewrite (NativeKernelLinearMembers.convert_index ix Fit); apply resting.
Qed.

Corollary conversion_crosses : forall a index key frame t ty factors term single kind cur
    test ok bad result yes no cont ret M n K cl w s x factor fields ix,
  let c := select_code a index key frame t ty factors term single kind cur
    (conversion_branch test ok bad) result yes no cont ret in
  let p := prim_at term (generation cl) in
  lookup (root term) M = Some cl ->
  fetch M term = Some (enc_of_term (Syntax.Prim Syntax.OConvert w s [x])) ->
  fetch M factors = Some (VVec (RClass C_Term) [factor]) ->
  fetch M ty = Some (type_value w s) ->
  fetch M index = Some (V_index ix) -> fits_index ix ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  NativeCxxLogic.below n M ->
  exists j k,
    let after := State ((n,Cell 0 (VPtr (Some p))) :: M) (conversion_clock n) in
    crosses_factors factors c K (State M n) (Choose j) (Automatic n :: K) after /\
    forall E, passage E [] (Running (Choose j) (Automatic n :: K) after)
      (Running (convert_entry a ix p k) (Automatic n :: K) (tick after)).
Proof.
  intros * Get Term Factors Ty Index Fit Builder Low.
  destruct (conversion_crosses_exact a index key frame t ty factors term single kind cur
    test ok bad result yes no cont ret M n K cl w s x factor fields ix Get Term Factors Ty Index Fit Builder Low)
    as (j & First & Last).
  exists j,(define_after false a index key frame t ty factors term single kind cur test ok bad cont ret n). now split.
Qed.

Definition conversion_started i origin pre base sigma own h H d K a b c ix w s x fuel
    cq A B method j gq tree dt pending D m slot gen vt :=
  exists cl k es events saved g,
    let p := prim_at (at_cell b) (generation cl) in
    let N := (d,Cell 0 (VPtr (Some p))) :: H in
    let n := S (conversion_clock d) in let L := Automatic d :: K in
    let call := convert_entry a ix p k in
    lookup b H = Some cl /\ requests es = [] /\ requests events = [] /\
    host_walk (at_host i sigma own h c K) events (at_host i sigma own saved call L) /\
    carrying i origin base (pre ++ es) sigma own saved call L N n
       a (S pending) D m slot gen vt cq gq tree dt g A B method j /\
    fetch N p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w s [x]) /\
    fetch N (NativeCxxValue.member (at_cell a) F_fuel_) = Some (enc_fuel fuel).

(* The two argument orders may read different locations first. Their common
   target includes the by-value index and the live reference to the Prim. *)
Lemma factor_field : forall own p, NativeCxxValue.path p <> [] -> NativeUnrBufferHost.whole own p = false.
Proof.
  intros own p Proper. unfold NativeUnrBufferHost.whole. destruct (NativeCxxValue.path p);
    [contradiction|apply andb_false_r].
Qed.

(* Retain the actual continuation of the conversion call. Both argument
   orders must reach this same callback. *)
Lemma conversion_selected : forall i origin pre base sigma own h H d K a b index key frame t ty factors single
    kind cur test ok bad result yes no cont ret ix w s x factor fields,
  let c := select_code a index key frame t ty factors (at_cell b) single kind cur
    (conversion_branch test ok bad) result yes no cont ret in
  let k := define_after false a index key frame t ty factors (at_cell b) single kind cur test ok bad cont ret d in
  source i (table_reply i base) origin pre (sigma,Running c K (State H d)) ->
  client_at i (at_host i sigma own h c K) (sigma,Running c K (State H d)) ->
  fetch H (at_cell b) = Some (enc_of_term (Syntax.Prim Syntax.OConvert w s [x])) ->
  fetch H factors = Some (VVec (RClass C_Term) [factor]) -> NativeUnrBufferHost.whole own factors = false ->
  fetch H ty = Some (type_value w s) -> fetch H index = Some (V_index ix) -> fits_index ix ->
  fetch H (at_cell a) = Some (VObj C_Builder fields) ->
  exists cl es events saved,
    let p := prim_at (at_cell b) (generation cl) in
    let N := (d,Cell 0 (VPtr (Some p))) :: H in
    let L := Automatic d :: K in let call := convert_entry a ix p k in
    let target := (sigma,Running call L (State N (S (conversion_clock d)))) in
    lookup b H = Some cl /\ requests es = [] /\ requests events = [] /\
    host_walk (at_host i sigma own h c K) events (at_host i sigma own saved call L) /\
    through_call i origin (table_reply i base) (pre ++ es) target /\
    client_at i (at_host i sigma own saved call L) target.
Proof.
  intros * Before Client Term Factors Proper Ty Index Fit Builder.
  pose proof (running_below _ _ _ _ _ _ _ _ Client) as Low.
  assert (Cell : exists cl, lookup b H = Some cl).
  { unfold fetch in Term. cbn [root at_cell] in Term.
    destruct (lookup b H); [eauto|discriminate]. }
  destruct Cell as (cl & Look).
  destruct (conversion_crosses_exact a index key frame t ty factors (at_cell b) single kind cur
    test ok bad result yes no cont ret H d K cl w s x factor fields ix
    Look Term Factors Ty Index Fit Builder Low) as (order & Cross & Tail).
  destruct (read_factors _ _ _ _ _ _ _ Cross _ _ _ _ Client)
    as (es & saved & Cost & At & Path & Walk & _).
  pose proof Proper as Inside.
  unfold physical in Walk. rewrite Inside in Walk.
  set (p := prim_at (at_cell b) (generation cl)).
  set (N := (d,Cell 0 (VPtr (Some p))) :: H).
  set (F := Automatic d :: K).
  set (call := convert_entry a ix p k).
  pose proof (course_app _ _ _ _ _ _ _ _ _ _ _ Before (Path _)) as Steps.
  destruct (response_progress i origin (pre ++ es) base sigma own saved (fun _ => Choose order) F
    N (conversion_clock d) (Normal (RVal VUnit)) (fun _ => call) F (State N (S (conversion_clock d)))
    (Normal (RVal VUnit)) [] (keep_course _ _ _ _ _ Steps ltac:(intros [Bad|Bad]; discriminate)) At
    (Tail _)) as (fs & events & final & Quiet & Free & After & Through & End).
  exists cl,(es ++ fs),(es ++ events),final. split; [exact Look|].
  split; [unfold requests in *; now rewrite flat_map_app,Cost,Quiet|].
  split; [unfold requests in *; now rewrite flat_map_app,Cost,Free|].
  split; [eapply walks_together; [exact Walk|exact After]|].
  rewrite app_assoc. exact (conj Through End).
Qed.

Lemma activate_conversion_read : forall i origin pre base sigma own h H d K a b index key frame t ty factors single
    kind cur test ok bad result yes no cont ret ix w s x fuel factor fields
    cq A B method j gq tree dt pending D m slot gen vt old g,
  let c := select_code a index key frame t ty factors (at_cell b) single kind cur
    (conversion_branch test ok bad) result yes no cont ret in
  let area := Site (divisions_field a) cq A B method j in
  source i (table_reply i base) origin pre (sigma,Running c K (State H d)) ->
  client_at i (at_host i sigma own h c K) (sigma,Running c K (State H d)) ->
  retained a tree pending b (enc_of_term (Syntax.Prim Syntax.OConvert w s [x])) H ->
  linked area old gq tree dt g -> variable_link a H D m slot gen vt ->
  fetch H factors = Some (VVec (RClass C_Term) [factor]) -> NativeUnrBufferHost.whole own factors = false ->
  fetch H ty = Some (type_value w s) -> fetch H index = Some (V_index ix) -> fits_index ix ->
  fetch H (at_cell a) = Some (VObj C_Builder fields) ->
  fetch H (NativeCxxValue.member (at_cell a) F_fuel_) = Some (enc_fuel fuel) ->
  conversion_started i origin pre base sigma own h H d K a b c ix w s x fuel
    cq A B method j gq tree dt pending D m slot gen vt.
Proof.
  intros * Before Client Keep Link (Table & Bound & Vars) Factors Proper Ty Index Fit Builder Fuel.
  pose proof (running_below _ _ _ _ _ _ _ _ Client) as Low.
  pose proof (proj1 (proj2 Keep)) as Term.
  destruct (conversion_selected i origin pre base sigma own h H d K a b index key frame t ty factors single
    kind cur test ok bad result yes no cont ret ix w s x factor fields Before Client Term Factors Proper
    Ty Index Fit Builder) as (cl & es & events & final & Look & Quiet & Free & Walk & Through & End).
  set (k := define_after false a index key frame t ty factors (at_cell b) single kind cur test ok bad cont ret d).
  set (p := prim_at (at_cell b) (generation cl)).
  set (N := (d,Cell 0 (VPtr (Some p))) :: H).
  set (F := Automatic d :: K).
  set (call := convert_entry a ix p k).
  pose proof (retained_fresh _ _ _ _ _ _ _ (Cell 0 (VPtr (Some p))) Low Keep) as Still.
  destruct (retained_link i area old gq tree dt g sigma own final call F N (S (conversion_clock d))
    a pending b _ eq_refl Link Still End) as (new & Here).
  exists cl,k,es,events,final,new. split; [exact Look|].
  split; [exact Quiet|]. split; [exact Free|]. split; [exact Walk|]. split.
  { unfold carrying. split; [exact Through|]. split; [exact End|].
    split; [exact Here|]. split; [exact (proj1 Still)|].
    split; [exact Table|]. split; [exact Bound|].
    unfold N. rewrite NativeCxxLogic.fetch_there; [exact Vars|].
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Vars Low)). }
  split.
  - unfold N. rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ (Low _ _ Look)).
    unfold p, prim_at. eapply NativeCxxLogic.fetch_extend with
      (v := VAlt 3 (NativeKernelLinear.enc_prim Syntax.OConvert w s [x])); [exact Look| |reflexivity].
    eapply NativeCxxLogic.fetch_member; [exact Term|reflexivity].
  - unfold N. rewrite NativeCxxLogic.fetch_there; [exact Fuel|].
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Fuel Low)).
Qed.

Lemma activate_conversion : forall i origin pre base sigma own h H d K a b index key frame t ty factors single
    kind cur test ok bad result yes no cont ret ix w s x fuel factor fields
    cq A B method j gq tree dt pending D m slot gen vt old g,
  let c := select_code a index key frame t ty factors (at_cell b) single kind cur
    (conversion_branch test ok bad) result yes no cont ret in
  let area := Site (divisions_field a) cq A B method j in
  source i (table_reply i base) origin pre (sigma,Running c K (State H d)) ->
  client_at i (at_host i sigma own h c K) (sigma,Running c K (State H d)) ->
  retained a tree pending b (enc_of_term (Syntax.Prim Syntax.OConvert w s [x])) H ->
  linked area old gq tree dt g -> variable_link a H D m slot gen vt ->
  fetch H factors = Some (VVec (RClass C_Term) [factor]) -> NativeCxxValue.path factors <> [] ->
  fetch H ty = Some (type_value w s) -> fetch H index = Some (V_index ix) -> fits_index ix ->
  fetch H (at_cell a) = Some (VObj C_Builder fields) ->
  fetch H (NativeCxxValue.member (at_cell a) F_fuel_) = Some (enc_fuel fuel) ->
  conversion_started i origin pre base sigma own h H d K a b c ix w s x fuel
    cq A B method j gq tree dt pending D m slot gen vt.
Proof.
  intros * H0 H1 H2 H3 H4 H5 Path.
  exact (activate_conversion_read i origin pre base sigma own h H d K a b index key frame t ty
    factors single kind cur test ok bad result yes no cont ret ix w s x fuel factor fields
    cq A B method j gq tree dt pending D m slot gen vt old g H0 H1 H2 H3 H4 H5
    (factor_field own factors Path)).
Qed.

From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxSemantics
  NativeCxxMachine NativeCxxPlatform NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelLinearState NativeKernelOrderedTable NativeUnrTarget NativeUnrMachine NativeUnrLibrary
  NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers NativeUnrPlatforms
  NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableTree NativeUnrTablePickedHost
  NativeUnrTablePicks NativeUnrTableStored NativeUnrTableOrigin NativeUnrTableOwnership
  NativeUnrTableBufferFrame NativeUnrTableProjection NativeUnrTableStorage NativeUnrTableRouting NativeUnrTableAgreement
  NativeUnrTableClientPath NativeUnrTableAlive NativeUnrTableReceivers NativeUnrTableRowAccess
  NativeUnrTableSumRequest NativeUnrTableRequests NativeUnrTableRevisit.
From CppL Require NativeCxxLogic NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferSource.
From CppL Require Import NativeUnrTableNaturalInsert NativeUnrTableRegistrationInput
  NativeUnrTableRegistrationFlow NativeUnrTableRegistrationHost NativeUnrTableSites
  NativeUnrTableSubtractReference NativeUnrTableSubtractText NativeUnrTableInitialBuilder
  NativeUnrTableConstraintReturn NativeUnrTableArguments NativeUnrTableCacheMiss.
From CppL Require Import NativeUnrTableDepth NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableRegistrationPhysical NativeUnrTableBirth NativeUnrTableRegistrationNext NativeUnrTablePathMove
  NativeUnrTablePathRecurse NativeUnrTablePathStep NativeUnrTableRegistrationBound NativeUnrTableBuildLimitRun
  NativeUnrTablePathFind NativeUnrTablePathConversion NativeUnrTablePathBound NativeUnrTablePathBorrow NativeUnrTablePathProduct
  NativeUnrTableScaleProduct NativeUnrTableScaleReturn NativeUnrTableVariableFailure NativeUnrTableCompared NativeUnrTableSingleReturn NativeUnrTableLimitReturn.
From CppL Require NativeUnrTableRegistrationClient NativeUnrTableVariableSelect NativeUnrTableVariableLayout
  NativeKernelTrees NativeKernelLinearMembers NativeKernelLinearRanges NativeKernelLinearConstraints
  NativeKernelLinear NativeKernelLinearValues NativeKernelSubtractDiagnostic NativeUnrMarks NativeCxxHeapLogic
  Normalize Linear.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation runs := (walk NativeUnrTableRouting.point event NativeUnrTableRouting.stepP).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation frame_heap a M n := (memory (frame_at a M n true)).
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class
  NativeUnrMarks.table_entry NativeUnrMarks.given_here.

From CppL Require Import NativeUnrTableBuildPrefix NativeUnrTableBuildPrefixKey NativeUnrTableBuildPrefixExit
  NativeUnrTableBuildPrefixFlow NativeUnrTableBuildPoly NativeUnrTableBuildMonomials NativeUnrTableBuildFactorResult.
From CppL Require NativeKernelInterface NativeUnrTablePathValue NativeUnrBufferEvidence.
From CppL Require Import NativeUnrTableBuildFactor NativeUnrTableBuildFactorCalls NativeUnrTableBuildFactorFlow
  NativeUnrTableBuildBounded NativeUnrTableBuildRead NativeUnrTableBuildReturn NativeUnrTableExpressionFrame
  NativeUnrTableClientCalls NativeUnrTableRegistrationConstrain NativeUnrTableSubtractResult.
From CppL Require NativeCxxOrderBridge NativeKernelLinearSteps NativeUnrTableCallbacks NativeUnrTablePathValue.

Lemma direct_path : forall i tau own held a ty q n f idx b sf cv result yes no M d K w s parts ix,
  let arg := borrowed ty q in
  let cont := after_selected a arg n f final_index idx in
  let ret := index_exit Return n in
  let cmd := select_code a (at_cell idx) (at_cell f) (at_cell (S n)) (RClass 9%positive) ty q
    (at_cell b) (at_cell sf) variable_kind None cv result yes no
    (fun env => run_statement variable_kind None env SSkip cont) (fun v => Leave (Leave (ret v))) in
  let done := fun v => Leave (Leave (ret (CReturn v))) in
  NativeCxxValue.path q <> [] ->
  fetch M (at_cell b) = Some (enc_of_term (Normalize.rfactors w s parts)) ->
  fetch M q = Some (factor_vector parts) -> fetch M (at_cell idx) = Some (V_index ix) -> fits_index ix ->
  fetch M ty = Some (type_value w s) ->
  parts <> [] -> fits_size (List.length parts) -> every NativeKernelTrees.term_fits parts ->
  branch w s parts = Direct ->
  client_at i (at_host i tau own held cmd K) (tau,Running cmd K (State M d)) ->
  exists h events saved,
    let target := done (as_index ix) in
    client_at i (at_host i tau own saved target K) (tau,Running target K (State M h)) /\
    (forall pi, course drawing reply event count (stepping i) pi
      (tau,Running cmd K (State M d)) events (tau,Running target K (State M h))) /\
    walk NativeUnrBufferEndpoint.point event non_table_step
      (at_host i tau own held cmd K) events (at_host i tau own saved target K).
Proof.
  intros * Path Term Facts Index Fit TypeAt Nonempty Size Good DirectCase At.
  assert (Open : NativeUnrBufferHost.whole own q = false).
  { unfold NativeUnrBufferHost.whole. destruct (NativeCxxValue.path q);[contradiction|now rewrite andb_false_r]. }
  destruct (NativeUnrTableVariableSelect.direct_selection a ty q n f idx b sf Return cv result yes no
    M d K w s parts ix (running_below _ _ _ _ _ _ _ _ At) Term Facts Index TypeAt
    Fit Nonempty Size Good DirectCase) as (h & Read).
  destruct (NativeUnrTableRegistrationClient.read_factors _ _ _ _ _ _ _ Read i tau own held At)
    as (events & saved & _ & Last & Course & Walk & _).
  unfold NativeUnrTableRegistrationClient.physical in Walk. rewrite Open in Walk.
  exists h,events,saved. exact (conj Last (conj Course Walk)).
Qed.

Definition read_result start i init es z tau own ret K st answer :=
  exists pre, only_reads i init start pre /\ result_at pre i init es z tau own ret K st answer.

Lemma read_forget : forall start i init es z tau own ret K st answer,
  read_result start i init es z tau own ret K st answer ->
  past_result i init es z tau own ret K st answer.
Proof. intros * (pre & _ & Run). now exists pre. Qed.

Lemma read_clear : forall start i init es z a tau own ret K st answer,
  clear_fields i init a start -> read_result start i init es z tau own ret K st answer ->
  clear_result i init es z a tau own ret K st answer.
Proof.
  intros * Before (pre & Flow & Run). exists pre.
  exact (conj (clear_through_reads _ _ _ _ _ Before Flow) Run).
Qed.

Lemma read_join : forall start pre i init es z tau own ret K st answer,
  only_reads i init start pre -> read_result pre i init es z tau own ret K st answer ->
  read_result start i init es z tau own ret K st answer.
Proof.
  intros * Before (next & Flow & Run). exists next.
  exact (conj (through_join _ _ _ _ _ _ Before Flow) Run).
Qed.

Lemma read_advance : forall start i init es z tau own k K M d prior ret J u result cost dest,
  calling (snd z) = Some dest ->
  read_result start i init es z tau own k K (State M d) prior ->
  passage (actual i) cost (ends k K (State M d) prior) (ends ret J u result) ->
  read_result start i init es z tau own ret J u result.
Proof.
  intros * End (pre & Flow & Run) Text.
  exact (read_join _ _ _ _ _ _ _ _ _ _ _ _ Flow
    (advance_result_at pre i init es z tau own k K M d prior ret J u result cost dest End Run Text)).
Qed.

Lemma direct_in_run : forall pre i init es z tau own a ty q n f idx b sf cv result yes no M d K w s parts ix dest,
  let arg := borrowed ty q in
  let cont := after_selected a arg n f final_index idx in
  let ret := index_exit Return n in
  let cmd := select_code a (at_cell idx) (at_cell f) (at_cell (S n)) (RClass 9%positive) ty q
    (at_cell b) (at_cell sf) variable_kind None cv result yes no
    (fun env => run_statement variable_kind None env SSkip cont) (fun v => Leave (Leave (ret v))) in
  let done := fun v => Leave (Leave (ret (CReturn v))) in
  calling (snd z) = Some dest ->
  NativeCxxValue.path q <> [] ->
  fetch M (at_cell b) = Some (enc_of_term (Normalize.rfactors w s parts)) ->
  fetch M q = Some (factor_vector parts) -> fetch M (at_cell idx) = Some (V_index ix) -> fits_index ix ->
  fetch M ty = Some (type_value w s) ->
  parts <> [] -> fits_size (List.length parts) -> every NativeKernelTrees.term_fits parts ->
  branch w s parts = Direct ->
  result_at pre i init es z tau own (fun _ => cmd) K (State M d) (Normal (accepted VUnit)) ->
  exists h later, only_reads i init pre later /\ result_at later i init es z tau own done K (State M h) (Normal (as_index ix)).
Proof.
  intros * End Path Term Facts Index Fits TypeAt Nonempty Size Good DirectCase
    ([data point] & post & out & held & Cut & Beg & Tail & Here & At).
  cbn [snd] in Here. subst point.
  destruct (direct_path i tau own held a ty q n f idx b sf cv result yes no M d K w s parts ix
    Path Term Facts Index Fits TypeAt Nonempty Size Good DirectCase At)
    as (h & events & saved & Last & _ & Walk).
  destruct (client_prefix _ _ _ Walk data out post z dest Tail End)
    as (final & suffix & Parts & Steps & Rest).
  exists h,(pre ++ events). split.
  { exact (through_client _ _ _ _ _ _ _ _ Beg (ex_intro _ out eq_refl) Walk). }
  eexists _,suffix,out,saved.
  split;[now rewrite Cut,Parts,app_assoc|].
  split;[exact (routed_join _ _ _ _ _ Beg Steps)|].
  exact (conj Rest (conj eq_refl Last)).
Qed.

Lemma choose_in_run : forall pre i init es z tau own K M d k dest,
  calling (snd z) = Some dest ->
  result_at pre i init es z tau own (fun _ => Choose k) K (State M d) (Normal (as_index 0)) ->
  exists later, only_reads i init pre later /\ result_at later i init es z tau own (fun _ => k (turn (actual i) d)) K (State M (S d)) (Normal (as_index 0)).
Proof.
  intros * End ([r y] & post & out & h & Cut & Beg & Tail & Here & At).
  cbn [snd] in Here. subst y.
  assert (Pick : client_trace (actual i) (Running (Choose k) K (State M d)) [Tick]
    (Running (k (turn (actual i) d)) K (State M (S d)))).
  { econstructor; [split;[reflexivity|intros;exact (conj I eq_refl)]|intros;reflexivity|constructor]. }
  destruct (client_from_trace _ _ _ _ _ _ _ _ _ _ _ _ _ At Pick) as (saved & Walk & Done).
  destruct (client_prefix _ _ _ Walk r out post z dest Tail End) as (q & rest & Parts & Steps & Rest).
  exists (pre ++ [Tick]). split.
  { exact (through_client _ _ _ _ _ _ _ _ Beg (ex_intro _ out eq_refl) Walk). }
  eexists _,rest,out,saved.
  split;[now rewrite Cut,Parts,app_assoc|]. split;[exact (routed_join _ _ _ _ _ Beg Steps)|].
  exact (conj Rest (conj eq_refl Done)).
Qed.

Lemma scalar_call_in_run : forall pre i init es z tau own K M d k center w s cf a cls fields dest j args,
  let c := Invoke j args k in
  let E := replying (environment i) (reply_at (actual i)) in
  owed i -> fit (environment i) -> calling (snd z) = Some dest ->
  fetch M (at_cell a) = Some (VObj cls fields) -> (exists cl, M = update a cl M) ->
  NativeUnrBufferReview.client_number j = true ->
  (NativeCxxLogic.below d M ->
    exists b result, d <= b /\ scalar_reply center w s cf result /\
      NativeUnrTablePickedDivisions.reports E (Invoke j args) (State M d)
        (NativeUnrTableStack.charged E result) (State M b) result) ->
  forall entry, result_at pre i init es z tau own (fun _ => c) K (State M d) (Normal entry) ->
  exists picks b result, d <= b /\ scalar_reply center w s cf result /\
    exists later, only_reads i init pre later /\ result_at later i init es z picks own k K (State M b) result.
Proof.
  intros * Ow Fit End Obj Same Number Reported entry
    ([r y] & post & out & h & Cut & Beg & Tail & Here & At).
  cbn [snd] in Here. subst y.
  destruct (Reported (running_below _ _ _ _ _ _ _ _ At)) as (b & result & Time & Value & Report).
  destruct (project_client i (reply_at (actual i)) tau own h j args k K M d _
    a cls fields M b result At Obj Same Time Number Report)
    as (events & picks & cl & _ & _ & Done & Walk).
  destruct (client_prefix _ _ _ (Walk Ow Fit eq_refl) r out post z dest Tail End)
    as (q & rest & Parts & Steps & Rest).
  exists picks,b,result. split;[exact Time|]. split;[exact Value|].
  exists (pre ++ events). split.
  { exact (through_client _ _ _ _ _ _ _ _ Beg (ex_intro _ out eq_refl) (Walk Ow Fit eq_refl)). }
  eexists _,rest,out,(replaced a cl b h).
  split;[now rewrite Cut,Parts,app_assoc|]. split;[exact (routed_join _ _ _ _ _ Beg Steps)|].
  exact (conj Rest (conj eq_refl Done)).
Qed.

Lemma scalar_in_run : forall pre i init es z tau own K M d k ty w s cf a fields dest,
  let c := Invoke 432 (centered_args ty cf) k in
  owed i -> fit (environment i) -> calling (snd z) = Some dest ->
  fetch M (at_cell a) = Some (VObj C_Expression fields) -> (exists cl, M = update a cl M) ->
  fetch M ty = Some (type_value w s) -> Syntax.int_ty_ok w s = true -> fits_wide cf ->
  result_at pre i init es z tau own (fun _ => c) K (State M d) (Normal (as_index 0)) ->
  exists picks b result, d <= b /\ scalar_reply true w s cf result /\
    exists later, only_reads i init pre later /\ result_at later i init es z picks own k K (State M b) result.
Proof.
  intros * Ow Fit End Obj Same Typed Width Wide Reached.
  exact (scalar_call_in_run pre i init es z tau own K M d k true w s cf a C_Expression fields dest
    432 (centered_args ty cf) Ow Fit End Obj Same ltac:(vm_compute;reflexivity)
    (fun Low => scalar_report _ true M d ty w s cf Low Typed Width Wide) (as_index 0) Reached).
Qed.

Definition factor_operand pre i init es z own M n a term ty f key d F w s poly b cf route :=
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let L := factor_cells M d w s poly 0 [] b 0 in let amount := operand_amount route w cf in
  let next := after_factor (after_operand env (prepared_exit n) d w route) in
  (exists tau c args,
     let cmd := factor_write d b args next in
     fits_wide amount /\ insert_arguments T_terms L 137 args (V_wide amount) (V_wide amount) /\
     read_result pre i init es z tau own (fun _ => cmd) (Automatic b :: K) (State L c) (Normal (as_index 0))) \/
  (exists tau c e, NativeCxxLogic.only_allocation e /\
     past_result i init es z tau own (fun v => prepared_exit n (CReturn v)) F (State M c) (Thrown e)).

Lemma factor_operand_in_run : forall pre i init es z tau own M n a term ty f key d F w s poly b cf parts route dest,
  let N := expression_cells M d w s poly 0 [] 0 in let env := prepared_env a term ty n f key in
  let K := expression_stack d F in let ret := prepared_exit n in let k := factor_callback env ret d w 0 route in
  owed i -> fit (environment i) -> calling (snd z) = Some dest ->
  NativeCxxLogic.below d M -> fetch M ty = Some (type_value w s) -> Syntax.int_ty_ok w s = true ->
  nth_error (fst poly) 0 = Some (parts,cf) -> fits_wide cf ->
  result_at pre i init es z tau own k K (State N b) (Normal (as_index 0)) ->
  factor_operand pre i init es z own M n a term ty f key d F w s poly b cf route.
Proof.
  intros * Ow Fit End Below Typed Width Item Wide Past.
  assert (Fresh : S d < b).
  { destruct Past as (x & post & out & h & _ & _ & _ & _ & At).
    exact (running_below _ _ _ _ _ _ _ _ At (S d) _ (NativeCxxHeapLogic.lookup_cons_eq _ _ _)). }
  assert (Index : fits_index 0) by (unfold fits_index;lia).
  set (L := factor_cells M d w s poly 0 [] b 0).
  unfold factor_operand. cbv zeta. fold env K L ret.
  destruct route as [ps|].
  2: { left. exists tau,(S (S b)),[RVal (V_wide 1)].
       assert (One : fits_wide 1) by (unfold fits_wide;lia).
       split;[exact One|]. split;[apply EmplaceValue;exact (simple_wide _ One)|].
       refine (advance_result_at pre i init es z tau own k K N b (Normal (as_index 0)) _ _ _ _ [] dest End Past _).
       exact (single_write (actual i) M n a term ty f key d K w s poly 0 [] b 0
         (after_case env ret d) Index). }
  destruct w as [|w].
  { left. exists tau,(S (S b)),[RLoc (NativeCxxValue.member (NativeUnrTablePathValue.item_at d 0 0)
      NativeKernelLinear.F_coefficient)].
    split;[exact Wide|]. split.
    - apply EmplaceLocal;[|exact (simple_wide _ Wide)].
      assert (Read : lookup d L = Some (Cell 0 (NativeUnrTablePathValue.read_object 0 s poly))).
      { unfold L,factor_cells,expression_cells.
        do 2 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
      eapply NativeCxxLogic.fetch_member;[exact (NativeUnrTablePathValue.read_item _ _ _ _ _ _ _ _ Read Item)|reflexivity].
    - refine (advance_result_at pre i init es z tau own k K N b (Normal (as_index 0)) _ _ _ _ [] dest End Past _).
      exact (exact_write (actual i) M n a term ty f key d K 0 s poly 0 [] b 0
        (after_terms env ret d true) 0 ps Index). }
  destruct (bounded_write (actual i) M n a term ty f key d K (S w) s poly 0 [] b 0
    (after_terms env ret d false) 0 ps cf parts Fresh Item Wide Index) as (choose & Head & Both).
  set (J := Automatic b :: K).
  pose proof (advance_result_at pre i init es z tau own k K N b (Normal (as_index 0)) (fun _ => Choose choose)
    J (State L (S b)) (Normal (as_index 0)) [] dest End Past Head) as (p1 & R1 & Start).
  pose proof (choose_in_run p1 _ _ _ _ _ _ _ _ _ _ _ End Start) as (p2 & R2 & Pick).
  destruct (Both (turn (actual i) (S b))) as (resume & Enter & Resume).
  set (hit := Invoke 432 (centered_args ty cf) resume).
  pose proof (advance_result_at p2 i init es z tau own (fun _ => choose (turn (actual i) (S b))) J L (S (S b))
    (Normal (as_index 0)) (fun _ => hit) J (State L (S (S (S b)))) (Normal (as_index 0)) []
    dest End Pick Enter) as (p3 & R3 & Beg).
  assert (TypeAt : fetch L ty = Some (type_value (S w) s)).
  { pose proof (NativeCxxLogic.fetch_root _ _ _ _ Typed Below).
    unfold L,factor_cells,expression_cells. rewrite !NativeCxxLogic.fetch_there by lia. exact Typed. }
  assert (Obj : fetch L (at_cell (S d)) = Some (enc_expression [] 0)).
  { unfold L,factor_cells,expression_cells. rewrite NativeCxxLogic.fetch_there by (change (S d <> b);lia).
    exact (NativeCxxLogic.fetch_here (S d) 0 (enc_expression [] 0) [] _). }
  assert (Same : exists cl, L = update (S d) cl L).
  { exists (Cell 0 (enc_expression [] 0)). unfold L,factor_cells,expression_cells.
    rewrite NativeCxxHeapLogic.update_cons_ne by lia. now rewrite NativeCxxHeapLogic.update_cons_eq. }
  destruct (scalar_in_run p3 _ _ _ _ _ _ _ _ _ resume ty (S w) s cf (S d) _ _ Ow Fit End Obj Same TypeAt Width Wide Beg)
    as (picks & clock & result & Later & Value & p4 & R4 & Run).
  destruct result as [v|err].
  - cbn [scalar_reply] in Value. subst v. left.
    exists picks,clock,[RVal (V_wide (Linear.centered (S w) cf))].
    pose proof (NativeKernelLinearSteps.centered_wide _ _ _ Width Wide) as Center.
    split;[exact Center|]. split;[apply EmplaceValue;exact (simple_wide _ Center)|].
    assert (Reads : only_reads i init pre p4).
    { exact (through_join _ _ _ _ _ _ R1 (through_join _ _ _ _ _ _ R2 (through_join _ _ _ _ _ _ R3 R4))). }
    refine (read_join _ _ _ _ _ _ _ _ _ _ _ _ Reads _).
    refine (advance_result_at p4 i init es z picks own resume J L clock _ _ _ _ _ [] dest End Run _).
    exact (Resume (V_wide (Linear.centered (S w) cf)) clock).
  - right. exists picks,clock,err. split;[exact Value|].
    refine (advance_result i init es z picks own resume J L clock (Thrown err) _ _ _ _ [] dest End (ex_intro _ p4 Run) _).
    apply pass_drop. apply pass_drop. apply pass_drop. apply resting.
Qed.

Definition expression_resumed pre i init es z a tau own k K base ty w s parts N b (res : ending rv) :=
  exists term n f key d M cf ms v F U,
    let poly := ((parts,cf)::ms,v) in let env := prepared_env a term ty n f key in
    let route := first_route poly d in let ret := fun v => prepared_exit n (CReturn v) in
    base = expression_cells M d w s poly 0 [] 0 /\
    K = expression_stack d F /\ k = factor_callback env (prepared_exit n) d w 0 route /\
    a < d /\ root ty <> a /\ fetch M ty = Some (type_value w s) /\
    Syntax.int_ty_ok w s = true /\ NativeKernelLinear.polynomial_fits w s poly /\
    N = expression_cells U d w s poly 0 [] 0 /\ NativeKernelLinearMembers.moved a M U /\
    match res with
    | Normal v => (v = as_index 0 /\
        factor_operand pre i init es z own U n a term ty f key d F w s poly b cf route) \/
        exists err, v = factor_error err /\ NativeKernelInterface.core_error err /\
          past_result i init es z tau own ret F (State U (after err (S b))) (rejected_answer (actual i) b err)
    | Thrown e => past_result i init es z tau own ret F (State U b) (Thrown e)
    end.

Lemma factor_in_caller : forall pre i init es z a tau own k K base ty w s parts N b res dest,
  owed i -> fit (environment i) -> calling (snd z) = Some dest -> factor_caller a base k K ty w s parts ->
  NativeKernelLinearMembers.moved a base N ->
  result_at pre i init es z tau own k K (State N b) res ->
  (res = Normal (as_index 0) \/ (exists err, res = Normal (factor_error err) /\ NativeKernelInterface.core_error err) \/
     exists e, res = Thrown e) ->
  expression_resumed pre i init es z a tau own k K base ty w s parts N b res.
Proof.
  intros * Ow Fit End (term & n & f & key & d & M & cf & ms & v & F & -> & -> & -> & Low & Apart & Typed & Width & Good & Below)
    (cl & ->) Past Kind.
  set (poly := ((parts,cf)::ms,v)) in *.
  set (U := update a cl M).
  assert (Eq : update a cl (expression_cells M d w s poly 0 [] 0) = expression_cells U d w s poly 0 [] 0).
  { unfold expression_cells. rewrite !NativeCxxHeapLogic.update_cons_ne by lia. reflexivity. }
  rewrite Eq in Past. exists term,n,f,key,d,M,cf,ms,v,F,U.
  split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
  split;[exact Low|]. split;[exact Apart|]. split;[exact Typed|]. split;[exact Width|]. split;[exact Good|].
  split;[exact Eq|]. split;[now exists cl|].
  set (env := prepared_env a term ty n f key) in *. set (route := first_route poly d) in *.
  set (ret := fun u => prepared_exit n (CReturn u)).
  set (cb := factor_callback env (prepared_exit n) d w 0 route) in *.
  set (P := expression_cells U d w s poly 0 [] 0) in *.
  destruct Kind as [->|[(err & -> & Error)|(err & ->)]].
  - left. split;[reflexivity|].
    assert (TypeAt : fetch U ty = Some (type_value w s)).
    { unfold U,fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Apart. exact Typed. }
    destruct (every_nth _ _ _ _ _ (proj1 (proj2 (proj2 Good)))
      (eq_refl : nth_error (fst poly) 0 = Some (parts,cf))) as (_ & _ & Wide).
    exact (factor_operand_in_run pre i init es z tau own U n a term ty f key d F w s poly b cf parts route dest
      Ow Fit End (NativeCxxHeapLogic.below_update _ _ _ _ Below) TypeAt Width eq_refl
      (NativeKernelLinearSteps.residue_wide w s cf Width (proj1 Wide)) Past).
  - right. exists err. split;[reflexivity|]. split;[exact Error|].
    refine (advance_result i init es z tau own cb (expression_stack d F) P b (Normal (factor_error err)) ret F
      (State U (after err (S b))) (rejected_answer (actual i) b err) _ dest End (ex_intro _ pre Past) _).
    refine (passage_join _ _ _ _ [] _ (factor_rejected (actual i) P n a term ty f key d
      (expression_stack d F) w 0 route b err (prepared_exit n) Error) _).
    unfold rejected_answer. destruct (refusal (actual i) err (S b)).
    + apply pass_drop. apply pass_drop. apply resting.
    + destruct route;apply pass_leave;apply pass_leave;apply resting.
  - refine (advance_result i init es z tau own cb (expression_stack d F) P b (Thrown err)
      ret F (State U b) (Thrown err) [] dest End (ex_intro _ pre Past) _).
    apply pass_drop. apply pass_drop. apply resting.
Qed.
Definition variable_return_at (P : list event -> NativeCxxLogic.heap -> Prop) i init es z a tau own k K r base ty w s parts d res :=
  exists R N pre,
    NativeKernelLinearMembers.moved a base R /\
    NativeKernelLinear.level_at R a r /\
    assign false R (NativeKernelLinearRanges.fuel_place a) (raised_fuel r) = Some N /\
    P pre N /\ result_at pre i init es z tau own k K (State N d) res /\
    expression_resumed pre i init es z a tau own k K base ty w s parts N d res /\
    (res = Normal (as_index 0) \/ (exists err, res = Normal (factor_error err) /\ NativeKernelInterface.core_error err) \/
       exists e, res = Thrown e).
Definition variable_return := variable_return_at (fun _ _ => True).

Lemma return_to_factor : forall i init es z a tau own k K r base ty w s parts R V d res dest,
  owed i -> fit (environment i) -> calling (snd z) = Some dest -> factor_caller a base k K ty w s parts ->
  NativeKernelLinearMembers.moved a base R -> NativeKernelLinear.level_at R a r ->
  assign false R (NativeKernelLinearRanges.fuel_place a) (raised_fuel r) = Some V ->
  (res = Normal (as_index 0) \/ (exists err, res = Normal (factor_error err) /\ NativeKernelInterface.core_error err) \/
     exists e, res = Thrown e) ->
  forall pre, result_at pre i init es z tau own k K (State V d) res ->
  forall P : list event -> NativeCxxLogic.heap -> Prop, P pre V ->
  variable_return_at P i init es z a tau own k K r base ty w s parts d res.
Proof.
  intros * Ow Fit End Origin Moved Level Put Kind pre Past P Keep. exists R,V,pre.
  split;[exact Moved|]. split;[exact Level|]. split;[exact Put|]. split;[exact Keep|]. split;[exact Past|]. split;[|exact Kind].
  refine (factor_in_caller pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ow Fit End Origin _ Past Kind).
  destruct (NativeUnrTableVariableLayout.assignment_root _ _ _ _ _ Put) as [cl ->].
  now apply NativeKernelLinearMembers.moved_step.
Qed.
From CppL Require Import NativeUnrTableVariableState.


Definition index_result_for (keep : list event -> Prop) i init es z a tau own k K r base ty w s parts n b res :=
  variable_return_at (fun pre V => res = Normal (as_index 0) ->
    live_index i init es k K n V b /\ keep pre) i init es z a tau own k K r base ty w s parts b res.
Definition index_result i init es z a := index_result_for (clear_fields i init a) i init es z a.
Lemma release_index_in_run : forall pre i init es z a tau own k K r n f idx b sf x y t cell R d res V dest,
  let N := (sf,cell) :: (b,x) :: (idx,y) :: (f,t) :: frame_heap a R n in
  let F := Automatic sf :: Automatic b :: Automatic idx :: Automatic f :: division_stack n k K in
  let ret := fun v => Leave (Leave (index_exit Return n (CReturn v))) in
  calling (snd z) = Some dest -> a < n -> NativeKernelLinear.level_at R a r ->
  assign false R (NativeKernelLinearRanges.fuel_place a) (raised_fuel r) = Some V ->
  result_at pre i init es z tau own ret F (State N d) res ->
  read_result pre i init es z tau own k K (State V d) res.
Proof.
  intros * End Low Level Put Past.
  refine (advance_result_at pre i init es z tau own ret F N d res k K (State V d) res [] dest End Past _).
  destruct res as [v|err].
  - exact (passage_stack (actual i) [] _ _ k K (NativeUnrTableVariableLayout.returned_locals
      (actual i) a R n r V f t idx y b x sf cell d v Low Level Put)).
  - unfold N. cbn [ends]. do 4 apply pass_drop.
    exact (release_raised (actual i) a R n V r d k K err Low Level Put).
Qed.

Lemma index_exit_in_run : forall i init es z a tau own k K r base ty w s parts n f idx b sf x y t cell R d res dest,
  let N := (sf,cell) :: (b,x) :: (idx,y) :: (f,t) :: frame_heap a R n in
  let F := Automatic sf :: Automatic b :: Automatic idx :: Automatic f :: division_stack n k K in
  let ret := fun v => Leave (Leave (index_exit Return n (CReturn v))) in
  owed i -> fit (environment i) -> calling (snd z) = Some dest -> a < n -> factor_caller a base k K ty w s parts ->
  NativeKernelLinearMembers.moved a base R -> NativeKernelLinear.level_at R a r ->
  (res = Normal (as_index 0) \/ (exists err, res = Normal (factor_error err) /\ NativeKernelInterface.core_error err) \/
     exists e, res = Thrown e) ->
  forall pre, result_at pre i init es z tau own ret F (State N d) res ->
  forall keep : list event -> Prop,
  (res = Normal (as_index 0) -> forall later, only_reads i init pre later -> keep later) ->
  index_result_for keep i init es z a tau own k K r base ty w s parts n d res.
Proof.
  intros * Ow Fit End Low Origin Moved Level Kind pre Past keep Preserve.
  destruct (level_raise _ _ _ Level) as [V Put].
  destruct (release_index_in_run pre i init es z a tau own k K r n f idx b sf x y t cell R d res V dest
    End Low Level Put Past) as (later & Reads & Last).
  refine (return_to_factor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d _ _ Ow Fit End Origin Moved Level Put Kind
    later Last _ _).
  intros ->. split;[|exact (Preserve eq_refl later Reads)].
  exact (record_index i init es z a tau own k K n f idx b sf x y t cell R r V d Low Level Put (ex_intro _ pre Past)).
Qed.

Lemma refusal_allocation : forall E v c e,
  refusal E v c = Some e -> NativeCxxLogic.only_allocation e.
Proof.
  intros * Fail. unfold refusal in Fail.
  destruct (owns_storage v);[exact (serve_kind _ _ _ _ _ Fail)|discriminate].
Qed.

Definition failed_as (wrap : value -> rv) (allow : exception_kind -> Prop) (result : ending rv) :=
  (exists err, result = Normal (wrap err) /\ NativeKernelInterface.core_error err) \/
  (exists e, result = Thrown e /\ allow e).

Lemma index_refused : forall E d err,
  NativeKernelInterface.core_error err ->
  failed_as factor_error NativeCxxLogic.only_allocation (refused_index E d err).
Proof.
  intros * Core. unfold refused_index. destruct (refusal E err (S d)) as [e|] eqn:Cost.
  - right. exists e. exact (conj eq_refl (refusal_allocation _ _ _ _ Cost)).
  - left. exists err. exact (conj eq_refl Core).
Qed.

Definition factor_return_at (keep : NativeCxxLogic.heap -> Prop -> Prop)
    i init es z a tau own k K r base ty q n f idx b sf cv result yes no w s parts :=
  (exists d res, ((res = Normal (as_index 0) /\ branch w s parts = Direct) \/
                  failed_as factor_error NativeCxxLogic.only_allocation res) /\
     index_result i init es z a tau own k K r base ty w s parts n d res) \/
  (branch w s parts <> Direct /\
   exists R x y t cell d,
     let M := (sf,cell) :: (b,x) :: (idx,y) :: (f,t) :: frame_heap a R n in
     let F := Automatic sf :: Automatic b :: Automatic idx :: Automatic f :: division_stack n k K in
     let cont := after_selected a (borrowed ty q) n f final_index idx in
     let ret := index_exit Return n in
     let cmd := select_code a (at_cell idx) (at_cell f) (at_cell (S n)) (RClass 9%positive) ty q
       (at_cell b) (at_cell sf) variable_kind None cv result yes no
       (fun env => run_statement variable_kind None env SSkip cont) (fun v => Leave (Leave (ret v))) in
     NativeKernelLinearMembers.moved a base R /\ NativeKernelLinear.level_at R a r /\
     fetch M (at_cell b) = Some (enc_of_term (Normalize.rfactors w s parts)) /\
     fetch M q = Some (factor_vector parts) /\ fetch M (at_cell idx) = Some (V_index 0) /\
     fetch M ty = Some (type_value w s) /\
     keep M (clear_result i init es z a tau own (fun _ => cmd) F (State M d) (Normal (accepted VUnit)))).

Definition factor_return := factor_return_at (fun _ P => P).

Lemma factor_selected_at : forall (keep : NativeCxxLogic.heap -> Prop -> Prop) i init es z a tau own k K r base ty q n f idx b sf cv result yes no w s parts
    M R x y t cell d res dest,
  let F := Automatic sf :: Automatic b :: Automatic idx :: Automatic f :: division_stack n k K in
  let cont := after_selected a (borrowed ty q) n f final_index idx in
  let ret := index_exit Return n in
  let cmd := select_code a (at_cell idx) (at_cell f) (at_cell (S n)) (RClass 9%positive) ty q
    (at_cell b) (at_cell sf) variable_kind None cv result yes no
    (fun env => run_statement variable_kind None env SSkip cont) (fun v => Leave (Leave (ret v))) in
  owed i -> fit (environment i) -> calling (snd z) = Some dest -> a < n -> factor_caller a base k K ty w s parts ->
  M = (sf,cell) :: (b,x) :: (idx,y) :: (f,t) :: frame_heap a R n ->
  NativeKernelLinearMembers.moved a base R -> NativeKernelLinear.level_at R a r ->
  NativeCxxValue.path q <> [] ->
  fetch M (at_cell b) = Some (enc_of_term (Normalize.rfactors w s parts)) ->
  fetch M q = Some (factor_vector parts) -> fetch M (at_cell idx) = Some (V_index 0) ->
  fetch M ty = Some (type_value w s) ->
  parts <> [] -> fits_size (List.length parts) -> every NativeKernelTrees.term_fits parts ->
  limit_reply res ->
  selected_response i init es z a tau own F cmd ret M d res ->
  (res = Normal (accepted VUnit) -> forall P : Prop, P -> keep M P) ->
  match res with
  | Normal _ => factor_return_at keep i init es z a tau own k K r base ty q n f idx b sf cv result yes no w s parts
  | Thrown e => index_result i init es z a tau own k K r base ty w s parts n d (Thrown e)
  end.
Proof.
  intros * Ow Fit End Low Origin -> Moved Level Path Term Facts Index TypeAt Nonempty Size Good Reply Past Retain.
  pose proof (index_exit_in_run i init es z a tau own k K r base ty w s parts n f idx b sf x y t cell R) as Exit.
  destruct res as [v|e].
  2: { destruct Past as [pre Past]. refine (Exit d (Thrown e) dest Ow Fit End Low Origin Moved Level (or_intror (or_intror (ex_intro _ e eq_refl))) pre Past _ _). discriminate. }
  destruct Reply as [->|(msg & -> & _)].
  - assert (Which : branch w s parts = Direct \/ branch w s parts <> Direct)
      by (destruct (branch w s parts);[now left|right;discriminate|right;discriminate]).
    destruct Which as [DirectCase|Nested].
    + destruct Past as (pre & Clear & Past).
      destruct (direct_in_run pre i init es z tau own a ty q n f idx b sf cv result yes no _ (S d) F w s parts 0
        dest End Path Term Facts Index ltac:(unfold fits_index;lia) TypeAt Nonempty Size Good DirectCase Past) as (h & middle & Flow & Last).
      left. exists h,(Normal (as_index 0)). split;[left;exact (conj eq_refl DirectCase)|].
      refine (Exit h _ dest Ow Fit End Low Origin Moved Level (or_introl eq_refl) middle Last _ _).
      intros _ later Reads. exact (clear_through_reads _ _ _ _ _ Clear (through_join _ _ _ _ _ _ Flow Reads)).
    + right. split;[exact Nested|]. exists R,x,y,t,cell,(S d).
      exact (conj Moved (conj Level (conj Term (conj Facts (conj Index (conj TypeAt (Retain eq_refl _ Past))))))).
  - left. set (err := NativeKernelSubtractDiagnostic.malformed msg) in *.
    exists (after err (S d)),(refused_index (actual i) d err). split.
    { right. apply index_refused. exists 6%Z,msg;split;[lia|reflexivity]. }
    destruct Past as [pre Past].
    refine (Exit (after err (S d)) (refused_index (actual i) d err) dest Ow Fit End Low Origin Moved Level _ pre Past _ _).
    2: { unfold refused_index. destruct (refusal _ _ _);discriminate. }
    right. unfold refused_index. destruct (refusal (actual i) err (S d)).
    + right. eexists. reflexivity.
    + left. exists err. split;[reflexivity|]. exists 6%Z,msg;split;[lia|reflexivity].
Qed.

Lemma factor_selected : forall i init es z a tau own k K r base ty q n f idx b sf cv result yes no w s parts
    M R x y t cell d res dest,
  let F := Automatic sf :: Automatic b :: Automatic idx :: Automatic f :: division_stack n k K in
  let cont := after_selected a (borrowed ty q) n f final_index idx in
  let ret := index_exit Return n in
  let cmd := select_code a (at_cell idx) (at_cell f) (at_cell (S n)) (RClass 9%positive) ty q
    (at_cell b) (at_cell sf) variable_kind None cv result yes no
    (fun env => run_statement variable_kind None env SSkip cont) (fun v => Leave (Leave (ret v))) in
  owed i -> fit (environment i) -> calling (snd z) = Some dest -> a < n -> factor_caller a base k K ty w s parts ->
  M = (sf,cell) :: (b,x) :: (idx,y) :: (f,t) :: frame_heap a R n ->
  NativeKernelLinearMembers.moved a base R -> NativeKernelLinear.level_at R a r ->
  NativeCxxValue.path q <> [] ->
  fetch M (at_cell b) = Some (enc_of_term (Normalize.rfactors w s parts)) ->
  fetch M q = Some (factor_vector parts) -> fetch M (at_cell idx) = Some (V_index 0) ->
  fetch M ty = Some (type_value w s) ->
  parts <> [] -> fits_size (List.length parts) -> every NativeKernelTrees.term_fits parts ->
  limit_reply res ->
  selected_response i init es z a tau own F cmd ret M d res ->
  match res with
  | Normal _ => factor_return i init es z a tau own k K r base ty q n f idx b sf cv result yes no w s parts
  | Thrown e => index_result i init es z a tau own k K r base ty w s parts n d (Thrown e)
  end.
Proof.
  intros * Ow Fit End Low Origin Layout Moved Level Path Term Facts Index TypeAt Nonempty Size Good Reply Past.
  exact (factor_selected_at (fun _ P => P) i init es z a tau own k K r base ty q n f idx b sf cv result yes no
    w s parts M R x y t cell d res dest Ow Fit End Low Origin Layout Moved Level Path Term Facts Index
    TypeAt Nonempty Size Good Reply Past (fun _ _ proof => proof)).
Qed.

Lemma level_field : forall M N a r,
  let p := NativeCxxValue.member (at_cell a) F_fuel_ in
  fetch N p = fetch M p -> NativeKernelLinear.level_at M a r -> NativeKernelLinear.level_at N a r.
Proof.
  intros * Equal Level.
  assert (Field : forall L, fetch L (NativeKernelLinearRanges.fuel_place a) =
      match fetch L p with Some v => step_get (PField F_remaining_) v | None => None end).
  { intro L. unfold fetch. change (root p) with a. change (root (NativeKernelLinearRanges.fuel_place a)) with a.
    destruct (lookup a L) as [cl|];[|reflexivity].
    change (path_get [PField F_fuel_;PField F_remaining_] (contents cl) =
      match path_get [PField F_fuel_] (contents cl) with Some v => step_get (PField F_remaining_) v | None => None end).
    cbn [path_get]. destruct (step_get (PField F_fuel_) (contents cl)) as [v|];[|reflexivity].
    now destruct (step_get (PField F_remaining_) v). }
  change (fetch N (NativeKernelLinearRanges.fuel_place a) = Some (V_index r)).
  rewrite Field,Equal,<- Field. exact Level.
Qed.
Definition selection_write (keep : NativeCxxLogic.heap -> Prop -> Prop) M sf a w s :=
  let L := (sf,Cell 1 (enc_expression [(0,1%Z)] 0)) :: M in
  (w = 0 -> forall P : Prop, P -> keep L P) /\
  (forall g H cs j ys, lookup a L = Some (Cell g (around H cs)) ->
     NativeKernelLinear.machine_width w ->
     bounds_written g cs [(0,1%Z)] 0 w s negative_terms 0 j ys ->
     forall P : Prop, P -> keep (update a (Cell j (around H ys)) L) P).

Lemma selection_return_at : forall (keep : NativeCxxLogic.heap -> Prop -> Prop) i init es z a tau own k K r base ty q n f idx b sf cv result yes no w s parts
    M Z x y t dest,
  let J := Automatic b :: Automatic idx :: Automatic f :: division_stack n k K in
  let cont := after_selected a (borrowed ty q) n f final_index idx in
  let ret := index_exit Return n in
  owed i -> fit (environment i) -> calling (snd z) = Some dest -> a < n -> n < f -> f < idx -> idx < b -> b < sf ->
  factor_caller a base k K ty w s parts ->
  M = (b,x) :: (idx,y) :: (f,t) :: frame_heap a Z n ->
  NativeKernelLinearMembers.moved a base Z -> NativeKernelLinear.level_at M a r ->
  NativeCxxLogic.below sf M -> root ty <> a -> root q <> a -> NativeCxxValue.path q <> [] ->
  fetch M (at_cell b) = Some (enc_of_term (Normalize.rfactors w s parts)) ->
  fetch M q = Some (factor_vector parts) -> fetch M (at_cell idx) = Some (V_index 0) ->
  fetch M ty = Some (type_value w s) ->
  parts <> [] -> fits_size (List.length parts) -> every NativeKernelTrees.term_fits parts ->
  selection_reached i init es z a tau own J M sf w ty (at_cell idx) (at_cell f) (at_cell (S n))
    (RClass 9%positive) q cv result yes no SSkip cont ret b ->
  selection_write keep M sf a w s ->
  factor_return_at keep i init es z a tau own k K r base ty q n f idx b sf cv result yes no w s parts.
Proof.
  intros * Ow Fit End Low Key Ix Before Fresh Origin Layout Moved Level Small Apart Other Path Term Facts Index TypeAt
    Nonempty Size Good [_ Past] [Unbounded Finite].
  assert (Strip : forall R H cell, H = (sf,cell) :: (b,x) :: (idx,y) :: (f,t) :: frame_heap a R n ->
      NativeKernelLinear.level_at H a r -> NativeKernelLinear.level_at R a r).
  { intros R H cell -> Lvl. unfold NativeKernelLinear.level_at,frame_at in Lvl. cbn [born memory next] in Lvl.
    rewrite !NativeCxxLogic.fetch_there in Lvl by (cbn [root];lia). exact Lvl. }
  assert (Old : NativeKernelLinear.level_at Z a r).
  { apply (Strip Z ((sf,Cell 1 (enc_expression [(0,1%Z)] 0)) :: M) _ ltac:(now rewrite Layout)).
    unfold NativeKernelLinear.level_at. rewrite NativeCxxLogic.fetch_there by (cbn [root];lia). exact Level. }
  set (item := Cell 1 (enc_expression [(0,1%Z)] 0)).
  set (L := (sf,item) :: M).
  assert (Read : forall p val, fetch M p = Some val -> fetch L p = Some val).
  { intros p v Get. unfold L. rewrite NativeCxxLogic.fetch_there;[exact Get|].
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Get Small)). }
  cbv zeta in Past. fold item L in Past.
  unfold single_result in Past.
  destruct (serve (actual i) (S (S sf)) 0 [Row (i_key T_terms) (i_value T_terms)]) as [err|].
  { contradiction. }
  destruct Past as [[IsZero Zero]|Positive].
  - exact (factor_selected_at keep i init es z a tau own k K r base ty q n f idx b sf cv result yes no w s parts
      L Z x y t item (S (S (S sf))) (Normal (accepted VUnit)) dest Ow Fit End Low Origin
      ltac:(unfold L;now rewrite Layout) Moved Old Path (Read _ _ Term) (Read _ _ Facts) (Read _ _ Index)
      (Read _ _ TypeAt) Nonempty Size Good (or_introl eq_refl) Zero (fun _ => Unbounded IsZero)).
  - set (j := S (S (S (S sf)))) in *.
    destruct (serve (actual i) (product_clock (S (S j))) 0 [Row (RInt (KU 32)) (RInt (KI 128))]) as [err|].
    { contradiction. }
    destruct Positive as (sign & g & h & cs & N & d & res & Typed & Width & Here & Reply & Change & Run).
    assert (Done : completed a h L d (State N d)).
    { destruct Change as (g' & cs' & Eq & _). exists g',cs'. exact (conj Eq (Nat.le_refl d)). }
    destruct (completed_view _ _ _ _ _ _ _ Here Done) as (Keep & _ & _ & Fuel & _).
    assert (Entry : lookup a M = Some (Cell g (around h cs))).
    { unfold L in Here. rewrite NativeCxxHeapLogic.lookup_cons_ne in Here by lia. exact Here. }
    rewrite Layout in Entry.
    assert (Fin : completed a h ((sf,item)::(b,x)::(idx,y)::(f,t)::frame_heap a Z n) d (State N d))
      by (rewrite <- Layout;exact Done).
    destruct (NativeUnrTableVariableLayout.completed_layout a Z n f idx b sf x y t item N d h g cs d
      Low Key Ix ltac:(lia) ltac:(lia) Entry Fin) as (R & Shape & _ & _ & Extend).
    cbn [memory] in Keep,Fuel.
    refine (factor_selected_at keep i init es z a tau own k K r base ty q n f idx b sf cv result yes no w s parts
      N R x y t item d (Normal res) dest Ow Fit End Low Origin Shape (Extend base Moved) _ Path _ _ _ _ Nonempty Size Good Reply Run _).
    + refine (Strip _ _ _ Shape _).
      refine (level_field _ _ _ _ Fuel _). unfold L.
      apply (proj2 (NativeKernelLinearConstraints.level_there sf item M a r ltac:(lia))). exact Level.
    + rewrite (Keep (at_cell b) ltac:(change (b <> a);lia)). exact (Read _ _ Term).
    + rewrite (Keep q Other). exact (Read _ _ Facts).
    + rewrite (Keep (at_cell idx) ltac:(change (idx <> a);lia)). exact (Read _ _ Index).
    + rewrite (Keep ty Apart). exact (Read _ _ TypeAt).
    + intro Success. rewrite (Read _ _ TypeAt) in Typed.
      assert (Same : sign = s) by (destruct sign,s;try reflexivity;discriminate).
      subst sign. destruct Change as (tag & ys & -> & Paid).
      exact (Finite g h cs tag ys Here Width (Paid Success)).
Qed.

Lemma selection_return : forall i init es z a tau own k K r base ty q n f idx b sf cv result yes no w s parts
    M Z x y t dest,
  let J := Automatic b :: Automatic idx :: Automatic f :: division_stack n k K in
  let cont := after_selected a (borrowed ty q) n f final_index idx in
  let ret := index_exit Return n in
  owed i -> fit (environment i) -> calling (snd z) = Some dest -> a < n -> n < f -> f < idx -> idx < b -> b < sf ->
  factor_caller a base k K ty w s parts ->
  M = (b,x) :: (idx,y) :: (f,t) :: frame_heap a Z n ->
  NativeKernelLinearMembers.moved a base Z -> NativeKernelLinear.level_at M a r ->
  NativeCxxLogic.below sf M -> root ty <> a -> root q <> a -> NativeCxxValue.path q <> [] ->
  fetch M (at_cell b) = Some (enc_of_term (Normalize.rfactors w s parts)) ->
  fetch M q = Some (factor_vector parts) -> fetch M (at_cell idx) = Some (V_index 0) ->
  fetch M ty = Some (type_value w s) ->
  parts <> [] -> fits_size (List.length parts) -> every NativeKernelTrees.term_fits parts ->
  selection_reached i init es z a tau own J M sf w ty (at_cell idx) (at_cell f) (at_cell (S n))
    (RClass 9%positive) q cv result yes no SSkip cont ret b ->
  factor_return i init es z a tau own k K r base ty q n f idx b sf cv result yes no w s parts.
Proof.
  intros * Ow Fit End Low Key Ix Before Fresh Origin Layout Moved Level Small Apart Other Path Term Facts Index
    TypeAt Nonempty Size Good Past.
  exact (selection_return_at (fun _ P => P) i init es z a tau own k K r base ty q n f idx b sf cv result yes no
    w s parts M Z x y t dest Ow Fit End Low Key Ix Before Fresh Origin Layout Moved Level Small Apart Other Path
    Term Facts Index TypeAt Nonempty Size Good Past ltac:(split;intros;assumption)).
Qed.

Definition after_selection_at (keep : NativeCxxLogic.heap -> Prop -> Prop)
    i init es z a tau own k K ty q n f idx b sf cv result yes no w s parts M T :=
  let cont := after_selected a (borrowed ty q) n f final_index idx in
  let J := Automatic b :: Automatic idx :: Automatic f :: division_stack n k K in
  selection_reached i init es z a tau own J T sf w ty (at_cell idx) (at_cell f) (at_cell (S n))
    (RClass 9%positive) q cv result yes no SSkip cont (index_exit Return n) b /\
  exists r base L,
    M = (f,Cell 0 (enc_typed w s (Normalize.rfactors w s parts))) :: frame_heap a L n /\
    a < n /\ S (S n) <= f /\ took_level a base (S r) L /\ Nat.pred fuel_bound = S r /\
    factor_return_at keep i init es z a tau own k K r base ty q n f idx b sf cv result yes no w s parts.

Definition after_selection := after_selection_at (fun _ P => P).

Lemma selected_in_run_at : forall prefix_rows (keep : NativeCxxLogic.heap -> Prop -> Prop) i init es z a tau own k K ty q n f c b sf cv result yes no w s parts
    M T N ds limits G r v dest,
  let key := Normalize.rfactors w s parts in let idx := S c in
  let J := Automatic b :: Automatic idx :: Automatic f :: division_stack n k K in
  let cont := after_selected a (borrowed ty q) n f final_index idx in
  let tail := SSeq (division_selection cv result yes no) SSkip in
  let next := with_bound a (at_cell idx) (at_cell f) (at_cell (S n)) (RClass 9%positive) ty q
          variable_kind None tail cont (index_exit Return n) (at_cell b) sf in
  let P := (b,Cell 0 (enc_of_term key)) :: N in
  owed i -> fit (environment i) -> calling (snd z) = Some dest ->
  factor_frame a M n f w s parts r ty k K -> f < idx -> idx < b -> b < sf ->
  NativeKernelLinear.builder_at M a ds limits G r (NativeUnrTableFreshTerms.constraints_only prefix_rows) ->
  NativeCxxLogic.below c M -> NativeCxxLogic.below (S b) P -> NativeCxxLogic.below sf T ->
  root ty <> a -> root q <> a -> root q <> f -> NativeCxxValue.path q <> [] ->
  fetch M q = Some (factor_vector parts) -> fetch T ty = Some (type_value w s) ->
  fetch P (at_cell f) = Some (enc_typed w s key) -> fetch P (at_cell idx) = Some (V_index 0) ->
  assign true (new_local M idx []) (variables_at a) v = Some N ->
  NativeUnrTableRegistrationFlow.recorded a f Leaf (enc_typed w s key) 0 P T ->
  registered_bounds i init es z a tau own J T sf w ty next ->
  selection_write keep T sf a w s ->
  after_selection_at keep i init es z a tau own k K ty q n f idx b sf cv result yes no w s parts M T.
Proof.
  intros prefix_rows. intros * Ow Fit End (Nonempty & Size & Good & base & L & Layout & Low & Before & Debit & _ & Budget & Origin)
    Ix Fresh New Model Small Limit Below Apart Other FKey Path Facts Typed Get Index Put Update Bounds Retain.
  pose proof (selection_in_run i init es z a tau own J T sf w ty (at_cell idx) (at_cell f)
    (at_cell (S n)) (RClass 9%positive) q cv result yes no SSkip cont (index_exit Return n) b dest End Bounds)
    as Reached.
  split;[exact Reached|]. exists r,base,L.
  split;[exact Layout|]. split;[exact Low|]. split;[exact Before|]. split;[exact Debit|]. split;[exact Budget|].
  pose proof Put as Push. rewrite Layout in Push.
  destruct (NativeUnrTableVariableLayout.recorded_layout a base n r L f idx (Cell 0 (enc_typed w s key))
    (Cell 0 (V_index 0)) N v b (Cell 0 (enc_of_term key)) Leaf (enc_typed w s key) 0 T
    Low ltac:(lia) Ix ltac:(lia) Debit Push Update) as (Z & x & y & t & Shape & _ & _ & Moved).
  assert (Extended : NativeKernelLinear.builder_at (new_local M idx []) a ds limits G r (NativeUnrTableFreshTerms.constraints_only prefix_rows)).
  { refine (NativeKernelLinearConstraints.builder_at_extends _ _ _ _ _ _ _ _ Model _).
    exact (NativeCxxLogic.extends_cons _ _ _ _ _ (NativeCxxLogic.extends_refl M) Small (Nat.le_succ_diag_r _)). }
  destruct (NativeUnrTableRegistrationBound.registered_layout _ _ _ _ _ _ _ _ _ Extended Put)
    as ((g & h & cs & Entry) & Fuel & _).
  assert (Old : lookup a P = Some (Cell g (around h cs))).
  { unfold P. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact Entry. }
  destruct (recorded_view _ _ _ _ _ _ _ _ _ _ _ Limit Old Get Update) as (_ & _ & Held & Keep).
  refine (selection_return_at keep i init es z a tau own k K r base ty q n f idx b sf cv result yes no w s parts
    T Z x y t dest Ow Fit End Low ltac:(lia) Ix Fresh New Origin Shape Moved _ Below Apart Other Path _ _ _ Typed
    Nonempty Size Good Reached Retain).
  - refine (level_field _ _ _ _ Held _). unfold P.
    apply (proj2 (NativeKernelLinearConstraints.level_there b _ N a r ltac:(lia))).
    exact (NativeCxxLogic.fetch_member _ _ F_remaining_ _ (V_index r) Fuel eq_refl).
  - rewrite (Keep (at_cell b) ltac:(change (b <> a);lia) ltac:(change (b <> f);lia)).
    exact (NativeCxxLogic.fetch_here b 0 (enc_of_term key) [] N).
  - rewrite (Keep q Other FKey). unfold P.
    pose proof (NativeCxxLogic.fetch_root _ _ _ _ Facts Small).
    rewrite NativeCxxLogic.fetch_there by (unfold idx in Fresh;lia).
    rewrite (proj2 (registered_variables _ _ _ _ Put) q Other).
    unfold new_local. now rewrite NativeCxxLogic.fetch_there by (unfold idx;lia).
  - rewrite (Keep (at_cell idx) ltac:(change (idx <> a);lia) ltac:(change (idx <> f);lia)). exact Index.
Qed.

Lemma selected_in_run : forall i init es z a tau own k K ty q n f c b sf cv result yes no w s parts
    M T N ds limits G r v dest,
  let key := Normalize.rfactors w s parts in let idx := S c in
  let J := Automatic b :: Automatic idx :: Automatic f :: division_stack n k K in
  let cont := after_selected a (borrowed ty q) n f final_index idx in
  let tail := SSeq (division_selection cv result yes no) SSkip in
  let next := with_bound a (at_cell idx) (at_cell f) (at_cell (S n)) (RClass 9%positive) ty q
          variable_kind None tail cont (index_exit Return n) (at_cell b) sf in
  let P := (b,Cell 0 (enc_of_term key)) :: N in
  owed i -> fit (environment i) -> calling (snd z) = Some dest ->
  factor_frame a M n f w s parts r ty k K -> f < idx -> idx < b -> b < sf ->
  NativeKernelLinear.builder_at M a ds limits G r Linear.empty ->
  NativeCxxLogic.below c M -> NativeCxxLogic.below (S b) P -> NativeCxxLogic.below sf T ->
  root ty <> a -> root q <> a -> root q <> f -> NativeCxxValue.path q <> [] ->
  fetch M q = Some (factor_vector parts) -> fetch T ty = Some (type_value w s) ->
  fetch P (at_cell f) = Some (enc_typed w s key) -> fetch P (at_cell idx) = Some (V_index 0) ->
  assign true (new_local M idx []) (variables_at a) v = Some N ->
  NativeUnrTableRegistrationFlow.recorded a f Leaf (enc_typed w s key) 0 P T ->
  registered_bounds i init es z a tau own J T sf w ty next ->
  after_selection i init es z a tau own k K ty q n f idx b sf cv result yes no w s parts M T.
Proof.
  intros * Ow Fit End Frame Ix Fresh New Model Small Limit Below Apart Other FKey Path Facts Typed Get Index
    Put Update Bounds.
  exact (selected_in_run_at [] (fun _ P => P) i init es z a tau own k K ty q n f c b sf cv result yes no
    w s parts M T N ds limits G r v dest Ow Fit End Frame Ix Fresh New Model Small Limit Below Apart Other
    FKey Path Facts Typed Get Index Put Update Bounds ltac:(split;intros;assumption)).
Qed.

From CppL Require NativeKernelLinearVariable NativeUnrTablePathRank NativeKernelLinearTranslation.
From CppL Require Import NativeUnrTableBuildPrefix NativeUnrTableBuildLimitRun.


Lemma model_at_index : forall T a ds limits G r St w s t,
  let ix := List.length (Linear.svars St) in
  NativeKernelLinear.builder_at T a ds limits G r (NativeUnrTablePathRank.indexed_state St w s t) ->
  fits_index ix -> forall g H cs j ys,
  lookup a T = Some (Cell g (around H cs)) -> NativeKernelLinear.machine_width w ->
  bounds_written g cs [(ix,1%Z)] 0 w s [(ix,(-1)%Z)] 0 j ys ->
  NativeKernelLinear.builder_at (update a (Cell j (around H ys)) T) a ds limits G r
    (NativeKernelLinearVariable.variable_registered St w s t).
Proof.
  intros * Model Fit. intros * Get Width Bounds.
  assert (OK : Syntax.int_ok w = true).
  { apply andb_true_iff. split;apply Nat.leb_le;apply Width. }
  exact (limit_model _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Model Get
    (NativeKernelLinearTranslation.same_equiv _ _ _ (NativeKernelLinearVariable.evar_same ix))
    (NativeKernelLinearVariable.evar_rows_fit _ Fit) OK Bounds).
Qed.

Lemma first_index_kept : forall prefix_rows T a ds limits G r w s t sf,
  NativeKernelLinear.builder_at T a ds limits G r (NativeUnrTablePathRank.indexed_state (NativeUnrTableFreshTerms.constraints_only prefix_rows) w s t) ->
  a < sf ->
  selection_write (fun M P => NativeKernelLinear.builder_at M a ds limits G r
    (NativeKernelLinearVariable.variable_registered (NativeUnrTableFreshTerms.constraints_only prefix_rows) w s t) /\ P) T sf a w s.
Proof.
  intros prefix_rows. intros * Model New.
  pose proof (NativeUnrTableBuildPrefix.builder_above _ _ _ _ _ _ _ sf (Cell 1 (enc_expression [(0,1%Z)] 0))
    Model ltac:(lia)) as Single.
  split.
  - intros -> P Done. exact (conj Single Done).
  - intros g H cs j ys Get Width Paid P Done. split;[|exact Done].
    exact (model_at_index _ _ _ _ _ _ _ _ _ _ Single ltac:(unfold fits_index;cbn;lia) g H cs j ys Get Width Paid).
Qed.

Lemma registration_unwind : forall i init es z a tau own k K ty n f idx w s parts M r P d err dest v,
  let J := Automatic idx :: Automatic f :: division_stack n k K in
  owed i -> fit (environment i) -> calling (snd z) = Some dest -> factor_frame a M n f w s parts r ty k K ->
  f < idx ->
  (P = new_local M idx [] \/ assign true (new_local M idx []) (variables_at a) v = Some P) ->
  past_result i init es z tau own Return J (State P d) (Thrown err) ->
  exists base, variable_return i init es z a tau own k K r base ty w s parts d (Thrown err).
Proof.
  intros * Ow Fit End (_ & _ & _ & base & L & Layout & Low & Before & Debit & Level & _ & Origin)
    Later Change Past.
  change (assign false base (NativeKernelLinearRanges.fuel_place a) (V_index r) = Some L) in Debit.
  pose proof (NativeUnrTableVariableLayout.assignment_root _ _ _ _ _ Debit) as Moved.
  change (NativeKernelLinearMembers.moved a base L) in Moved.
  set (key := Cell 0 (enc_typed w s (Normalize.rfactors w s parts))) in *.
  assert (Heap : exists R, P = (idx,Cell 0 (V_index 0)) :: (f,key) :: frame_heap a R n /\
      NativeKernelLinearMembers.moved a base R /\ NativeKernelLinear.level_at R a r).
  { rewrite Layout in Change. destruct Change as [->|Push].
    - exists L. exact (conj eq_refl (conj Moved Level)).
    - unfold new_local,frame_at in Push. cbn [born memory next] in Push.
      rewrite !assign_beside in Push by (cbn [variables_at vars member root at_cell extend];lia).
      destruct (assign true L (variables_at a) v) as [R|] eqn:Write;[|discriminate].
      injection Push as <-. exists R. split;[reflexivity|]. split.
      + destruct (NativeUnrTableVariableLayout.assignment_root _ _ _ _ _ Write) as [cl ->].
        now apply NativeKernelLinearMembers.moved_step.
      + exact (level_field _ _ _ _ (fuel_sibling a (variables_at a) L true v R eq_refl eq_refl Write) Level). }
  destruct Heap as (R & -> & Move & At).
  destruct (level_raise _ _ _ At) as [V Put]. exists base.
  assert (Exit : past_result i init es z tau own k K (State V d) (Thrown err)).
  { refine (advance_result i init es z tau own Return J _ d (Thrown err) k K (State V d) (Thrown err) [] dest
    End Past _).
  apply pass_drop. apply pass_drop.
  exact (release_raised (actual i) a R n V r d k K err Low At Put). }
  destruct Exit as [pre Past'].
  exact (return_to_factor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ow Fit End Origin Move At Put
    (or_intror (or_intror (ex_intro _ err eq_refl))) pre Past' (fun _ _ => True) I).
Qed.

From CppL Require Import NativeUnrTableRegistrationTerms NativeUnrTableCoefficientReturn
  NativeUnrTablePathConvertText NativeUnrTableFreshTerms.

Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).

Lemma coefficient_now : forall i init es,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall d F data site tau own h K k M c idx args amount,
  let cmd := Invoke 137 (inserting (terms (S d)) idx args) k in
  let p := at_host i tau own h cmd K in let z := (data,(A.outside false site p,0)) in
  factor_declaration i init es (expression_stack d F) ->
  runs (initial i init) es z -> client_at i p (tau,Running cmd K (State M c)) ->
  lookup (S d) M = Some (Cell 0 (enc_expression [] 0)) ->
  fetch M idx = Some (V_index 0) -> fits_wide amount ->
  insert_arguments T_terms M 137 args (V_wide amount) (V_wide amount) ->
  row_origin i init (List.length es) (fst data) cmd (src own h) \/
  (prior_tree i init es d /\ previous_write i init es).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Beg Run At Read Key Wide Args.
  destruct (declared_empty _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _ _ _ _ _ _ _ Beg Run At Read)
    as [Before|(slot & tag & Addr & Stored)].
  { right. split;[exact Before|].
    destruct Before as (pre & tail & r & st & rho & held & saved & J & next & Split & Start & Clock & Tree).
    rewrite Split. apply write_prefix.
    destruct (reads_from_launch _ _ _ Ready Ow Fit Earlier Prior _ _ _ Start
      ltac:(rewrite Split,length_app;lia) (ex_intro _ st eq_refl)) as [Done|[[_ Empty] _]].
    - exact Done.
    - exfalso. apply Tree. exact Empty. }
  left. left. left. intros _ _ _ _.
  rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At).
  refine (AtNumericInsert _ _ _ _ T_terms slot tag Leaf [] 0 (terms (S d)) idx 0 137 args
    (V_wide amount) (V_wide amount) k Addr eq_refl eq_refl Stored _ _ _ Key _ Args (wide_coerces _ Wide)).
  - repeat split;constructor.
  - exists (enc_expression [] 0). split;[exact Read|]. split;[left|];reflexivity.
  - split;[reflexivity|]. constructor;[eexists;reflexivity|constructor].
  - unfold fits_index. lia.
Qed.
From CppL Require NativeUnrTableBuildCacheExact NativeUnrTableSave.

Definition factor_next a ty term n f key d w route :=
  let env := prepared_env a term ty n f key in
  match route,w with
  | None,_ | Some [],0 => NativeUnrTableSave.save_call a key (S d)
      (NativeUnrTableSave.save_resume (expression_names env d) (fun u => Leave (prepared_exit n u)))
  | Some ps,_ => after_operand env (prepared_exit n) d w (Some ps) CNext
  end.
Definition factor_constant (poly : Normalize.poly) (w : nat) (route : option (list place)) :=
  match route,w with Some [],0 => snd poly | _,_ => 0%Z end.

Lemma factor_tail : forall E M n a term ty f key d F w s poly rows c route,
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let op := after_operand env (prepared_exit n) d w route CNext in
  let cmd := factor_next a ty term n f key d w route in
  let L := expression_cells M d w s poly 1 rows in
  fits_wide (snd poly) ->
  passage E [] (Running op K (State (L 0%Z) c))
    (Running cmd K (State (L (factor_constant poly w route)) c)).
Proof.
  intros * Wide.
  assert (Save : after_read env (prepared_exit n) d =
    NativeUnrTableSave.save_call a key (S d)
      (NativeUnrTableSave.save_resume (expression_names env d) (fun u => Leave (prepared_exit n u)))).
  { exact (NativeUnrTableSave.save_begin a ty term (at_cell (S n)) (at_cell f) key (at_cell d) (S d) (RClass 9%positive)
      (normalized_type (frame_env a term ty n)) (polynomial_type env) (fun u => Leave (prepared_exit n u))). }
  unfold cmd,op,factor_next,factor_constant. fold env. destruct route as [[|p ps]|].
  - destruct w;[|apply resting]. cbn beta iota zeta. rewrite <- Save.
    exact (NativeUnrTableBuildCacheExact.exact_stored E M n a term ty f key d K 0 s poly 1 rows c (prepared_exit n) Wide).
  - destruct w;apply resting.
  - cbn beta iota zeta. rewrite <- Save. apply resting.
Qed.

Local Abbreviation term_need := ([Row (RInt (KU 32)) (RInt (KI 128))]).
Definition coefficient_exit_with (keep : list event -> Prop) i init es z tau own M n a term ty f key d F w s poly route c amount :=
  match serve (actual i) c 0 term_need with
  | Some err => past_result i init es z tau own (fun v => prepared_exit n (CReturn v)) F (State M (S c)) (Thrown err)
  | None =>
    let rows := [(0,amount)] in let v := factor_constant poly w route in
    let state := State (expression_cells M d w s poly 1 rows v) (S c) in
    let cmd := factor_next a ty term n f key d w route in let J := expression_stack d F in
    exists pre data suffix out h,
      let p := at_host i tau own h cmd J in
      let x := (data,(A.outside false out p,0)) in
      es = pre ++ suffix /\ runs (initial i init) pre x /\ runs x suffix z /\
      keep pre /\ client_at i p (tau,Running cmd J state) /\
      expression_source i init (List.length es) (fst data) state (at_cell (S d)) rows v
  end.

Definition coefficient_exit i init es z tau own M n a term ty f key d F w s poly route c amount :=
  coefficient_exit_with (clear_fields i init a) i init es z tau own M n a term ty f key d F w s poly route c amount.

Lemma coefficient_resume_with : forall (keep : list event -> Prop) i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall tau own M n a term ty f key d F w s poly route c amount b prefix y suffix out saved dest,
  let env := prepared_env a term ty n f key in let K := Automatic b :: expression_stack d F in
  let L := factor_cells M d w s poly 0 [] b 0 in
  let next := after_factor (after_operand env (prepared_exit n) d w route) in
  let reply := coefficient_result (actual i) (State L c) (S d) 0 amount in
  let back := response_point (actual i) tau own saved next K (snd reply) 0 in
  calling (snd z) = Some dest -> fits_wide (snd poly) -> fits_wide amount -> S d < b ->
  (forall later, only_reads i init prefix later -> keep later) ->
  es = prefix ++ suffix -> runs (initial i init) prefix y -> runs y suffix z ->
  snd y = (A.outside false out back,0) ->
  client_at i back (tau,ends next K (fst reply) (snd reply)) ->
  (forall trail last state rows, List.length prefix + List.length trail <= List.length es ->
     runs y trail last ->
     (forall slot, addresses (fst (fst y)) (terms (S d)) = Some slot -> passes_table (terms (S d)) slot y trail) ->
     fetch (NativeUnrTableRegionUpdate.response_memory back) (terms (S d)) = Some (map_value T_terms rows) ->
     indexed_source i init (List.length es) (fst (fst last)) state (terms (S d)) T_terms rows) ->
  coefficient_exit_with keep i init es z tau own M n a term ty f key d F w s poly route c amount.
Proof.
  intros * Ready Ow Fit Earlier. intros * End Constant Wide Fresh Clear Split Start Rem Here At Supply.
  unfold coefficient_exit_with. unfold back,reply,coefficient_result in Here,At,Supply. cbn [NativeCxxValue.next memory] in Here,At,Supply.
  destruct (serve (actual i) c 0 term_need) as [err|] eqn:Serve.
  { refine (advance_result i init es z tau own next K L (S c) (Thrown err) _ _ _ _ [] dest End _ _).
    - exists prefix,y,suffix,out,saved. exact (conj Split (conj Start (conj Rem (conj Here At)))).
    - apply pass_drop. apply pass_drop. apply pass_drop. apply resting. }
  set (rows := [(0,amount)]) in *.
  set (v := factor_constant poly w route).
  set (J := expression_stack d F).
  set (P := factor_cells M d w s poly 1 rows b 0).
  set (N := expression_cells M d w s poly 1 rows v).
  set (op := Leave (after_operand env (prepared_exit n) d w route CNext)).
  set (cmd := factor_next a ty term n f key d w route).
  assert (Write : update (S d) (Cell 1 (enc_expression rows 0)) L = P).
  { unfold L,factor_cells. rewrite NativeCxxHeapLogic.update_cons_ne by lia.
    unfold expression_cells. rewrite NativeCxxHeapLogic.update_cons_eq. reflexivity. }
  destruct y as [data node].
  change (node = (A.outside false out (at_host i tau own saved op K),0)) in Here. subst node.
  change (client_at i (at_host i tau own saved op K)
    (tau,Running op K (State (update (S d) (Cell 1 (enc_expression rows 0)) L) (S c)))) in At.
  rewrite Write in At.
  destruct (client_passage i tau own saved op K P (S c) cmd J N (S c) [] At
    ltac:(apply pass_leave;exact (factor_tail (actual i) M n a term ty f key d F w s poly rows (S c) route Constant)))
    as (trail & h & Walk & Course & Seen).
  destruct (client_prefix _ _ _ Walk data out suffix z dest Rem End) as (R & post & Cut & Go & Tail).
  assert (Bound : List.length prefix + List.length trail <= List.length es) by (rewrite Split,Cut,!length_app;lia).
  assert (Get : lookup (S d) P = Some (Cell 1 (enc_expression rows 0))).
  { unfold P,factor_cells. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
  assert (Last : lookup (S d) N = Some (Cell 1 (enc_expression rows v))) by apply NativeCxxHeapLogic.lookup_cons_eq.
  exists (prefix ++ trail),R,post,out,h.
  split;[now rewrite Split,Cut,app_assoc|]. split;[exact (routed_join _ _ _ _ _ Start Go)|].
  split;[exact Tail|]. split.
  { apply Clear.
    exact (through_client _ _ _ _ _ _ _ _ Start (ex_intro _ out eq_refl) Walk). }
  split;[exact Seen|].
  split;[exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Last)|].
  split;[split;[split;[unfold fits_index;cbn;lia|exact Wide]|exact I]|].
  refine (Supply trail _ (State N (S c)) (enc_terms rows) Bound Go _ _).
  - intros slot Addr. exact (expression_preserved _ _ _ Ready Ow Fit Earlier
      prefix data out trail _ tau own saved op K P (S c) tau h cmd J N (S c)
      Start Go Bound eq_refl At Seen Course Walk (S d) 1 _ rows v slot Get Last).
  - change (fetch (memory (src own saved)) (terms (S d)) = Some (map_value T_terms (enc_terms rows))).
    rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At).
    exact (NativeCxxLogic.fetch_member P (at_cell (S d)) F_terms _ (map_value T_terms (enc_terms rows))
      (NativeCxxHeapLogic.fetch_cell _ _ _ _ Get) eq_refl).
Qed.

Lemma coefficient_resume : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall tau own M n a term ty f key d F w s poly route c amount b prefix y suffix out saved dest,
  let env := prepared_env a term ty n f key in let K := Automatic b :: expression_stack d F in
  let L := factor_cells M d w s poly 0 [] b 0 in
  let next := after_factor (after_operand env (prepared_exit n) d w route) in
  let reply := coefficient_result (actual i) (State L c) (S d) 0 amount in
  let back := response_point (actual i) tau own saved next K (snd reply) 0 in
  calling (snd z) = Some dest -> fits_wide (snd poly) -> fits_wide amount -> S d < b -> clear_fields i init a prefix ->
  es = prefix ++ suffix -> runs (initial i init) prefix y -> runs y suffix z ->
  snd y = (A.outside false out back,0) ->
  client_at i back (tau,ends next K (fst reply) (snd reply)) ->
  (forall trail last state rows, List.length prefix + List.length trail <= List.length es ->
     runs y trail last ->
     (forall slot, addresses (fst (fst y)) (terms (S d)) = Some slot -> passes_table (terms (S d)) slot y trail) ->
     fetch (NativeUnrTableRegionUpdate.response_memory back) (terms (S d)) = Some (map_value T_terms rows) ->
     indexed_source i init (List.length es) (fst (fst last)) state (terms (S d)) T_terms rows) ->
  coefficient_exit i init es z tau own M n a term ty f key d F w s poly route c amount.
Proof.
  intros * Ready Ow Fit Earlier. intros * End Constant Wide Fresh Clear.
  exact (coefficient_resume_with (clear_fields i init a) i init es z Ready Ow Fit Earlier
    tau own M n a term ty f key d F w s poly route c amount b prefix y suffix out saved dest
    End Constant Wide Fresh (fun later => clear_through_reads _ _ _ _ later Clear)).
Qed.

Definition factor_charge (failure : Prop) i init es z own M n a term ty f key d F w s poly b cf route
    (finish : (nat -> nat) -> nat -> Prop) :=
  let env := prepared_env a term ty n f key in let K := Automatic b :: expression_stack d F in
  let L := factor_cells M d w s poly 0 [] b 0 in let amount := operand_amount route w cf in
  let next := after_factor (after_operand env (prepared_exit n) d w route) in
  failure \/
  (prior_tree i init es d /\ previous_write i init es) \/
  exists tau c prefix y suffix out saved,
    let reply := coefficient_result (actual i) (State L c) (S d) 0 amount in
    let back := response_point (actual i) tau own saved next K (snd reply) 0 in
    es = prefix ++ suffix /\ runs (initial i init) prefix y /\ runs y suffix z /\
    snd y = (A.outside false out back,0) /\
    client_at i back (tau,ends next K (fst reply) (snd reply)) /\
    fits_wide amount /\ S d < b /\
    (forall rs, fetch (NativeUnrTableRegionUpdate.response_memory back) (terms (S d)) = Some (map_value T_terms rs) ->
      indexed_source i init (List.length es) (fst (fst y)) (fst reply) (terms (S d)) T_terms rs) /\
    finish tau c.
Definition factor_paid_with i init es z own M n a term ty f key d F w s poly b cf route :=
  factor_charge (exists tau c e, NativeCxxLogic.only_allocation e /\
    past_result i init es z tau own (fun v => prepared_exit n (CReturn v)) F (State M c) (Thrown e))
    i init es z own M n a term ty f key d F w s poly b cf route.
Definition factor_paid i init es z own M n a term ty f key d F w s poly b cf route :=
  factor_paid_with i init es z own M n a term ty f key d F w s poly b cf route
    (fun tau c => fits_wide (snd poly) ->
      coefficient_exit i init es z tau own M n a term ty f key d F w s poly route c (operand_amount route w cf)).
Definition factor_finished i init es z own M n a term ty f key d F w s poly b cf route :=
  factor_paid_with i init es z own M n a term ty f key d F w s poly b cf route
    (fun tau c => coefficient_exit i init es z tau own M n a term ty f key d F w s poly route c (operand_amount route w cf)).

Lemma paid_in_run_with : forall (keep : list event -> Prop) i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall own M n a term ty f key d F w s poly b cf route tau held h op K,
  let dest := at_host i tau held h op K in
  calling (snd z) = Some dest -> factor_declaration i init es (expression_stack d F) -> S d < b ->
  forall origin, (forall later, terms_only i init origin later -> keep later) ->
  factor_operand origin i init es z own M n a term ty f key d F w s poly b cf route ->
  row_origin i init (List.length es) (fst (fst z)) op (src held h) \/
  factor_paid_with i init es z own M n a term ty f key d F w s poly b cf route
    (fun tau c => fits_wide (snd poly) ->
      coefficient_exit_with keep i init es z tau own M n a term ty f key d F w s poly route c (operand_amount route w cf)).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Beg Fresh origin Clear
    [(rho & c & args & Wide & Args & pre & Flow & [data node] & tail & st & mem & Split & Start & Rem & Here & At)|Early].
  2: { right. now left. }
  pose proof (reads_terms_only _ _ _ _ Flow) as BeforeTerm.
  set (L := factor_cells M d w s poly 0 [] b 0) in *.
  set (env := prepared_env a term ty n f key) in *.
  set (next := after_factor (after_operand env (prepared_exit n) d w route)) in *.
  set (J := Automatic b :: expression_stack d F) in *.
  set (cmd := factor_write d b args next) in *.
  set (p := at_host i rho own mem cmd J) in *.
  set (amount := operand_amount route w cf) in *.
  change (node = (A.outside false st p,0)) in Here. subst node.
  change (client_at i p (rho,Running cmd J (State L c))) in At.
  assert (Key : fetch L (payload b) = Some (V_index 0)).
  { unfold L,factor_cells,fetch. change (root _) with b. rewrite NativeCxxHeapLogic.lookup_cons_eq. reflexivity. }
  assert (Read : lookup (S d) L = Some (Cell 0 (enc_expression [] 0))).
  { unfold L,factor_cells,expression_cells. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
    apply NativeCxxHeapLogic.lookup_cons_eq. }
  destruct tail as [|e tail].
  - assert (Eq : z = (data,(A.outside false st p,0))) by (inversion Rem;reflexivity).
    rewrite app_nil_r in Split. subst pre z.
    change (Some p = Some dest) in End. unfold p,dest in End.
    injection End as E1 E2 E3 E4 E5. subst tau op K held h.
    destruct (coefficient_now i init es Ready Ow Fit Earlier Prior d F data st rho own mem J next L c
      (payload b) args amount Beg Start At Read Key Wide Args) as [Done|Before].
    + exact (or_introl Done).
    + right. right. now left.
  - assert (Lt : List.length pre < List.length es) by (rewrite Split,length_app;cbn [List.length];lia).
    assert (Value : exists arg, args = [arg] /\ coefficient_argument L arg amount).
    { inversion Args;subst;[eexists;split;[reflexivity|now left]|].
      eexists. split;[reflexivity|]. right. eexists. split;[reflexivity|eassumption]. }
    destruct Value as (arg & -> & Value).
    pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At) as Source.
    destruct (coefficient_return i init (List.length es) Ready Ow Fit Earlier Prior pre data st e tail z dest
      rho own mem J next L c (S d) (payload b) arg amount Lt Start Rem End Source Key Read Value Wide)
      as (events & y & post & out & saved & Cut & Head & Tail & Back & Save & Seen & _ & from & Found & Text).
    assert (Written : terms_only i init origin (pre ++ events)).
    { refine (through_join _ _ _ _ _ _ BeforeTerm _).
      refine (through_member i init pre _ p from events out _ rho own mem J
        137%positive (inserting (terms (S d)) (payload b) [arg]) next _ Start eq_refl eq_refl _ Found Text).
      right. exists (S d),[RLoc (payload b);arg]. reflexivity. }
    set (reply := coefficient_result (actual i) (State L c) (S d) 0 amount) in *.
    set (back := response_point (actual i) rho own saved next J (snd reply) 0) in *.
    assert (Supply : forall trail last state rows,
      List.length (pre ++ events) + List.length trail <= List.length es ->
      runs y trail last ->
      (forall slot, addresses (fst (fst y)) (terms (S d)) = Some slot -> passes_table (terms (S d)) slot y trail) ->
      fetch (NativeUnrTableRegionUpdate.response_memory back) (terms (S d)) = Some (map_value T_terms rows) ->
      indexed_source i init (List.length es) (fst (fst last)) state (terms (S d)) T_terms rows).
    { intros trail last state rows Bound Go Pass Get.
      constructor. right. right.
      eexists pre,data,_,rho,own,mem,J,137%positive,(payload b),0,[arg],next,from,events,out,_,out,_,
        (pre ++ events),y,trail,last.
      split;[exact Lt|]. split;[exact Start|]. split;[reflexivity|]. split;[reflexivity|].
      split;[rewrite Source;exact Key|]. split;[exact Found|]. split;[exact Text|].
      split;[left;split;[left;now split|exact Save]|].
      split;[exact Bound|]. split;[exact (routed_join _ _ _ _ _ Start Head)|].
      split;[exact Go|]. split;[reflexivity|]. left. split;[|exact Get].
      intros slot Addr. apply Pass. rewrite Save. exact Addr. }
    right. right. right.
    exists rho,c,(pre ++ events),y,post,out,saved.
    split;[now rewrite Split,Cut,app_assoc|]. split;[exact (routed_join _ _ _ _ _ Start Head)|].
    split;[exact Tail|]. split;[exact Back|]. split;[exact Seen|].
    split;[exact Wide|]. split;[exact Fresh|]. split.
    + intros rows Get. refine (Supply [] y _ rows _ _ _ Get).
      * rewrite Split,Cut,!length_app;cbn [List.length];lia.
      * constructor.
      * intros slot Addr prefix x j u suffix Bad;destruct prefix;discriminate.
    + intro Constant. exact (coefficient_resume_with keep _ _ _ _ Ready Ow Fit Earlier rho own M n a term ty f key d F w s poly route c
        amount b (pre ++ events) y post out saved dest End Constant Wide Fresh
        (fun later Next => Clear later (through_join _ _ _ _ _ _ Written (reads_terms_only _ _ _ _ Next))) ltac:(now rewrite Split,Cut,app_assoc)
        (routed_join _ _ _ _ _ Start Head) Tail Back Seen Supply).
Qed.

Lemma paid_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall own M n a term ty f key d F w s poly b cf route tau held h op K,
  let dest := at_host i tau held h op K in
  calling (snd z) = Some dest -> factor_declaration i init es (expression_stack d F) -> S d < b ->
  forall origin, clear_fields i init a origin ->
  factor_operand origin i init es z own M n a term ty f key d F w s poly b cf route ->
  row_origin i init (List.length es) (fst (fst z)) op (src held h) \/
  factor_paid i init es z own M n a term ty f key d F w s poly b cf route.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Beg Fresh origin Clear.
  exact (paid_in_run_with (clear_fields i init a) i init es z Ready Ow Fit Earlier Prior
    own M n a term ty f key d F w s poly b cf route tau held h op K End Beg Fresh origin
    (fun later => clear_through_terms _ _ _ _ later Clear)).
Qed.

Definition index_selection (access : Normalize.poly -> nat -> list NativeUnrMachine.frame -> nat -> nat -> nat -> NativeCxxLogic.heap -> Prop) i init es z a tau own k K ty w s parts (res : ending rv) :=
  exists term n f key d M cf ms v F U b,
    let poly := ((parts,cf)::ms,v) in let env := prepared_env a term ty n f key in
    let route := first_route poly d in let ret := fun v => prepared_exit n (CReturn v) in
    K = expression_stack d F /\ k = factor_callback env (prepared_exit n) d w 0 route /\
    a < d /\ root ty <> a /\ fetch M ty = Some (type_value w s) /\
    Syntax.int_ty_ok w s = true /\ NativeKernelLinear.polynomial_fits w s poly /\
    NativeKernelLinearMembers.moved a M U /\
    (res = Normal (as_index 0) /\ access poly n F d key f U /\ factor_finished i init es z own U n a term ty f key d F w s poly b cf route \/
     (exists err, res = Normal (factor_error err) /\ NativeKernelInterface.core_error err /\
       past_result i init es z tau own ret F (State U (after err (S b))) (rejected_answer (actual i) b err)) \/
     exists e, res = Thrown e /\ past_result i init es z tau own ret F (State U b) (Thrown e)).
Definition selection_by (access : Normalize.poly -> nat -> list NativeUnrMachine.frame -> nat -> nat -> nat -> NativeCxxLogic.heap -> Prop) i init es z a tau own k K ty w s parts :=
  branch w s parts <> Direct \/ exists res, index_selection access i init es z a tau own k K ty w s parts res.
Definition selection_with (access : nat -> list NativeUnrMachine.frame -> nat -> nat -> nat -> NativeCxxLogic.heap -> Prop) :=
  selection_by (fun _ => access).
Definition selection_outcome := selection_with (fun _ _ _ _ _ _ => True).
Definition selected_cache i init es z a tau own k K ty w s parts :=
  selection_with (fun _ _ d key _ U => save_input a d key U w s) i init es z a tau own k K ty w s parts.

Lemma index_progress : forall prefix_rows i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall a tau own k K ty n w s parts rho held h cmd J,
  calling (snd z) = Some (at_host i rho held h cmd J) ->
  factor_declaration i init es K ->
  forall carry (access : Normalize.poly -> nat -> list NativeUnrMachine.frame -> nat -> nat -> nat -> NativeCxxLogic.heap -> Prop),
  ((forall poly count F d key j U, access poly count F d key j U) \/
   (factor_site_by prefix_rows carry i init es a n k K ty w s parts /\
    forall cf ms v count F d key j U, let poly := ((parts,cf)::ms,v) in
      save_input a d key U w s -> registered_factor a U -> carry key poly count F j U ->
      gathered_at prefix_rows a U w s poly 1 [(0,Linear.centered w cf)] -> access poly count F d key j U)) ->
  forall r base c res, index_result i init es z a tau own k K r base ty w s parts n c res ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held h) \/
  index_selection access i init es z a tau own k K ty w s parts res.
Proof.
  intros prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * End Opened carry access Context r base c res Returned.
  destruct Returned as (R & N & origin & _ & _ & _ & Live & Past &
    (term & count & addr & key & d & P & cf & ms & v & F & U &
     _ & Frame & Call & Low & Apart & Typed & Width & Good & Store & Moved & Answer) & _).
  set (poly := ((parts,cf)::ms,v)) in *.
  set (route := first_route poly d) in *.
  assert (Finish : res = Normal (as_index 0) /\ access poly count F d key addr U /\ factor_finished i init es z own U count a term ty addr key d F w s poly c cf route \/
      (exists err, res = Normal (factor_error err) /\ NativeKernelInterface.core_error err /\
        past_result i init es z tau own (fun v => prepared_exit count (CReturn v)) F
          (State U (after err (S c))) (rejected_answer (actual i) c err)) \/
      (exists e, res = Thrown e /\ past_result i init es z tau own (fun v => prepared_exit count (CReturn v)) F
        (State U c) (Thrown e)) ->
    index_selection access i init es z a tau own k K ty w s parts res).
  { intro Done. exists term,count,addr,key,d,P,cf,ms,v,F,U,c.
    exact (conj Frame (conj Call (conj Low (conj Apart (conj Typed (conj Width (conj Good (conj Moved Done)))))))). }
  destruct res as [x|e].
  2: { right. apply Finish. right. right. exists e. now split. }
  destruct Answer as [[-> Operand]|(err & -> & Error & Failed)].
  2: { right. apply Finish. right. left. exists err. exact (conj eq_refl (conj Error Failed)). }
  destruct (Live eq_refl) as [AtLive Clear].
  assert (Charge : exists term count addr key d P cf ms v F U N,
    let poly := ((parts,cf)::ms,v) in let route := first_route poly d in
    K = expression_stack d F /\ k = factor_callback (prepared_env a term ty count addr key) (prepared_exit count) d w 0 route /\
    a < d /\ root ty <> a /\ fetch P ty = Some (type_value w s) /\ Syntax.int_ty_ok w s = true /\
    NativeKernelLinear.polynomial_fits w s poly /\ N = expression_cells U d w s poly 0 [] 0 /\
    NativeKernelLinearMembers.moved a P U /\ access poly count F d key addr U /\
    result_at origin i init es z tau own k K (State N c) (Normal (as_index 0)) /\
    factor_operand origin i init es z own U count a term ty addr key d F w s poly c cf route).
  { destruct Context as [Any|[Site Preserve]].
    - exists term,count,addr,key,d,P,cf,ms,v,F,U,N.
      exact (conj Frame (conj Call (conj Low (conj Apart (conj Typed (conj Width (conj Good
        (conj Store (conj Moved (conj (Any _ _ _ _ _ _ _) (conj Past Operand))))))))))).
    - pose proof Past as First.
      destruct (gathered_state prefix_rows _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ _ _ _ carry Site AtLive)
        as (t & r1 & f1 & j & d1 & P1 & cf1 & ms1 & v1 & F1 & U1 &
          Stack & Next & Low1 & Away & Ty & Valid & Poly & Eq & Move & Saved & Reg & Local & Acc).
      exists t,r1,f1,j,d1,P1,cf1,ms1,v1,F1,U1,N.
      split;[exact Stack|]. split;[exact Next|]. split;[exact Low1|]. split;[exact Away|].
      split;[exact Ty|]. split;[exact Valid|]. split;[exact Poly|]. split;[exact Eq|]. split;[exact Move|].
      split;[exact (Preserve _ _ _ _ _ _ _ _ _ Saved Reg Local Acc)|]. split;[exact First|].
      rewrite Stack,Next,Eq in First.
      assert (TypeAt : fetch U1 ty = Some (type_value w s)).
      { destruct Move as [cl ->]. unfold fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Away. exact Ty. }
      destruct (every_nth _ _ _ _ _ (proj1 (proj2 (proj2 Poly)))
        (eq_refl : nth_error ((parts,cf1)::ms1) 0 = Some (parts,cf1))) as (_ & _ & Wide).
      exact (factor_operand_in_run origin i init es z tau own U1 r1 a t ty f1 j d1 F1 w s ((parts,cf1)::ms1,v1) c cf1 parts
        _ _ Ow Fit End (proj1 (proj2 Saved)) TypeAt Valid eq_refl
        (NativeKernelLinearSteps.residue_wide w s cf1 Valid (proj1 Wide)) First). }
  clear Finish Operand Store Moved Past Frame Call Typed Width Good Low Apart Live AtLive route poly.
  clear term count addr key d P cf ms v F U N.
  destruct Charge as (term & count & addr & key & d & P & cf & ms & v & F & U & N & Frame & Call &
    Low & Apart & Typed & Width & Good & Store & Moved & Access & Past & Operand).
  set (poly := ((parts,cf)::ms,v)) in *.
  assert (Fresh : S d < c).
  { destruct Past as (x & post & out & mem & _ & _ & _ & _ & At).
    rewrite Store in At.
    exact (running_below _ _ _ _ _ _ _ _ At (S d) _ (NativeCxxHeapLogic.lookup_cons_eq _ _ _)). }
  rewrite Frame in Opened.
  destruct (paid_in_run _ _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    End Opened Fresh origin Clear Operand) as [Done|Later].
  - now left.
  - right. exists term,count,addr,key,d,P,cf,ms,v,F,U,c.
    split;[exact Frame|]. split;[exact Call|]. split;[exact Low|]. split;[exact Apart|]. split;[exact Typed|].
    split;[exact Width|]. split;[exact Good|]. split;[exact Moved|]. left. split;[reflexivity|]. split;[exact Access|].
    destruct Later as [Early|[Detach|(picks & clock & prefix & last & suffix & out & saved &
      Split & Start & Rem & Here & At & Wide & Below & Origin & Exit)]].
    + now left.
    + right. now left.
    + right. right. exists picks,clock,prefix,last,suffix,out,saved.
      split;[exact Split|]. split;[exact Start|]. split;[exact Rem|]. split;[exact Here|].
      split;[exact At|]. split;[exact Wide|]. split;[exact Below|]. split;[exact Origin|].
      exact (Exit (NativeKernelLinearSteps.residue_wide w s (snd poly) Width (proj1 (proj2 Good)))).
Qed.

Lemma selected_progress : forall prefix_rows i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall a tau own k K ty q n f idx b sf cv result yes no w s parts M T rho held h cmd J,
  calling (snd z) = Some (at_host i rho held h cmd J) ->
  factor_declaration i init es K ->
  forall carry (access : Normalize.poly -> nat -> list NativeUnrMachine.frame -> nat -> nat -> nat -> NativeCxxLogic.heap -> Prop),
  ((forall poly count F d key j U, access poly count F d key j U) \/
   (factor_site_by prefix_rows carry i init es a n k K ty w s parts /\
    forall cf ms v count F d key j U, let poly := ((parts,cf)::ms,v) in
      save_input a d key U w s -> registered_factor a U -> carry key poly count F j U ->
      gathered_at prefix_rows a U w s poly 1 [(0,Linear.centered w cf)] -> access poly count F d key j U)) ->
  after_selection i init es z a tau own k K ty q n f idx b sf cv result yes no w s parts M T ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held h) \/
  selection_by access i init es z a tau own k K ty w s parts.
Proof.
  intros prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * End Opened carry access Context
    [_ (r & base & L & _ & _ & _ & _ & _ & [(c & res & _ & Returned)|[Other _]])].
  2: { right. now left. }
  destruct (index_progress prefix_rows _ _ _ _ Ready Ow Fit Earlier Prior a tau own k K ty n w s parts
    rho held h cmd J End Opened carry access Context r base c res Returned)
    as [Done|Later];[now left|right;right;now exists res].
Qed.

Lemma selected_from : forall prefix_rows i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall a tau own k K ty q n f idx b sf cv result yes no w s parts M T rho held h cmd J,
  calling (snd z) = Some (at_host i rho held h cmd J) ->
  factor_declaration i init es K ->
  forall carry (access : nat -> list NativeUnrMachine.frame -> nat -> nat -> nat -> NativeCxxLogic.heap -> Prop),
  ((forall count F d key j U, access count F d key j U) \/ (factor_site_with prefix_rows carry i init es a n k K ty w s parts /\
    forall count F d key j U, save_input a d key U w s -> registered_factor a U -> carry count F j U -> access count F d key j U)) ->
  after_selection i init es z a tau own k K ty q n f idx b sf cv result yes no w s parts M T ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held h) \/
  selection_with access i init es z a tau own k K ty w s parts.
Proof.
  intros prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * End Opened carry access Context.
  refine (selected_progress prefix_rows _ _ _ _ Ready Ow Fit Earlier Prior a tau own k K ty q n f idx b sf cv result
    yes no w s parts M T rho held h cmd J End Opened (fun _ _ => carry) (fun _ => access) _).
  destruct Context as [Any|[Site Preserve]].
  - left. intros. apply Any.
  - right. split;[exact Site|]. intros cf ms v count F d key j U poly Saved Reg Local _.
    exact (Preserve _ _ _ _ _ _ Saved Reg Local).
Qed.

Lemma selected_operand : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall a tau own k K ty q n f idx b sf cv result yes no w s parts M T rho held h cmd J,
  calling (snd z) = Some (at_host i rho held h cmd J) ->
  factor_declaration i init es K ->
  after_selection i init es z a tau own k K ty q n f idx b sf cv result yes no w s parts M T ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held h) \/
  selection_outcome i init es z a tau own k K ty w s parts.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Opened Selection.
  exact (selected_from [] _ _ _ _ Ready Ow Fit Earlier Prior a tau own k K ty q n f idx b sf cv result yes no w s parts
    M T rho held h cmd J End Opened (fun _ _ _ _ => True) (fun _ _ _ _ _ _ => True) (or_introl (fun _ _ _ _ _ _ => I)) Selection).
Qed.

Definition registration_result
    (outcome : (nat -> nat) -> (nat -> bool) -> (rv -> command) ->
      list NativeUnrMachine.frame -> place -> nat -> bool -> list Syntax.term -> Prop) i init es z a :=

  (exists pre data e rest site picks own mem b N test ok bad result yes no fields
      K k n f idx M ty q w sign parts,
    let arg := borrowed ty q in let u := Normalize.rfactors w sign parts in
    let cv := conversion_branch test ok bad in
    let tail := SSeq (division_selection cv result yes no) SSkip in
    let after := after_variables a (at_cell idx) (at_cell f) (at_cell (S n)) (RClass 9%positive)
      ty q variable_kind None tail (after_selected a arg n f final_index idx) (index_exit Return n) (at_cell b) in
    let M' := (b,Cell 0 (enc_of_term u)) :: N in
    let cmd := vars_call a (at_cell idx) (at_cell f) after in
    let J := Automatic b :: Automatic idx :: Automatic f :: division_stack n k K in
    let target := at_host i picks own mem cmd J in
    let x := (data,(A.outside false site target,0)) in
    es = pre ++ e :: rest /\ runs (initial i init) pre x /\ runs x (e :: rest) z /\
    client_at i target (picks,Running cmd J (State M' (S b))) /\
    kernel_function 443 = Some (variable_method (SSeq find_stmt
      (index_code (SSeq (division_selection cv result yes no) final_index)))) /\
    assign true (new_local M idx []) (variables_at a) (appended [] (variable_fields w sign u)) = Some N /\
    a < f /\ f < idx /\ idx < b /\ NativeKernelLinearValues.key_fits (w,sign,u) /\
    fetch M' (at_cell a) = Some (VObj C_Builder fields) /\
    fetch M' (at_cell f) = Some (enc_typed w sign u) /\ fetch M' (at_cell idx) = Some (V_index 0) /\
    fetch M' (vars a) = Some (map_value T_variables []) /\
    reads_from i init a (List.length pre) /\
    exists fs y post out tau saved L d value,
      let answer := Normal value in
      let returned := (tau, ends (fun _ => after) J (State L d) answer) in
      let back := response_point (actual i) tau own saved (fun _ => after) J answer 0 in
      e::rest = fs ++ post /\ runs x fs y /\ runs y post z /\
      snd y = (A.outside false out back,0) /\ fst (fst y) = save (fst data) out /\
      client_at i back returned /\ S b <= d /\
      NativeUnrTableRegistrationFlow.recorded a f Leaf (enc_typed w sign u) 0 M' L /\
      fetch L (vars a) = Some (map_value T_variables [(enc_typed w sign u,V_index 0)]) /\
          ((pending_expression i init es z /\ detached (fst data) <> Leaf /\ previous_write i init pre) \/
           let next := with_bound a (at_cell idx) (at_cell f) (at_cell (S n)) (RClass 9%positive) ty q
               variable_kind None tail (after_selected a arg n f final_index idx) (index_exit Return n) (at_cell b) d in
           past_single i init es z a idx tau own J next L d w ty /\ root ty <> a /\
           registered_limit i init es z a tau own J L d w ty next /\
           after_selection i init es z a tau own k K ty q n f idx b d cv result yes no w sign parts M L /\
           outcome tau own k K ty w sign parts)).
Definition after_registration := registration_result (fun _ _ _ _ _ _ _ _ => True).
Definition after_operand_registration i init es z a :=
  registration_result (selected_cache i init es z a) i init es z a.

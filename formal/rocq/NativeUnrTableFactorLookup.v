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
From CppL Require Import NativeUnrTableAddressPath NativeUnrBufferJoin NativeUnrBufferStoreSites
  NativeUnrTableBuilderFrame NativeUnrTableSumCalls NativeUnrTableBirth.
From CppL Require NativeCxxHeapLogic NativeUnrBufferEvidence NativeUnrTableBuilder NativeUnrOpaque
  NativeUnrTableCacheTag NativeUnrTableCombination.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation runs := (walk NativeUnrTableRouting.point event NativeUnrTableRouting.stepP).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
From CppL Require Import NativeUnrTableExpressionFrame NativeUnrTableSave NativeUnrTableCopiedRows
  NativeUnrTablePickedHost NativeUnrTableSearch NativeUnrTableLogic.
From CppL Require NativeUnrTablePosted.
Local Abbreviation body := (walk segment event segment_step).

From CppL Require Import NativeUnrTableFactorSave NativeUnrTableVariableState
  NativeUnrTableBuildPrefix NativeUnrTableBuildPrefixKey NativeUnrTableBuildPrefixExit
  NativeUnrTableBuildPoly NativeUnrTableBuildMonomials NativeUnrTableBuildReturn
  NativeUnrTableFactorReturn NativeUnrTableLimitReturn NativeUnrTableBuildBoundary
  NativeUnrTablePathBorrow NativeUnrTablePathRecurse NativeUnrTablePathFind NativeUnrTableCompared
  NativeUnrTableLastCache NativeUnrTableQueries
  NativeUnrTableSecured NativeUnrTableRecorded NativeUnrTableRegistrationNext NativeUnrTablePickedPolicy.
From CppL Require NativeUnrTablePathValue NativeUnrTablePathState
  NativeKernelLinearValues NativeKernelLinearMembers NativeKernelLinear NativeUnrTablePathStep
  NativeUnrTablePathCoverage NativeUnrTableRegistrationPhysical NativeKernelInterface.
Local Opaque NativeUnrMarks.given_here NativeUnrMarks.table_here NativeUnrMarks.table_entry.

Lemma variable_contents : forall M a ds limits G r St,
  NativeKernelLinear.builder_at M a ds limits G r St ->
  exists vt, fetch M (vars a) = Some (map_value T_variables (map var_row vt)) /\
    every NativeKernelLinearValues.key_fits (map key_of vt).
Proof.
  intros * (g & b & pc & pl & lv & rev & q & first & t0 & before & after & Old & Of & _).
  destruct Of as (hints & vt & xt & dt & rt & _ & -> & _ & _ & _ & _ & _ & Tables & _).
  exists vt. split;[|exact (NativeKernelLinearValues.var_keys_fit _ _ _ _ Tables)].
  unfold fetch. change (root (vars a)) with a. rewrite Old. reflexivity.
Qed.

Lemma variable_at_request : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall s cmd b k w sign v ds limits G r St,
  declaration_path i init es z s a ->
  NativeKernelLinear.builder_at (memory s) a ds limits G r St ->
  cmd = find_call a b k -> fetch (memory s) (at_cell b) = Some (enc_typed w sign v) ->
  NativeKernelLinearValues.key_fits (w,sign,v) ->
  row_origin i init (List.length es) (fst (fst z)) cmd s \/
  field_write i init (List.length es) z a F_variables_.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Path Model -> Key Valid.
  destruct (variable_contents _ _ _ _ _ _ _ Model) as (vt & Vars & Keys).
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as [fields Get].
  assert (Life : builder_lifetime i init es z s a).
  { apply (lifetime_at_call _ _ _ _ _ _ Ready Ow Fit Earlier). split;[exact Path|].
    unfold fetch in Get. change (root (at_cell a)) with a in Get.
    destruct (lookup a (memory s)) as [cell|] eqn:Here;[|discriminate].
    exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Here)). }
  destruct (proj1 (builder_rows NativeUnrTableCacheTag.launched_cache _ _ Ready Ow Fit _ _ _ _ F_variables_ Earlier Prior
    Life (or_intror (or_introl eq_refl)))) as [(T & rows & View)|Bad];[|now right].
  left. left. left.
  refine (use_typed_rows NativeUnrTableCacheTag.launched_cache _ _ _ Ready Ow Fit Earlier Prior _ _ (vars a) T rows _ _ _).
  { destruct View as [A|[_ B]];[now left|now right]. }
  assert (Read : fetch (memory s) (vars a) = Some (map_value T rows)).
  { destruct View as [A|[_ B]];[exact (proj1 A)|exact (proj1 B)]. }
  rewrite Vars in Read. destruct T as [kt vt' ord].
  unfold map_value,T_variables in Read. cbn [i_order i_key i_value] in Read.
  injection Read as <- <- <- <-.
  right. split;[reflexivity|]. exists vt,b,w,sign,v.
  split;[reflexivity|]. split;[exact Keys|]. split;[exact Key|]. split;[exact Valid|].
  left. now exists k.
Qed.

Lemma variable_linked : forall R M c D p n k rs,
  linked R M c D (Invoke 135 [RLoc p;RLoc (at_cell n)] k) ->
  fetch M p = Some (map_value T_variables rs) ->
  exists same slot tag t g,
    addresses R p = Some slot /\ table_in D slot tag t /\
    NativeUnrTableCompared.shown same D t rs /\
    (exists keys, map fst rs = map NativeKernelLinearValues.enc_key keys /\ every NativeKernelLinearValues.key_fits keys) /\
    map_at T_variables rs g (State M c) p.
Proof.
  intros * Link Vars. inversion Link;subst.
  all: try match goal with A : insert_arguments _ _ _ _ _ _ |- _ => inversion A end.
  all: match goal with H : map_at _ _ _ _ _ |- _ =>
      pose proof (map_fetch _ _ _ _ _ H) as Read end.
  all: cbn [memory] in Read;rewrite Vars in Read.
  all: unfold map_value,T_variables in Read;cbn [i_order i_key i_value] in Read.
  - match goal with H : i_order _ = None |- _ => rewrite H in Read;discriminate end.
  - destruct T as [kt vt ord]. cbn [i_order i_key i_value] in Read.
    injection Read as <- <- <- <-.
    eexists _,_,_,_,_. repeat match goal with |- _ /\ _ => split end; eassumption.
Qed.

From CppL Require NativeUnrTableVariableSearch.

Lemma variable_back : forall i R tau own h K p b k M n w sign v rs s fs returned back,
  let cmd := Invoke 135 [RLoc p;RLoc (at_cell b)] k in let y := at_host i tau own h cmd K in
  client_at i y (tau,Running cmd K (State M n)) ->
  linked R M n (memory (space R)) cmd ->
  fetch M p = Some (map_value T_variables rs) ->
  fetch M (at_cell b) = Some (enc_typed w sign v) -> NativeKernelLinearValues.key_fits (w,sign,v) ->
  locate R y = Some s -> body (AtSite s y) fs (AtClient returned back) ->
  exists picks out d r g,
    n <= d /\ map_at T_variables rs g (State M n) p /\
    back = response_point (actual i) picks own out k K r 0 /\
    client_at i back (picks,ends k K (State M d) r) /\
    ((exists ix, ix <= List.length rs /\ r = Normal (RVal (VIter (stamped g p) ix))) \/
     exists e, NativeCxxLogic.only_allocation e /\ r = Thrown e).
Proof.
  intros * At Link Get Key Valid Found Text.
  destruct (variable_linked _ _ _ _ _ _ _ _ Link Get) as (same & slot & tag & t & g & Addr & Stored & Shown & Keys & Map).
  pose proof (located_at R (actual i) tau own h 135 [RLoc p;RLoc (at_cell b)] k K
    p slot s eq_refl Addr Found) as Site. rewrite Site in Text.
  destruct (space R) as [D m] eqn:Space. cbn [memory] in Stored,Shown.
  pose proof (shown_length _ _ _ _ Shown) as Length.
  destruct (borrowed_find i T_variables same rs [] M n D m (calls R) (claims R)
    slot tag t w sign v p b g TReturn [] tau own h k K (turn (actual i)) eq_refl eq_refl Stored
    Shown Keys Valid Key Map At)
    as (ms & full & physical & res & policy & qs & last & es & raw & picks & tick & _ & Pick &
        Blocks & _ & Search & Same & _ & Time & _ & _ & _ & _ & Seen & Run & _).
  pose proof (lookup_segment i T_variables rs D m (calls R) (claims R) slot tag t p b g M n
    tau own h k K full physical res raw picks tick eq_refl eq_refl Length Map Stored At Blocks
    Same Run (local_store s)) as Step.
  destruct (one_receipt _ _ _ Text eq_refl _ _ Step eq_refl) as [_ Eq].
  injection Eq as E1 E2. subst back.
  eexists picks,_,(next (client full)),(found_at t g p res),g.
  split;[exact Time|]. split;[exact Map|]. split;[reflexivity|]. split;[exact Seen|].
  destruct res as [[ix [|]]|e];cbn [search_result] in Search.
  - destruct Search as [b0 Path]. left. exists ix. split;[|reflexivity].
    rewrite Length. apply Nat.lt_le_incl. apply (proj1 (nth_error_Some _ _)).
    rewrite (descent_here _ _ _ _ _ _ Path). discriminate.
  - left. exists (List.length (cells t)). split;[now rewrite Length|reflexivity].
  - right. exists e. split;[|reflexivity].
    exact (NativeUnrTableVariableSearch.variable_refusal _ _ _ _ _ _ _ _ _ _ _ _ _ Pick Search).
Qed.

Lemma saved_terms : forall R p rows out,
  stored_terms R p rows -> memory (node_store out) = memory (space R) ->
  stored_terms (save R out) p rows.
Proof.
  intros * (q & tag & t & Address & Store & Rows) Same.
  exists q,tag,t. split;[exact Address|]. split;[|exact Rows].
  change (table_in (memory (node_store out)) q tag t). now rewrite Same.
Qed.

Lemma variable_observed : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall s cmd rs g,
  declaration_path i init es z s a -> map_at T_variables rs g s (vars a) ->
  observed_receiver s cmd = Some (vars a) ->
  row_origin i init (List.length es) (fst (fst z)) cmd s \/
  field_write i init (List.length es) z a F_variables_.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Path (val & Get & _) Here.
  assert (Life : builder_lifetime i init es z s a).
  { apply (lifetime_at_call _ _ _ _ _ _ Ready Ow Fit Earlier). split;[exact Path|].
    exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Get)). }
  destruct (proj1 (builder_rows NativeUnrTableCacheTag.launched_cache _ _ Ready Ow Fit _ _ _ _ F_variables_ Earlier Prior
    Life (or_intror (or_introl eq_refl)))) as [(T & rows & View)|Bad];[|now right].
  left. do 6 right. exists (vars a). split;[exact Here|].
  right. exists (vars a),T,rows. split;[apply NativeKernelCells.same_place_refl|].
  destruct View as [A|[_ B]];[now left|now right].
Qed.

Lemma paired_terms : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall pre data site suffix tau own h cmd K M c op J N d dest a g rows,
  let start := at_host i tau own h cmd K in let y := (data,(A.outside false site start,0)) in
  es = pre ++ suffix -> runs (initial i init) pre y -> runs y suffix z ->
  calling (snd z) = Some dest -> client_at i start (tau,Running cmd K (State M c)) ->
  paired cmd K (State M c) op J (State N d) ->
  lookup a M = Some (Cell g (enc_expression rows 0)) ->
  lookup a N = Some (Cell g (enc_expression rows 0)) ->
  stored_terms (fst data) a rows ->
  exists before D post live,
    let target := at_host i tau own live op J in let x := (D,(A.outside false site target,0)) in
    es = before ++ post /\ runs (initial i init) before x /\ runs x post z /\
    client_at i target (tau,Running op J (State N d)) /\ stored_terms (fst D) a rows.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End At Steps Old New Terms.
  destruct (Steps i tau own h At) as (gap & live & _ & Walk & Course & Seen).
  destruct (client_prefix _ _ _ Walk data site suffix z dest Tail End) as (R & after & Split & Go & Rest).
  exists (pre ++ gap),R,after,live.
  split;[now rewrite Cut,Split,app_assoc|]. split;[exact (routed_join _ _ _ _ _ Beg Go)|].
  split;[exact Rest|]. split;[exact Seen|].
  exact (carried_terms _ _ _ Ready Ow Fit Earlier Prior pre data site gap _ tau own h cmd K M c
    tau live op J N d Beg Go ltac:(rewrite Cut,Split,!length_app;lia) eq_refl At Seen (Course _) Walk
    a g _ rows 0 Old New Terms).
Qed.

Definition routed_term i init es z tau own cmd K M c a rows :=
  exists prefix data post site h,
    let first := at_host i tau own h cmd K in let y := (data,(A.outside false site first,0)) in
    es = prefix ++ post /\ runs (initial i init) prefix y /\ runs y post z /\
    client_at i first (tau,Running cmd K (State M c)) /\ stored_terms (fst data) a rows.

Lemma query_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall tau own M c K rs gen p rows resume,
  map_at T_variables rs gen (State M c) (vars a) ->
  routed_term i init es z tau own (end_call a resume) K M c p rows ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  field_write i init (List.length es) z a F_variables_ \/
  routed_term i init es z tau own
    (resume (RVal (VIter (stamped gen (vars a)) (List.length rs)))) K M c p rows.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Map
    (pre & data & suffix & site & h & Cut & Beg & Rem & At & Terms).
  set (cmd := end_call a resume) in *.
  set (start := at_host i tau own h cmd K) in *.
  set (dest := at_host i rho held mem op J) in *.
  pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At) as Mem.
  destruct suffix as [|e events].
  { assert (Eq : (data,(A.outside false site start,0)) = z) by now inversion Rem.
    rewrite <- Eq in End. change (Some start = Some dest) in End. unfold start,dest in End.
    injection End as E1 E2 E3 E4 E5. subst rho op J held mem.
    destruct (variable_observed _ _ _ _ _ Ready Ow Fit Earlier Prior (src own h) cmd
      rs gen Path ltac:(rewrite Mem;exact Map) eq_refl) as [Done|Write];[now left|right;now left]. }
  right. right.
  destruct (read_rows _ _ _ Ready Ow Fit Earlier Prior pre data (A.outside false site start,0)
    e events z dest tau own h K 134 [RLoc (vars a)] resume M c (vars a) T_variables rs
    ltac:(rewrite Cut,length_app;cbn [List.length];lia) Beg eq_refl Rem End Mem eq_refl eq_refl
    (map_fetch _ _ _ _ _ Map))
    as (_ & atSite & slot & tag & trace & x & post & out & back & tree &
        Split & Head & Tail & Found & Text & Back & Saved & Done & Addr & Stored & Count & Unchanged).
  destruct (NativeUnrTableCacheMiss.query_back i (fst data) tau own h K (vars a) T_variables 134 resume M c gen
    slot tag atSite trace out back rs tree (or_intror (or_intror eq_refl))
    At Addr Stored Found Text Count Map) as (live & Eq & Seen).
  change (query_result 134 tree gen (vars a)) with
    (RVal (VIter (stamped gen (vars a)) (List.length (cells tree)))) in Eq,Seen.
  rewrite <- Count in Eq,Seen. subst back.
  destruct x as [D X]. cbn [snd] in Back. subst X.
  exists (pre ++ trace),D,post,out,live.
  split;[now rewrite Cut,Split,app_assoc|]. split;[exact (routed_join _ _ _ _ _ Beg Head)|].
  split;[exact Tail|]. split;[exact Seen|].
  cbn [fst] in Saved. rewrite Saved. exact (saved_terms _ _ _ _ Terms Unchanged).
Qed.

Definition searched_term i init es z tau own a arg c rest b M clock frames gen (rs : list (value * value)) ix p rows :=
  let U := holding M clock ix gen a in let top := Automatic clock :: frames in let tick := S (S clock) in
  if Nat.eqb ix (List.length rs)
  then routed_term i init es z tau own (on_miss a arg c b rest) frames M tick p rows
  else exists next, hit_index Return c next /\
    routed_term i init es z tau own (NativeUnrTablePathFind.found_key clock next) top U tick p rows.

Lemma through_end : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall tau own ty q c rest b M clock frames gen rs ix p g rows w sign u,
  let arg := borrowed ty q in let it := stamped gen (vars a) in
  let cmd := found_after a arg c rest w sign u b (RVal (VIter it ix)) in
  a < clock -> p < clock -> map_at T_variables rs gen (State M clock) (vars a) ->
  lookup p M = Some (Cell g (enc_expression rows 0)) ->
  routed_term i init es z tau own cmd frames M clock p rows ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  field_write i init (List.length es) z a F_variables_ \/
  searched_term i init es z tau own a arg c rest b M clock frames gen rs ix p rows.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Low Away Map Get
    (pre & data & suffix & site & h & Cut & Beg & Rem & At & Terms).
  destruct (branch_at a arg c rest w sign u b ix gen M clock frames rs Map Low)
    as (resume & Into & Back).
  set (U := holding M clock ix gen a).
  set (top := Automatic clock :: frames).
  set (target := end_call a resume).
  set (d := S (S clock)).
  assert (Kept : lookup p U = Some (Cell g (enc_expression rows 0))).
  { unfold U,holding. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact Get. }
  destruct (paired_terms i init es z Ready Ow Fit Earlier Prior pre data site suffix tau own h cmd frames
    M clock target top U d _ p g rows Cut Beg Rem End At Into Get Kept Terms)
    as (before & D & post & live & Split & Start & Tail & Seen & Stored).
  pose proof (fresh_map _ _ _ _ _ (vars a) clock (Cell 0 (VIter it ix)) d
    (Nat.lt_neq _ _ Low) Map) as Fresh.
  destruct (query_in_run i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
    tau own U d top rs gen p rows resume Fresh
    (ex_intro _ before (ex_intro _ D (ex_intro _ post (ex_intro _ site (ex_intro _ live
      (conj Split (conj Start (conj Tail (conj Seen Stored))))))))))
    as [Done|[Bad|(prefix & R & later & out & saved & Size & Begin & Rest & Here & Saved)]];
    [now left|right;now left|right;right].
  set (next := resume (RVal (VIter it (List.length rs)))) in *.
  unfold searched_term. destruct (Nat.eqb ix (List.length rs)).
  - destruct (paired_terms i init es z Ready Ow Fit Earlier Prior prefix R out later tau own saved next top
      U d (on_miss a arg c b rest) frames M d _ p g rows Size Begin Rest End Here Back Kept Get Saved)
      as (first & L & remain & last & Facts).
    now exists first,L,remain,out,last.
  - destruct Back as (read & IntoHit & Hit).
    destruct (paired_terms i init es z Ready Ow Fit Earlier Prior prefix R out later tau own saved next top
      U d (NativeUnrTablePathFind.found_key clock read) top U d _ p g rows Size Begin Rest End Here IntoHit Kept Kept Saved)
      as (first & L & remain & last & Facts).
    exists read. split;[exact Hit|]. now exists first,L,remain,out,last.
Qed.

Definition found_variable i init es z a own M n F w s poly j g rows term ty f key d tail c :=
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let k := factor_callback env (prepared_exit n) d w j (Some tail) in
  let p := NativeUnrTablePathValue.item_at d 0 j in let arg := borrowed ty (NativeUnrTablePathState.factor_slot p) in
  let L := expression_cells M d w s poly g rows 0 in
  exists tau fs cf P b rest ds limits G St ts vt ix gen clock,
    let u := Normalize.rfactors w s fs in
    let frames := Automatic b :: division_stack c k K in
    let N := (b,Cell 0 (enc_typed w s u)) :: memory (frame_at a P c true) in
    nth_error (fst poly) j = Some (fs,cf) /\ fs <> [] /\
    kernel_function 443 = Some (variable_method (SSeq find_stmt rest)) /\
    a < c /\ S (S c) <= b /\ took_level a L (Nat.pred fuel_bound) P /\
    NativeKernelLinearValues.key_fits (w,s,u) /\
    NativeKernelLinear.builder_at N a ds limits G (Nat.pred (Nat.pred fuel_bound)) St /\
    NativeUnrTablePathCoverage.accounted St /\ NativeUnrTablePathCoverage.cache_room 0 St /\
    NativeKernelLinearValueModel.gathered (NativeKernelInterface.signature_of ds)
      (NativeKernelInterface.body_of ds) G (S (max_term_depth limits)) Linear.empty w s (fst poly)
      j St ts rows /\
    S b <= clock /\ map_at T_variables (map var_row vt) gen (State N clock) (vars a) /\
    ix <= List.length (map var_row vt) /\
    searched_term i init es z tau own a arg c rest b N clock frames gen (map var_row vt) ix (S d) rows.

Lemma lookup_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall own M n F w s poly j g rows term ty f key d tail c,
  value_frame a n F M -> save_input a d key M w s -> a < d ->
  next_factor i init es z a own M n F w s poly j g rows term ty f key d tail c ->
  reached_key i init es z a own M n F w s poly j g rows term ty f key d tail c ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  field_write i init (List.length es) z a F_variables_ \/
  raised_to_caller i init es z a own M n F \/
  found_variable i init es z a own M n F w s poly j g rows term ty f key d tail c.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Frame Input Low Next
    (pre & data & site & tau & h & suffix & fs & cf & P & b & rest & ds & limits & G & St & ts &
      Cut & Beg & Rem & At & Terms & Pos & Nonempty & Site & Old & Later & Debit & Key & Model & Paid & Room & Gather).
  set (env := prepared_env a term ty n f key) in *.
  set (k := factor_callback env (prepared_exit n) d w j (Some tail)) in *.
  set (p := NativeUnrTablePathValue.item_at d 0 j) in *.
  set (arg := borrowed ty (NativeUnrTablePathState.factor_slot p)) in *.
  set (K := expression_stack d F) in *.
  set (L := expression_cells M d w s poly g rows 0) in *.
  set (r := Nat.pred (Nat.pred fuel_bound)) in *.
  set (u := Normalize.rfactors w s fs) in *.
  set (after := found_after a arg c rest w s u b) in *.
  set (frames := Automatic b :: division_stack c k K) in *.
  set (N := (b,Cell 0 (enc_typed w s u)) :: memory (frame_at a P c true)) in *.
  set (cmd := find_call a b after) in *.
  set (start := at_host i tau own h cmd frames) in *.
  set (dest := at_host i rho held mem op J) in *.
  pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At) as Mem.
  assert (Get : fetch N (at_cell b) = Some (enc_typed w s u)).
  { exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ (NativeCxxHeapLogic.lookup_cons_eq _ _ _)). }
  destruct suffix as [|e events].
  { assert (Eq : (data,(A.outside false site start,0)) = z) by now inversion Rem.
    rewrite <- Eq in End. change (Some start = Some dest) in End. unfold start,dest in End.
    injection End as E1 E2 E3 E4 E5. subst rho op J held mem.
    destruct (variable_at_request _ _ _ _ _ Ready Ow Fit Earlier Prior (src own h) cmd
      b after w s u ds limits G r St Path ltac:(rewrite Mem;exact Model) eq_refl
      ltac:(rewrite Mem;exact Get) Key) as [Done|Write];[now left|right;now left]. }
  destruct (variable_contents _ _ _ _ _ _ _ Model) as (vt & Vars & Keys).
  assert (Lt : List.length pre < List.length es) by (rewrite Cut,length_app;cbn [List.length];lia).
  destruct (read_rows _ _ _ Ready Ow Fit Earlier Prior pre data (A.outside false site start,0)
    e events z dest tau own h frames 135 [RLoc (vars a);RLoc (at_cell b)] after N (S b)
    (vars a) T_variables (map var_row vt) Lt Beg eq_refl Rem End Mem eq_refl eq_refl Vars)
    as (_ & atSite & slot & tag & trace & x & post & out & back & tree &
        Split & Head & Tail & Found & Text & Back & Saved & Done & Addr & Stored & Count & Unchanged).
  destruct (prior_link (storage_at_launch NativeUnrTableCacheTag.launched_cache)
    _ _ _ Ready Ow Fit Earlier Prior pre data (A.outside false site start,0)
    tau own h frames 135 [RLoc (vars a);RLoc (at_cell b)] after Lt Beg eq_refl)
    as (_ & _ & _ & _ & Link).
  rewrite Mem in Link.
  destruct (variable_back i (fst data) tau own h frames (vars a) b after N (S b) w s u
    (map var_row vt) atSite trace out back At Link Vars Get Key Found Text)
    as (picks & live & clock & answer & gen & Time & Map & -> & Seen & [(ix & Bound & ->)|(err & Kind & ->)]).
  - destruct x as [D X]. cbn [snd] in Back. subst X.
    assert (Size : S d < c).
    { destruct Next as (pre0 & data0 & site0 & tau0 & h0 & suffix0 & fs0 & cf0 & _ & _ & _ & Launch & _).
      exact (running_below _ _ _ _ _ _ _ _ Launch _ _ (NativeCxxHeapLogic.lookup_cons_eq _ _ _)). }
    assert (Kept : lookup (S d) N = Some (Cell g (enc_expression rows 0))).
    { unfold N,frame_at. cbn [born memory next].
      rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia.
      destruct (NativeKernelLinearMembers.level_assigned _ _ r _ Debit) as [[saved Put] _].
      rewrite Put,NativeCxxHeapLogic.lookup_update_other by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
    pose proof (map_clock _ _ _ _ _ clock Map) as Updated.
    destruct (through_end i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
      picks own ty (NativeUnrTablePathState.factor_slot p) c rest b N clock frames gen (map var_row vt)
      ix (S d) g rows w s u ltac:(lia) ltac:(lia) Updated Kept)
      as [DoneNow|[Bad|After]].
    { exists (pre ++ trace),D,post,out,live.
      split;[now rewrite Cut,Split,app_assoc|]. split;[exact (routed_join _ _ _ _ _ Beg Head)|].
      split;[exact Tail|]. split;[exact Seen|].
      cbn [fst] in Saved. rewrite Saved. exact (saved_terms _ _ _ _ Terms Unchanged). }
    { now left. }
    { right. now left. }
    right. right. right. exists picks,fs,cf,P,b,rest,ds,limits,G,St,ts,vt,ix,gen,clock.
    split;[exact Pos|]. split;[exact Nonempty|]. split;[exact Site|]. split;[exact Old|].
    split;[exact Later|]. split;[exact Debit|]. split;[exact Key|]. split;[exact Model|].
    split;[exact Paid|]. split;[exact Room|]. split;[exact Gather|]. split;[exact Time|].
    exact (conj Updated (conj Bound After)).
  - right. right. left. apply (release_scalar _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Frame Input).
    exists picks,clock,err. split;[exact Kind|].
    refine (advance_result i init es z picks own after frames N clock (Thrown err)
      (fun v => prepared_exit n (CReturn v)) F (State M clock) (Thrown err) [] dest End _ _).
    + exists (pre ++ trace),x,post,out,live.
      split;[now rewrite Cut,Split,app_assoc|]. split;[exact (routed_join _ _ _ _ _ Beg Head)|].
      exact (conj Tail (conj Back Seen)).
    + destruct Next as (pre0 & data0 & site0 & tau0 & h0 & suffix0 & fs0 & cf0 & _ & _ & _ & _ & _ &
        _ & _ & _ & _ & ds0 & limits0 & G0 & St0 & ts0 & Builder & _).
      apply pass_drop.
      refine (passage_join _ _ _ _ [] _
        (NativeUnrTablePathStep.release_raised _ _ _ _ _ _ _ _ _ _ Old
          (proj2 (NativeKernelLinearMembers.level_assigned _ _ r _ Debit))
          (undo_level _ _ _ _ _ _ r _ Builder Debit)) _).
      apply pass_drop. apply pass_drop. apply resting.
Qed.

Definition looked_up_progress i init es z state a own M n F w poly route c amount :=
  progress_with (fun term ty f key d s ps =>
    field_write i init (List.length es) z a F_variables_ \/
    raised_to_caller i init es z a own M n F \/
    found_variable i init es z a own M n F w s poly 1 1 [(0,amount)] term ty f key d ps (S c))
    i init es z state a own M n F w poly route c amount.

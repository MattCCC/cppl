From Stdlib Require Import List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelLinearState NativeOrderedTable NativeKernelOrderedTable NativeKernelOrderedTableRotate
  NativeKernelOrderedTableHeights NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrKernelMembers NativeUnrAdaptive NativeUnrBufferMachine
  NativeUnrTableMachine NativeUnrTableLoan NativeUnrTablePickedHost NativeUnrTablePicks
  NativeUnrTableTree NativeUnrTableMembers NativeUnrTableSites NativeUnrTableStored NativeUnrTableAgreement
  NativeUnrTableProjection NativeUnrTableStorage NativeUnrTableRouting NativeUnrTableAllocation
  NativeUnrTableDonors NativeUnrTableAddressPath NativeUnrTableNaturalInsert.
From CppL Require NativeCxxMaps NativeUnrBufferSource.
From CppL Require NativeCxxFrames NativeUnrTableEnds.

From CppL Require Import NativeUnrTableReclamation NativeUnrTableOwnership NativeUnrTableOrigin NativeUnrTableRegionUpdate NativeUnrTableTermRegions NativeUnrTableTypedRegions
  NativeUnrTableReceivers NativeUnrScope NativeUnrEveryPlatform NativeUnrPlatforms NativeUnrTableAlive.
From CppL Require Import NativeUnrTableLogic NativeUnrTableCode NativeUnrTableSource NativeUnrTableDispatch
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableSubtractCalls NativeUnrTableExecution.
From CppL Require NativeUnrTableRecorded NativeUnrTableBirth NativeUnrTableValues.
From CppL Require Import NativeUnrTablePickedWalk NativeUnrTablePickedDivisions NativeUnrTablePickedPolicy
  NativeUnrTableInsertCalls NativeUnrTableParked NativeUnrTableCompared NativeUnrTableGrant NativeUnrTableValuesPhysical
  NativeUnrTableRegistrationNext NativeUnrTableRegistrationFlow NativeUnrTableTurns
  NativeUnrTablePathMove NativeUnrTablePathEmplace.
From CppL Require NativeUnrTableInsert NativeUnrTableRank NativeUnrBufferEvidence NativeUnrTableCallbacks NativeUnrTableClone NativeUnrTableStable NativeKernelLinearValues.
From CppL Require Import NativeUnrTableValuesDispatch NativeUnrTablePathFind.
From CppL Require NativeUnrTablePathCoverage NativeKernelLinear.
From CppL Require Import NativeUnrTableSearch NativeUnrTableCallbacks.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module C := NativeCxxLogic.
Module D := NativeUnrTableEnds.
Local Abbreviation field a f := (NativeCxxValue.member (at_cell a) f).
Local Abbreviation store R := (memory (space R)).
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation past_to i sigma pi d :=
  (reaches drawing reply event count (stepping i) pi (begun i sigma) d).
Local Abbreviation runs := (walk point event stepP).
Local Abbreviation body := (walk segment event segment_step).
Local Abbreviation at_host i tau own h cmd K :=
  ((actual i,(tau,H.PRunning cmd K own h)) : B.point).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).

Theorem division_region : forall i R sigma own h k K M c D m p cq gq t dt key g s es after back,
  let cmd := Invoke 136 (division_args p key) k in
  let y := at_host i sigma own h cmd K in
  let start := (sigma,Running cmd K (State M c)) in
  owned_heap R -> space R = State D m ->
  addresses R p = Some cq -> ordinary p -> table_in D cq gq t -> C.below m D ->
  (depth t < 2 ^ 28)%Z -> rows t = map division_row dt ->
  every NativeKernelLinearValues.key_fits dt -> NativeKernelLinearValues.key_fits key ->
  map_at T_divisions (rows t) g (State M c) p -> own_object p ->
  B.observes i y start -> locate R y = Some s ->
  body (AtSite s y) es (AtClient after back) -> ordinary_update R after (slot after).
Proof.
  intros * Owned Mem Addr Plain Table Low Depth Rows Fits Fit Map Own View Found Run.
  assert (Client : B.client_at i y start).
  { destruct View as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  pose proof (NativeUnrTableBirth.running_below _ _ _ _ _ _ _ _ Client) as Below.
  destruct (entering _ _ _ _ _ _ _ _ _ _ Client) as (_ & See & Tags & _).
  pose proof (separate_map _ _ _ _ _ _ _ Tags Map Own) as Free.
  pose proof (proj2 (proj1 (NoDup_cons_iff _ _) (proj1 (proj2 (proj2 Table))))) as Unique.
  pose proof (located_at R (actual i) sigma own h 136 (division_args p key) k K p cq s eq_refl Addr Found) as Located.
  rewrite Located,Mem in Run.
  destruct (local_store s) as [A n].
  set (kv := NativeKernelLinearValues.enc_key key).
  pose proof (dispatch_exact (actual i) sigma p cq (State A n) (State D m) (calls R) (claims R)
    g t kv k K own h M c Map Own See Free) as Send.
  pose proof (context_exact p cq A n D m (calls R) (claims R) gq t g key k K own h M c Table See) as Setup.
  assert (Temp : C.below (S c) (held_key key c M)).
  { apply C.below_cons.
    - exact (C.below_later _ (S c) _ Below (Nat.le_succ_diag_r _)).
    - exact (Nat.lt_succ_diag_r _). }
  destruct (divisions_source (actual i) [] A n D m (calls R) (claims R) cq gq t dt key M c p g
    TReturn [] Table Depth Rows Fits Fit Below Map) as (_ & ms & z & Stop & Walk & _).
  pose proof (fun full r => picked_store i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ms full r
    Run Send Setup Temp Unique) as Finish.
  destruct Stop as [ms j b C n2 FoundIt _ _|ms e C n2 Failed _ _|ms j C n2 e Miss _ Serve _|
    ms j C J n2 k1 K1 Miss Serve Fresh _ _ Up].
  - apply unchanged_ordinary;[exact Owned|].
    rewrite (proj1 (Finish _ _ (pop_walk _ _ _ _ _ _ _ _ _ _ C A n _ _ _ (Cell 0 kv) n2 TReturn []
      (Normal (NativeUnrTableInsertCalls.present b)) Walk))),Mem. reflexivity.
  - apply unchanged_ordinary;[exact Owned|].
    rewrite (proj1 (Finish _ _ (pop_walk _ _ _ _ _ _ _ _ _ _ C A n _ _ _ (Cell 0 kv) n2 TReturn []
      (Thrown e) Walk))),Mem. reflexivity.
  - apply unchanged_ordinary;[exact Owned|].
    rewrite (proj1 (Finish _ _ (pop_walk _ _ _ _ _ _ _ _ _ _ (tick C) A n _ _ _ (Cell 0 kv) n2 TReturn []
      (Thrown e) Walk))),Mem. reflexivity.

  - set (code := TRunning (row_of false T_divisions (HMove (Auto (at_cell n))) [HVal (VBool true)] k1) K1
      (HStore (tick C) (State (J ++ (n,Cell 0 kv) :: A) n2) (State D m) (calls R) (claims R))).
    set (Q := fun bs => forall out, node_store out = bs -> ordinary_update R out cq).
    assert (Open : opens (actual i) kernel_special T_divisions code (fun ms z =>
      exists full r, z = lands TReturn [] full r /\ memory (autos full) = A /\ ms = [] /\ Q (blocks full))).
    { apply (leave_insert_temporary _ _ _ n A TReturn [] (fun marks _ bs _ => marks = [] /\ Q bs)).
      destruct key as [[w sign] v].
      apply (divisions_parked (actual i) made_answer D m cq gq t [] (S n) j (fun a => TLeave (TReturn a))
        [TAutomatic n;TCaller TReturn] J n n2 k1 K1 (tick C) A (calls R) (claims R) 0 w sign v);
        [exact Up|exact Table|exact Low|exact Fresh|].
      intros full r Put. apply OHere. exists full,r,(Cell 0 (moved_from kv)).
      split;[reflexivity|]. split;[exact (proj1 (proj2 Put))|]. split;[reflexivity|].
      intros out Out. refine (parked_change R p cq gq t _ _ _ _ _ _ full r out Owned _ Addr
          Plain _ _ Put Out);rewrite Mem;try reflexivity;assumption. }
    assert (Short : opens (actual i) kernel_special T_divisions code (fun ms z => ms = [] /\
      exists full r, z = lands TReturn [] full r /\ Q (blocks full))).
    { eapply opens_mono;[exact Open|]. intros marks z (full & r & -> & _ & Empty & Kept).
      split;[exact Empty|]. exists full,r. exact (conj eq_refl Kept). }
    destruct (quiet_finish (actual i) T_divisions code _ ltac:(discriminate) Short)
      as (fs & z & Steps & Defined & full & r & -> & Kept).
    destruct (Finish full r (finish_walk _ _ _ _ _ _ _ _ _ _ _ Walk _ _ Steps Defined)) as (Space & _ & Slot).
    rewrite Slot. exact (Kept _ Space).
Qed.

Lemma cache_change : forall R s a q g t row te j b t',
  let M := store R in let N := memory (node_store s) in let m := next (space R) in
  owned_heap R -> C.below m M -> addresses R (field a F_values_) = Some q ->
  table_in M q g t -> table_in N q g t' ->
  rows t' = insert_at j row (rows t) -> cells t' = insert_at j b (cells t) ->
  D.nested N row te -> NoDup (b :: cells te) ->
  (forall c, In c (b :: cells te) -> m <= c) ->
  (forall c, c < m -> ~ In c (q :: cells t) -> lookup c N = lookup c M) ->
  saves_except R s q.
Proof.
  intros * Owned Low Addr Table Post Rows Cells Pair Fresh High Keep.
  apply (replace_region _ _ _ _ Owned Low Addr).
  intros l cs Same (g0 & t0 & Before & How) Unique.
  pose proof (same_root _ _ Same) as Root. change (root l = a) in Root.
  rewrite Root,Same in How. destruct How as (ts & Nested & ->).
  pose proof (read_table_exact _ _ _ _ Table) as Read. unfold M in Read.
  rewrite (read_table_exact _ _ _ _ Before) in Read. injection Read as Eq. subst t0.
  set (old := q :: cells t ++ flat_map cells ts).
  assert (Older : forall c, In c old -> c < m).
  { intros c [<-|Used];[exact (Low _ _ (proj1 Table))|].
    apply in_app_or in Used as [Used|Used].
    - destruct (nodes_in_cells _ _ _ _ (proj1 (proj2 Table)) Used) as [v Eq]. exact (Low _ _ Eq).
    - destruct (D.nested_held _ _ _ _ Nested Used) as [v Eq]. exact (Low _ _ Eq). }
  assert (Rest : Forall2 (D.nested N) (rows t) ts).
  { apply (D.nested_frame M);[|exact Nested]. intros c Used. apply Keep.
    - apply Older. right. apply in_or_app. now right.
    - exact (fun Bad => nodup_app_apart (q :: cells t) _ c Unique Bad Used). }
  set (names := q :: cells t' ++ flat_map cells (insert_at j te ts)).
  assert (Rel : Permutation names ((b :: cells te) ++ old)).
  { unfold names,old. rewrite Cells,(insert_at_perm _ j b (cells t)),
      (Permutation_flat_map cells (insert_at_perm _ j te ts)). cbn [flat_map app]. apply (Permutation_count_occ Nat.eq_dec). intros x.
    do 2 (cbn [count_occ]; repeat rewrite count_occ_app).
    destruct (Nat.eq_dec q x),(Nat.eq_dec b x);lia. }
  exists names. split.
  - exists g,t'. split;[exact Post|]. rewrite Root,Same.
    exists (insert_at j te ts). split;[|reflexivity]. rewrite Rows.
    exact (D.forall2_inserted _ _ _ _ _ _ j _ _ Rest (fun _ _ _ H => H) Pair).
  - split.
    + apply (Permutation_NoDup (Permutation_sym Rel)),nodup_app_iff.
      split;[exact Fresh|]. split;[exact Unique|].
      intros c Here There. exact (Nat.lt_irrefl _ (Nat.le_lt_trans _ _ _ (High c Here) (Older c There))).
    + intros c Lt Away. split.
      * intro Used. apply (Permutation_in _ Rel) in Used. apply in_app_or in Used as [Used|Used].
        -- exact (Nat.lt_irrefl _ (Nat.le_lt_trans _ _ _ (High c Used) Lt)).
        -- exact (Away Used).
      * apply Keep;[exact Lt|]. intros [<-|Here];apply Away;[left;reflexivity|]. right. now apply in_or_app;left.
Qed.

Lemma cache_put : forall E R a q g t ks vs w sign u te rs x h ns h2 J A n j full r e s,
  owned_heap R -> blocks h = space R -> C.below (next (space R)) (store R) ->
  addresses R (field a F_values_) = Some q -> table_in (store R) q g t ->
  values_made E ks vs w sign u te rs x h ns h2
    (match e with Normal p => Normal (VPair (fst p) (snd p)) | Thrown d => Thrown d end) ->
  put_end made_answer q g t J A n j h2 e full r ->
  node_store s = blocks full -> saves_except R s q.
Proof.
  intros * Owned Init Low Addr Table Made Put Output.
  destruct (values_made_alike E _ _ _ _ _ _ _ _ _ _ _ _ Made) as [_ Copy].
  cbv zeta in Copy. rewrite Init in Copy.
  destruct (refusal E (enc_typed w sign u) (next (client h))) as [d|].
  - destruct Copy as (Er & _ & _ & Eq). destruct e;[discriminate|].
    destruct Put as (_ & _ & _ & _ & _ & End).
    apply unchanged_space;[exact Owned|]. now rewrite Output,End,Eq.
  - destruct Copy as (_ & _ & Copy).
    destruct (refusal E (enc_expression rs x) (NativeUnrTableCompared.after (enc_typed w sign u)
      (next (client h)))) as [d|].
    + destruct Copy as [Er Eq]. destruct e;[discriminate|].
      destruct Put as (_ & _ & _ & _ & _ & End).
      apply unchanged_space;[exact Owned|]. now rewrite Output,End,Eq.
    + destruct Copy as (te' & L & Er & Held & More & Le & Prefix & Fresh & Unique).
      destruct e as [[k v]|d];[|discriminate]. cbn [fst snd] in Er. unfold VPair in Er. injection Er as -> ->.
      destruct Put as (_ & _ & _ & _ & _ & _ & _ & Touch & t' & Post & Rows & Cells).
      rewrite <- Output in Post,Touch.
      assert (Old : forall c, In c (q :: cells t) -> c < next (space R)).
      { intros c [<-|Here];[exact (Low _ _ (proj1 Table))|].
        destruct (nodes_in_cells _ _ _ _ (proj1 (proj2 Table)) Here) as [v Eq]. exact (Low _ _ Eq). }
      apply (cache_change _ _ _ _ _ _ _ te' _ _ _ Owned Low Addr Table Post Rows Cells).
      * split;[exists w,sign,u;reflexivity|]. exists rs,x. split;[reflexivity|].
        refine (holds_frame _ _ _ _ _ Held).
        intros c Here. apply Touch. pose proof (Fresh _ Here). intros [Eq|Bad];[lia|].
        pose proof (Old _ Bad). lia.
      * constructor;[|exact Unique]. intro Here. pose proof (Fresh _ Here). lia.
      * intros c [<-|Here];[exact Le|exact (proj1 (Fresh _ Here))].
      * intros c Lt Away. rewrite Touch by (intros [Eq|Bad];[lia|contradiction]).
        rewrite More. apply NativeUnrTableClone.lookup_over. intro Here. pose proof (Prefix _ Here). lia.
Qed.

Lemma value_site : forall i R sigma own h k K M c D m a rs cq addr idx g x te seq q tg,
  let p := values_field a in let key := at_cell addr in let expr := at_cell idx in
  let cmd := Invoke 137 [RLoc p;RLoc key;RLoc expr] k in
  let y := at_host i sigma own h cmd K in
  space R = State D m ->
  addresses R p = Some cq -> addresses R (field idx F_terms) = Some q -> table_in D q tg te ->
  map_at T_values rs g (State M c) p -> fetch M expr = Some (enc_expression seq x) ->
  B.client_at i y (sigma,Running cmd K (State M c)) ->
  locate R y = Some (Site p cq (State (expression_locals M idx te x) c) (State D m) (calls R) (claims R)).
Proof.
  intros * Mem Addr Terms Physical Map Expr Client.
  destruct (entering _ _ _ _ _ _ _ _ _ _ Client) as (_ & See & _).
  unfold y,cmd,expr,key. cbn [locate snd target locals at_cell].
  rewrite See,Addr,Mem.
  pose proof (map_fetch _ _ _ _ _ Map) as At. cbn [memory] in At |- *.
  rewrite At. cbn [map_value T_values i_order i_key i_value].
  unfold expr in Expr. rewrite Terms,Expr. cbn [enc_expression].
  now rewrite (read_table_exact _ _ _ _ Physical).
Qed.

Theorem value_region : forall i R sigma own h k K M c D m a ds L G budget st rs cq gq t w sign v addr idx g x te seq limit q tg s es out back,
  let p := values_field a in let key := at_cell addr in let expr := at_cell idx in
  let cmd := Invoke 137 [RLoc p;RLoc key;RLoc expr] k in
  let y := at_host i sigma own h cmd K in
  let start := (sigma,Running cmd K (State M c)) in
  owned_heap R -> space R = State D m ->
  addresses R p = Some cq -> addresses R (field idx F_terms) = Some q -> table_in D q tg te ->
  NativeKernelLinear.builder_at M a ds L G budget st ->
  NativeUnrTablePathCoverage.cache_room limit st -> (Z.of_nat limit <= 3 * 2 ^ 63)%Z ->
  table_in D cq gq t -> values_kept D t rs -> C.below m D ->
  map_at T_values rs g (State M c) p -> NativeKernelLinearValues.key_fits (w,sign,v) ->
  fetch M key = Some (enc_typed w sign v) -> fetch M expr = Some (enc_expression seq x) ->
  holds_terms D te seq -> B.observes i y start -> locate R y = Some s ->
  body (AtSite s y) es (AtClient out back) -> saves_except R out (slot out) /\ slot out = cq.
Proof.
  intros * Owned Mem Addr Terms Physical Builder Room Bound Table Kept Low Map Fit Key Expr Held View Found Run.
  assert (Client : B.client_at i y start).
  { destruct View as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  pose proof (NativeUnrTableBirth.running_below _ _ _ _ _ _ _ _ Client) as Below.
  destruct (entering _ _ _ _ _ _ _ _ _ _ Client) as (_ & See & _).
  pose proof (values_depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Builder Table Kept Map Room Bound) as Depth.
  destruct (builder_values _ _ _ _ _ _ _ _ _ _ Builder Map) as [(names & Names & Fits) _].
  destruct (expression_reads _ _ _ _ _ _ _ _ te Key Expr) as [Phys PhysicalExpr].
  set (A := expression_locals M idx te x) in *.
  set (site := Site p cq (State A c) (State D m) (calls R) (claims R)).
  assert (Lookup : locate R y = Some site).
  { exact (value_site i R sigma own h k K M c D m a rs cq addr idx g x te seq q tg
      Mem Addr Terms Physical Map Expr Client). }
  rewrite Lookup in Found. injection Found as <-.
  pose proof (proj2 (proj1 (NoDup_cons_iff _ _) (proj1 (proj2 (proj2 Table))))) as Unique.
  pose proof (dispatch_values (actual i) sigma p cq (State A c) (State D m) (calls R) (claims R)
    g addr idx k K own h M c t rs (shown_length _ _ _ _ (proj1 Kept)) Map See) as Send.
  assert (Setup : context_at site (waiting_values p cq g t (State A c) addr idx k K own h) =
    Some (Context addr t M p key g)).
  { unfold context_at,waiting_values,site.
    cbn [node_store NativeUnrTableProjection.slot memory saved_call H.p_store H.p_args H.p_held at_cell].
    rewrite (read_table_exact _ _ _ _ Table),See. reflexivity. }
  destruct (values_started (actual i) [] M A c D m (calls R) (claims R) cq gq t rs names w sign v p addr expr g
    TReturn [] Table Depth Kept Names Fits Fit Below Key Phys Map) as (ms & z & Stop & Walk & _).
  pose proof (fun full r => picked_store i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ms full r Run Send Setup Below Unique) as Finish.
  destruct Stop as [ms j b C n2 FoundIt _ _|ms e C n2 Failed _ _|ms j C n2 e Miss _ Serve _|
    ms j C J n2 k1 K1 Miss Serve Fresh _ _ Up].
  - destruct (Finish _ _ (finish_return _ _ _ _ _ _ _ _ _ _ _ (Normal (NativeUnrTableInsertCalls.present b)) _ _ Walk))
      as (Store & _ & Slot).
    split;[apply unchanged_space;[exact Owned|now rewrite Store,Mem]|exact Slot].
  - destruct (Finish _ _ (finish_return _ _ _ _ _ _ _ _ _ _ _ (Thrown e) _ _ Walk)) as (Store & _ & Slot).
    split;[apply unchanged_space;[exact Owned|now rewrite Store,Mem]|exact Slot].
  - destruct (Finish _ _ (finish_return _ _ _ _ _ _ _ _ _ _ _ (Thrown e) _ _ Walk)) as (Store & _ & Slot).
    split;[apply unchanged_space;[exact Owned|now rewrite Store,Mem]|exact Slot].

  - set (code := TRunning (row_of false T_values (HLoc (Auto key)) [HLoc (Auto expr)] k1) K1
      (HStore (tick C) (State (J ++ A) n2) (State D m) (calls R) (claims R))).
    set (Q := fun (_ : list note) full (_ : ending hrv) =>
      forall s, node_store s = blocks full -> saves_except R s cq).
    pose proof (C.fetch_root _ _ _ _ Key Below) as Early.
    pose proof (C.fetch_root _ _ _ _ Expr Below) as Also.
    assert (Open : opens (actual i) kernel_table T_values code (fun marks z =>
      exists ns full r, marks = noting ns /\ z = lands TReturn [TCaller TReturn] full r /\ Q ns full r)).
    { apply (values_parked (actual i) made_answer D m cq gq t [] c j TReturn [TCaller TReturn]
        J n2 k1 K1 (tick C) A (calls R) (claims R) (Auto key) (Auto expr) w sign v te seq x);
        [exact Up|exact Table|exact Low| | |exact Held|].
      - rewrite (NativeUnrTableInsert.fetch_outer_over _ _ _ _ _ c _ _ (Auto key) Early Fresh). exact Phys.
      - rewrite (NativeUnrTableInsert.fetch_outer_over _ _ _ _ _ c _ _ (Auto expr) Also Fresh). exact PhysicalExpr.
      - intros ns h2 full r e Made Put. apply OHere. rewrite app_nil_r.
        exists ns,full,r. split;[reflexivity|]. split;[reflexivity|].
        intros t0 Output. refine (cache_put _ R a cq gq t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Owned
          _ _ Addr _ Made Put Output);[exact (eq_sym Mem)|rewrite Mem;assumption|rewrite Mem;assumption]. }
    destruct (recorded_tail (actual i) code [TCaller TReturn] Q Open)
      as (fs & ns & full & r & Steps & Defined & Keep).
    destruct (picked_store i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ full r Run Send Setup Below Unique
      (finish_return _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (finish_notes _ _ _ _ _ _ _ _ _ _ _ Walk _ _ _ Steps Defined))) as (Space & _ & Slot).
    split;[rewrite Slot;exact (Keep _ Space)|exact Slot].
Qed.

Definition cache_at_put := forall i sigma, ready i ->
  forall pi tau p id args k K M c,
    let cmd := Invoke id (RLoc p :: args) k in
    past_to i sigma pi (tau,Running cmd K (State M c)) ->
    putting cmd = true ->
    ordinary p \/ exists rs, fetch M p = Some (map_value T_values rs).

Lemma divisions_ordinary : forall R p q tag t dt,
  owned_heap R -> addresses R p = Some q -> table_in (store R) q tag t ->
  rows t = map division_row dt -> rows t <> [] -> ordinary p.
Proof.
  intros * Owned Addr Table Rows Used.
  destruct (cache_rows _ _ _ _ _ Owned Addr Table) as [Plain|(ts & Nested)];[exact Plain|].
  rewrite Rows in Nested,Used. destruct dt as [|[[w sign] d] dt];[contradiction|].
  inversion Nested as [|z te zs rest Pair Tail];subst.
  destruct Pair as [_ (rs & x & Val & _)]. discriminate.
Qed.

Definition empty_cache (M : NativeCxxLogic.heap) cmd :=
  match cmd with
  | Invoke _ (RLoc p :: _) _ =>
      forall T, fetch M p = Some (map_value T []) ->
      ordinary p \/ exists rs, fetch M p = Some (map_value T_values rs)
  | _ => True end.

Lemma numeric_ordinary : forall R p q tag t T keys g M c,
  owned_heap R -> addresses R p = Some q -> table_in (store R) q tag t ->
  keyed_by t keys -> map_at T (rows t) g (State M c) p -> i_order T = None ->
  (forall T, fetch M p = Some (map_value T []) ->
    ordinary p \/ exists rs, fetch M p = Some (map_value T_values rs)) ->
  ordinary p.
Proof.
  intros * Owned Addr Stored Keys Map Order Cache.
  pose proof (map_fetch _ _ _ _ _ Map) as At. cbn [memory] in At.
  destruct (rows t) as [|r rs] eqn:Rows.
  2: { apply (indexed_ordinary _ _ _ _ _ _ Owned Addr Stored (proj1 Keys)).
       intro Empty. pose proof (NativeUnrTableInsert.rows_cells t) as Len.
       rewrite Rows,Empty in Len. discriminate. }
  destruct (Cache T At) as [Good|[rs Bad]];[exact Good|].
  rewrite At in Bad. unfold map_value in Bad. rewrite Order in Bad. discriminate.
Qed.

Definition response_memory (back : B.point) : NativeCxxLogic.heap :=
  match snd (snd back) with
  | H.PRunning _ _ own h | H.PUnwound _ _ own h => memory (src own h)
  | _ => [] end.

Lemma response_seen : forall i tau own saved k K r f N d,
  B.client_at i (response_point (actual i) tau own (at_clock saved f) k K r 0)
    (tau,ends k K (State N f) r) ->
  response_memory (response_point (actual i) tau own (at_clock saved d) k K r (f-d)) = N.
Proof.
  intros i tau own saved k K [v|e] f N d [[_ See] _];inversion See;reflexivity.
Qed.

Definition cache_keys (rs : list (value * value)) :=
  exists keys, map fst rs = map NativeKernelLinearValues.enc_key keys /\
    every NativeKernelLinearValues.key_fits keys.

Lemma cache_keys_insert : forall rs j w sign v expr,
  cache_keys rs -> NativeKernelLinearValues.key_fits (w,sign,v) ->
  cache_keys (insert_at j (enc_typed w sign v,expr) rs).
Proof.
  intros * (keys & Rows & Fit) Key.
  exists (insert_at j (w,sign,v) keys). split.
  - unfold insert_at. rewrite !map_app.
    cbn [map]. rewrite <- !firstn_map, <- !skipn_map, Rows. reflexivity.
  - exact (NativeKernelLinearValues.every_insert_at _ _ _ _ _ Fit Key).
Qed.

Theorem value_receipt : forall i R tau own h K M c D m a addr idx k s es out back,
  let p := values_field a in
  let cmd := Invoke 137 [RLoc p;RLoc (at_cell addr);RLoc (at_cell idx)] k in
  let y := at_host i tau own h cmd K in
  owned_heap R -> space R = State D m -> C.below m D ->
  B.observes i y (tau,Running cmd K (State M c)) ->
  empty_cache M cmd -> linked R M c D cmd -> locate R y = Some s ->
  body (AtSite s y) es (AtClient out back) ->
  (exists pending code, dispatch_site s y = Some (pending,code) /\
    H.p_index (saved_call pending) = 137%positive /\ object pending = p) /\
  exists cq gq t rs, addresses R p = Some cq /\
    table_in (memory (node_store out)) cq gq t /\
    values_kept (memory (node_store out)) t rs /\
    cache_keys rs /\ fetch (response_memory back) p = Some (map_value T_values rs).
Proof.
  intros * Own Mem Small View Cache Link Found Run.
  assert (Client : B.client_at i y (tau,Running cmd K (State M c))).
  { destruct View as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  remember cmd as op eqn:Eq in Link.
  destruct Link as
    [ | | | |T slot tag t keys g l q ix id args raw z k0 Addr Order Key Tabled Keys Map Object Got Fit Args Coerce
    | | |b ds L G budget st rs slot tag t w sign v u j g x te seq limit k0 q tg Addr Terms
        Physical Builder Room Bound Table Kept Map Fit Key Expr Held
    | | | ];try discriminate Eq.
  - unfold cmd,inserting in Eq. injection Eq as _ Change _ _ _. subst l.
    assert (Stored : table_in (store R) slot tag t) by (rewrite Mem;exact Tabled).
    pose proof (numeric_ordinary _ _ _ _ _ _ _ _ _ _ Own Addr Stored Keys Map Order Cache) as Plain.
    assert (Bad : same_place p (field (root p) F_values_) = true).
    { apply NativeCxxFrames.same_place_paths;reflexivity. }
    unfold ordinary in Plain. congruence.
  - unfold cmd,p,values_field in Eq. injection Eq as -> -> -> ->.
    pose proof (value_site i R tau own h k K M c D m a rs slot addr idx g x te seq q tg
      Mem Addr Terms Physical Map Expr Client) as Site.
    unfold y,cmd,p in Found. rewrite Site in Found. injection Found as <-.
    split.
    { destruct (entering _ _ _ _ _ _ _ _ _ _ Client) as (_ & See & _).
      pose proof (dispatch_values (actual i) tau p slot (State (expression_locals M idx te x) c)
        (State D m) (calls R) (claims R) g addr idx k K own h M c t rs
        (shown_length _ _ _ _ (proj1 Kept)) Map See) as Dispatch.
      eexists _,_. split;[exact Dispatch|]. now split. }
    destruct (values_insert_segment_ranked i a ds L G budget st rs M c D m (calls R) (claims R)
      slot tag t w sign v addr idx g x te seq tau own h k K (turn (actual i)) limit
      Builder Room Bound Table Kept Map Small Fit Key Expr Held Client)
      as (full & physical & policy & prior & fs & nextP & saved & N & f & r & rs' & t' & g' &
        _ & _ & _ & Move & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
        Next & After & Values & Map' & Update).
    destruct (NativeUnrTableRecorded.one_receipt _ _ _ Run eq_refl _ _ Move eq_refl) as [_ Back].
    injection Back as -> ->. exists slot,tag,t',rs'.
    split;[exact Addr|]. split;[exact After|]. split;[exact Values|].
    split.
    { pose proof (proj1 (builder_values _ _ _ _ _ _ _ _ _ _ Builder Map)) as Keys.
      destruct r as [answer|e].
      - destruct Update as (ix & [|] & _ & _ & -> & _).
        + exact (cache_keys_insert _ _ _ _ _ _ Keys Fit).
        + exact Keys.
      - destruct Update as (_ & -> & _). exact Keys. }
    rewrite (response_seen _ _ _ _ _ _ _ _ _ _ Next). exact (map_fetch _ _ _ _ _ Map').
Qed.

Definition affects_only R s cmd :=
  saves_except R s (slot s) /\
  forall a, addresses R (field a F_values_) = Some (slot s) ->
    memory (node_store s) = store R \/
    exists addr idx k, cmd = Invoke 137
      [RLoc (field a F_values_);RLoc (at_cell addr);RLoc (at_cell idx)] k.

Lemma affects_ordinary : forall R s cmd, ordinary_update R s (slot s) -> affects_only R s cmd.
Proof. intros * [Change Safe]. split;[exact Change|]. intros a At. left. exact (Safe a At). Qed.

Lemma insert_here : forall i R tau own h K M c D m cmd s es out back,
  let y := at_host i tau own h cmd K in
  let d := (tau,Running cmd K (State M c)) in
  empty_cache M cmd -> B.observes i y d -> space R = State D m -> C.below m D ->
  linked R M c D cmd -> putting cmd = true ->
  locate R y = Some s -> body (AtSite s y) es (AtClient out back) ->
  owned_heap R -> affects_only R out cmd.
Proof.
  intros i R tau own h K M c D m cmd s es out back y d
    Cache View Mem Low Link Put Found Run Owned.
  unfold y,d in *. clear y d.
  destruct Link as
    [T rs g p id t slot tag k Addr Id
    |T rs g p id t slot tag k x index Addr Id
    | | |T slot tag t keys g p q ix id args raw x k Addr Order Key Tabled Keys Map Object Got Fit Args Coerce
    |slot tag t dt key p g k Addr Table Depth Rows Keys Fit Map Object
    |a slot tag t addr idx ix w sign v budget fields k Addr Tabled Read Obj Key Index Fit Limit Valid
    |a ds L G budget st rs slot tag t w sign v addr idx g x te seq limit k q tg Addr Terms
        Physical Builder Room Bound Table Kept Map Fit Key Expr Held
    | | | ];try discriminate Put.
  - destruct Id as [-> | [-> | ->]];discriminate.
  - destruct Id as [-> | [-> | ->]];discriminate.
  - assert (Stored : table_in (store R) slot tag t) by (rewrite Mem;exact Tabled).
    pose proof (numeric_ordinary _ _ _ _ _ _ _ _ _ _ Owned Addr Stored Keys Map Order Cache) as Plain.
    apply affects_ordinary. refine (numeric_return i R tau own h k K M c D m T slot tag t keys g p q ix id args raw x s es out back
      Owned Mem Addr Plain _ Map Object Got Fit Args Coerce
      View Found Run).
    rewrite Mem. exact (conj Order (conj Key (conj Tabled (conj Keys Low)))).
  - assert (Plain : ordinary p).
    { assert (Stored : table_in (store R) slot tag t) by (rewrite Mem;exact Table).
      pose proof (map_fetch _ _ _ _ _ Map) as At. cbn [memory] in At.
      destruct (rows t) as [|r rs] eqn:Head.
      2: { apply (divisions_ordinary _ _ _ _ _ dt Owned Addr Stored (eq_trans Head Rows)).
           rewrite Head. discriminate. }
      destruct (Cache T_divisions At) as [Good|[rs Bad]];[exact Good|].
      rewrite At in Bad. discriminate. }
    apply affects_ordinary. exact (division_region i R tau own h k K M c D m p slot tag t dt key g s es out back
      Owned Mem Addr Plain Table Low Depth Rows Keys Fit Map Object View Found Run).
  - apply affects_ordinary. exact (variable_region i R tau own h k K M c D m a slot tag t addr idx ix w sign v budget fields s es out back
      Owned Mem Addr Tabled Low Read Obj Key Index Fit Limit Valid View Found Run).
  - destruct (value_region i R tau own h k K M c D m a ds L G budget st rs slot tag t w sign v addr idx g x te seq
      limit q tg s es out back Owned Mem Addr Terms Physical Builder Room Bound Table Kept Low Map Fit Key Expr
      Held View Found Run) as [Saved Slot].
    split;[exact Saved|]. intros b Here. rewrite Slot in Here.
    pose proof (same_root _ _ (slot_unique _ _ _ _ (directory_owned _ Owned) Addr Here)) as Same.
    change (b = a) in Same. subst b. right. now exists addr,idx,k.
Qed.

Lemma insert_regions : cache_at_put -> forall i sigma, ready i ->
  forall R pi tau own h K M c D m cmd s es out back,
  let y := at_host i tau own h cmd K in
  let d := (tau,Running cmd K (State M c)) in
  past_to i sigma pi d -> B.observes i y d -> space R = State D m -> C.below m D ->
  linked R M c D cmd -> putting cmd = true ->
  locate R y = Some s -> body (AtSite s y) es (AtClient out back) ->
  owned_heap R -> owned_heap (save R out).
Proof.
  intros Cache i sigma Ready R pi tau own h K M c D m cmd s es out back y d
    Past View Mem Low Link Put Found Run Owned.
  refine (proj1 (proj1 (insert_here _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ View Mem Low Link Put Found Run Owned))).
  destruct cmd;try exact I. destruct args as [|[| |] args];try exact I.
  intros T _. exact (Cache _ _ Ready _ _ _ _ _ _ _ _ _ Past Put).
Qed.

Theorem insertion_storage : cache_at_put -> insertion_returns.
Proof.
  intros Cache i sigma Ready pi pre u v tau own h K cmd s es out back R y state d
    Run Call Past View Link Put Found Path Owned.
  pose proof (proj2 (numbered_run _ _ _ _ _ Run)) as Small.
  destruct state as [M c]. unfold R in *. destruct (space (fst u)) as [D m] eqn:Mem.
  exact (insert_regions Cache _ _ Ready _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Past View Mem Small
    Link Put Found Path Owned).
Qed.

Theorem from_storage : owned_receivers -> cache_at_put -> written_refs -> m7 host.
Proof.
  intros Inputs Cache. exact (from_insertions Inputs (insertion_storage Cache)).
Qed.

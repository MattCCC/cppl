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
From CppL Require Import NativeUnrTableNaturalInsert NativeUnrTableRegionUpdate NativeUnrTableLogic
  NativeUnrTableArguments NativeUnrTableSites NativeUnrTableRegistrationFlow.
From CppL Require Import NativeUnrTableAllocation NativeUnrTableSecured NativeUnrTableRegistrationTerms
  NativeUnrTablePathSingleton NativeUnrTableSearch.
From CppL Require NativeUnrTableCacheTag NativeUnrTableRecorded NativeUnrTablePosted NativeCxxHeapLogic
  NativeUnrTableCallbacks.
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


Lemma inserted_terms : forall (pair : bool) R M c D f idx arg k ps,
  linked R M c D (Invoke (if pair then 137%positive else 136%positive) [RLoc (terms f);RLoc idx;arg] k) ->
  fetch M (terms f) = Some (map_value T_terms (enc_terms ps)) ->
  exists slot tag t, addresses R (terms f) = Some slot /\ table_in D slot tag t /\ rows t = enc_terms ps.
Proof.
  intros * Link Stored.
  destruct pair; inversion Link; subst;
  match goal with At : map_at _ (rows ?t) _ _ _ |- _ =>
    pose proof (map_fetch _ _ _ _ _ At) as Get;
    cbn [memory] in Get; rewrite Stored in Get; unfold map_value in Get;
    injection Get as _ _ _ Same; do 3 eexists;split;[eassumption|];split;[eassumption|now symmetry]
  end.
Qed.

Lemma prior_rows : forall R M c D f idx arg k ps,
  linked R M c D (Invoke 137 [RLoc (terms f);RLoc idx;arg] k) ->
  fetch M (terms f) = Some (map_value T_terms (enc_terms ps)) ->
  exists slot tag t, addresses R (terms f) = Some slot /\ table_in D slot tag t /\ rows t = enc_terms ps.
Proof. exact (inserted_terms true). Qed.

Lemma coefficient_leaf : forall R M c D f idx arg k,
  NativeUnrTableReceivers.linked R M c D (Invoke 137 [RLoc (terms f);RLoc idx;arg] k) ->
  fetch M (terms f) = Some (map_value T_terms []) ->
  exists slot tag, addresses R (terms f) = Some slot /\ table_in D slot tag Leaf.
Proof.
  intros * Link Empty.
  destruct (prior_rows _ _ _ _ _ _ _ _ [] Link Empty) as (slot & tag & t & Addr & Stored & Rows).
  exists slot,tag. split;[exact Addr|]. destruct t.
  - exact Stored.
  - cbn [rows] in Rows. destruct (rows t1);discriminate.
Qed.

Local Abbreviation body := (walk segment event segment_step).
Lemma coefficient_post_at_physical : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall prefix data site e rest z dest tau own h K k M c f idx arg v ix,
  let cmd := Invoke 137 [RLoc (terms f);RLoc idx;arg] k in let first := at_host i tau own h cmd K in
  let x := (data,(A.outside false site first,0)) in
  let reply := coefficient_result (actual i) (State M c) f ix v in
  List.length prefix < n -> runs (initial i init) prefix x ->
  runs x (e::rest) z -> calling (snd z) = Some dest ->
  src own h = State M c -> fetch M idx = Some (V_index ix) -> fits_index ix ->
  lookup f M = Some (Cell 0 (enc_expression [] 0)) ->
  coefficient_argument M arg v -> NativeKernelObjects.fits_wide v ->
  exists events (y : NativeUnrTableRouting.point) suffix out saved,
    let target := (tau, ends k K (fst reply) (snd reply)) in
    let back := response_point (actual i) tau own saved k K (snd reply) 0 in
    snd (fst y) = (None,None) /\
    e::rest = events ++ suffix /\ runs x events y /\ runs y suffix z /\
    snd y = (A.outside false out back,0) /\ fst (fst y) = save (fst data) out /\
    client_at i back target /\
    (forall slot, addresses (fst data) (terms f) = Some slot -> ordinary_update (fst data) out slot) /\
    (exists slot tag t version,
       addresses (fst data) (terms f) = Some slot /\
       table_in (memory (space (fst (fst y)))) slot tag t /\
       map_at T_terms (rows t) version (fst reply) (terms f)) /\
    exists from, locate (fst data) first = Some from /\ body (AtSite from first) events (AtClient out back).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Lt Run Path End Source Index Size Obj Value Wide.
  assert (Empty : fetch M (terms f) = Some (map_value T_terms [])).
  { eapply NativeCxxLogic.fetch_member;[exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Obj)|reflexivity]. }
  assert (Call : calling (snd x) = Some first) by reflexivity.
  destruct (prior_link (storage_at_launch NativeUnrTableCacheTag.launched_cache)
    _ _ _ Ready Ow Fit Earlier Prior prefix data (snd x) tau own h K 137
    [RLoc (terms f);RLoc idx;arg] k Lt Run Call)
    as (pi & Past & View & Owned & Link).
  rewrite Source in Link,View.
  assert (Client : client_at i first (tau,Running cmd K (State M c))).
  { destruct View as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  destruct (coefficient_leaf (fst data) M c _ f idx arg k Link Empty) as (slot & tag & Addr & Stored).
  destruct (member_until_client _ _ _ _ _ _ Path Call (calling_client _ _ End))
    as (s & fs & y & post & out & back & num & Found & Cut & Head & Tail & Text & Back & Saved & Cleared & Done & Time).
  specialize (Time (NativeUnrTablePosted.put_mode i tau own h k K M c 137
     (terms f) [RLoc idx;arg] T_terms [] View Empty)).
  subst num.
  pose proof (located_at (fst data) (actual i) tau own h 137
    [RLoc (terms f);RLoc idx;arg] k K
    (terms f) slot s eq_refl Addr Found) as Located.
  pose proof (proj2 (numbered_run _ _ _ _ _ Run)) as Small.
  pose proof Text as Raw. rewrite Located in Text.
  destruct (space (fst data)) as [D m] eqn:Heap.
  set (stored := HStore (State [] c) (State M c) (State D m) (calls (fst data)) (claims (fst data))).
  assert (Natural : natural_table T_terms stored slot tag Leaf []).
  { split;[reflexivity|]. split;[reflexivity|]. split;[exact Stored|].
    split;[|exact Small]. split;[reflexivity|]. split;constructor. }
  assert (Map : map_at T_terms (rows Leaf) 0 (State M c) (terms f)).
  { exists (enc_expression [] 0). split;[exact Obj|].
    split;[now left|reflexivity]. }
  assert (Own : own_object (terms f)).
  { split;[reflexivity|]. constructor;[eexists;reflexivity|constructor]. }
  assert (Args : insert_arguments T_terms M 137 [arg] (V_wide v) (V_wide v)).
  { destruct Value as [->|(p & -> & Get)].
    - exact (EmplaceValue T_terms M _ (simple_wide _ Wide)).
    - exact (EmplaceLocal T_terms M _ _ Get (simple_wide _ Wide)). }
  destruct (insert_segment i (turn (actual i)) (local_store s) T_terms tau own h k K
     M c D m (calls (fst data)) (claims (fst data)) slot tag Leaf [] 0 (terms f) idx ix 137
     [arg] (V_wide v) (V_wide v) Natural Map Own Index Size
     Args (wide_coerces _ Wide) Client)
    as (full & answer & es & physical & ns & saved & N & d & r & tree & keys & version &
       Walk & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & At & New & Field & _ & _ & Put & body & _ & Trace).
  destruct (NativeUnrTableRecorded.one_receipt _ _ _ Text eq_refl _ _ Walk eq_refl) as [_ Same].
  injection Same as -> ->.
  assert (Result : (State N d,r) = reply).
  { pose proof (coefficient_passage (actual i) (State M c) f idx ix arg v Obj Index Size Value Wide) as Insert.
    fold reply in Insert. destruct reply as [state value].
    destruct (stopped_table _ _ _ _ _ _ _ _ _ _ _ _ Insert Trace) as (Eq & -> & _).
    rewrite Eq;reflexivity. }
  rewrite <- Result.
  eexists fs,y,post,_,(NativeUnrTableCallbacks.at_clock saved d).
  split;[exact Cleared|].
  split;[exact Cut|]. split;[exact Head|]. split;[exact Tail|].
  split;[refine (eq_trans Back _);destruct r;reflexivity|]. split;[exact Saved|]. split;[exact At|].
  split.
  { intros q Also. rewrite Addr in Also. injection Also as <-.
    refine (natural_put _ _ _ _ _ _ stored _ _ _ _ _ full _ _ _ (terms f) Owned
      (eq_sym Heap) Addr ltac:(change ((f =? f)%nat && false = false);apply andb_false_r) Natural Put _). reflexivity. }
  split.
  { exists slot,tag,tree,version. split;[exact Addr|].
    split;[rewrite Saved;exact (proj1 (proj2 (proj2 New)))|exact Field]. }
  exists s. split;[exact Found|]. destruct r;exact Raw.
Qed.

Lemma coefficient_post_at : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall prefix data site e rest z dest tau own h K k M c f idx arg v ix,
  let cmd := Invoke 137 [RLoc (terms f);RLoc idx;arg] k in let first := at_host i tau own h cmd K in
  let x := (data,(A.outside false site first,0)) in
  let reply := coefficient_result (actual i) (State M c) f ix v in
  List.length prefix < n -> runs (initial i init) prefix x ->
  runs x (e::rest) z -> calling (snd z) = Some dest ->
  src own h = State M c -> fetch M idx = Some (V_index ix) -> fits_index ix ->
  lookup f M = Some (Cell 0 (enc_expression [] 0)) ->
  coefficient_argument M arg v -> NativeKernelObjects.fits_wide v ->
  exists events y suffix out saved,
    let target := (tau, ends k K (fst reply) (snd reply)) in
    let back := response_point (actual i) tau own saved k K (snd reply) 0 in
    e::rest = events ++ suffix /\ runs x events y /\ runs y suffix z /\
    snd y = (A.outside false out back,0) /\ fst (fst y) = save (fst data) out /\
    client_at i back target /\
    (forall slot, addresses (fst data) (terms f) = Some slot -> ordinary_update (fst data) out slot) /\
    (exists slot tag t version,
       addresses (fst data) (terms f) = Some slot /\
       table_in (memory (space (fst (fst y)))) slot tag t /\
       map_at T_terms (rows t) version (fst reply) (terms f)) /\
    exists from, locate (fst data) first = Some from /\ body (AtSite from first) events (AtClient out back).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Lt Run Path End Source Index Size Obj Value Wide.
  destruct (coefficient_post_at_physical i init n Ready Ow Fit Earlier Prior prefix data site e rest z dest tau own h K k M c f idx arg v ix Lt Run Path End Source Index Size Obj Value Wide)
    as (events & y & suffix & out & saved & _ & Result).
  exists events,y,suffix,out,saved. exact Result.
Qed.

Lemma coefficient_post : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall prefix data site e rest z dest tau own h K k M c f idx arg v,
  let cmd := Invoke 137 [RLoc (terms f);RLoc idx;arg] k in let first := at_host i tau own h cmd K in
  let x := (data,(A.outside false site first,0)) in
  let reply := coefficient_result (actual i) (State M c) f 0 v in
  List.length prefix < n -> runs (initial i init) prefix x ->
  runs x (e::rest) z -> calling (snd z) = Some dest ->
  src own h = State M c -> fetch M idx = Some (V_index 0) ->
  lookup f M = Some (Cell 0 (enc_expression [] 0)) ->
  coefficient_argument M arg v -> NativeKernelObjects.fits_wide v ->
  exists events y suffix out saved,
    let target := (tau, ends k K (fst reply) (snd reply)) in
    let back := response_point (actual i) tau own saved k K (snd reply) 0 in
    e::rest = events ++ suffix /\ runs x events y /\ runs y suffix z /\
    snd y = (A.outside false out back,0) /\ fst (fst y) = save (fst data) out /\
    client_at i back target /\
    (forall slot, addresses (fst data) (terms f) = Some slot -> ordinary_update (fst data) out slot) /\
    (exists slot tag t version,
       addresses (fst data) (terms f) = Some slot /\
       table_in (memory (space (fst (fst y)))) slot tag t /\
       map_at T_terms (rows t) version (fst reply) (terms f)) /\
    exists from, locate (fst data) first = Some from /\ body (AtSite from first) events (AtClient out back).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Lt Run Path End Source Index Obj Value Wide.
  exact (coefficient_post_at i init n Ready Ow Fit Earlier Prior prefix data site e rest z dest
    tau own h K k M c f idx arg v 0 Lt Run Path End Source Index ltac:(unfold fits_index;cbn;lia)
    Obj Value Wide).
Qed.

Lemma coefficient_return : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall prefix data site e rest z dest tau own h K k M c f idx arg v,
  let cmd := Invoke 137 [RLoc (terms f);RLoc idx;arg] k in let first := at_host i tau own h cmd K in
  let x := (data,(A.outside false site first,0)) in
  let reply := coefficient_result (actual i) (State M c) f 0 v in
  List.length prefix < n -> runs (initial i init) prefix x ->
  runs x (e::rest) z -> calling (snd z) = Some dest ->
  src own h = State M c -> fetch M idx = Some (V_index 0) ->
  lookup f M = Some (Cell 0 (enc_expression [] 0)) ->
  coefficient_argument M arg v -> NativeKernelObjects.fits_wide v ->
  exists events y suffix out saved,
    let target := (tau, ends k K (fst reply) (snd reply)) in
    let back := response_point (actual i) tau own saved k K (snd reply) 0 in
    e::rest = events ++ suffix /\ runs x events y /\ runs y suffix z /\
    snd y = (A.outside false out back,0) /\ fst (fst y) = save (fst data) out /\
    client_at i back target /\
    (forall slot, addresses (fst data) (terms f) = Some slot -> ordinary_update (fst data) out slot) /\
    exists from, locate (fst data) first = Some from /\ body (AtSite from first) events (AtClient out back).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Lt Run Path End Source Index Obj Value Wide.
  destruct (coefficient_post i init n Ready Ow Fit Earlier Prior prefix data site e rest z dest tau own h K k
    M c f idx arg v Lt Run Path End Source Index Obj Value Wide)
    as (events & y & post & out & saved & Cut & Head & Tail & Back & Save & Seen & Safe & _ & Text).
  exists events,y,post,out,saved.
  split;[exact Cut|]. split;[exact Head|]. split;[exact Tail|]. split;[exact Back|].
  split;[exact Save|]. exact (conj Seen (conj Safe Text)).
Qed.

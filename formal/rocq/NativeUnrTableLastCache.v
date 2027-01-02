From Stdlib Require Import List Arith Bool ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxLogic NativeCxxHeapLogic NativeCxxSemantics NativeCxxMachine NativeCxxPlatform
  NativeKernelProgram NativeKernelLinearState NativeKernelEncoding NativeKernelObjects NativeKernelOrderedTable
  NativeKernelOrderedTableRotate NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers
  NativeUnrPlatforms NativeUnrScope NativeUnrBufferMachine NativeUnrTableMachine
  NativeUnrTableLoan NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableTree NativeUnrTableSites
  NativeUnrTableProjection NativeUnrTableStorage NativeUnrTableRouting
  NativeUnrTableAllocation NativeUnrTableInput NativeUnrTableReceivers NativeUnrTableIterators NativeUnrTableAgreement.
From CppL Require NativeUnrBufferSource NativeUnrLibrary NativeUnrTableLogic.
From CppL Require Import NativeUnrTableAlive NativeUnrTableOwnership NativeUnrTableOrigin.
From CppL Require Import NativeUnrTableCompared NativeUnrTableHeaderFrame NativeUnrTableCopyFrame
  NativeUnrTableStored NativeUnrTableDonors NativeUnrTableCopyReceipt NativeUnrTableAddressPath NativeUnrTableReclamation
  NativeUnrTableRegionUpdate NativeUnrTableSecured.
From CppL Require NativeUnrTableCacheTag NativeUnrTableCache NativeUnrTableCacheRegions NativeKernelLinearValues.
From CppL Require NativeKernelObjectMatch NativeUnrRun NativeUnrMarks NativeUnrSource.
From CppL Require NativeUnrTableCacheOrigin NativeUnrTableBuilder NativeUnrTableStable NativeUnrOpaque NativeCxxOperands NativeUnrBufferAgreement NativeUnrBufferClient.
From CppL Require Import NativeUnrTableRevisit NativeUnrBufferJoin.
From CppL Require Import NativeUnrTableWriteFrame.
From CppL Require Import NativeUnrTableChangedStep NativeUnrTableBufferFrame NativeUnrTableFieldFrame.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation past_to i sigma pi d :=
  (reaches drawing reply event count (stepping i) pi (begun i sigma) d).
Local Abbreviation via i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation runs := (walk point event stepP).
Local Abbreviation body := (walk segment event segment_step).
Local Abbreviation at_host i tau own h cmd K :=
  ((actual i,(tau,H.PRunning cmd K own h)) : B.point).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation field a f := (NativeCxxValue.member (at_cell a) f).
Local Abbreviation store R := (memory (space R)).

Lemma returned_edit : forall r v e t w,
  stepP (r,v) = Some (e,(t,w)) ->
  (forall a, outside_cache a v w /\ text_preserves a v w) \/
  exists s, writes_site v e w s /\ fst t = save (fst r) s /\
    (exists b E waiting ctx st, A.active (fst v) = (b,AtText E waiting ctx st)).
Proof.
  intros * Step. destruct (client_or_member _ _ _ _ _ Step) as [[Off _]|Return];[now left|now right].
Qed.

Definition cache_event i sigma n a r v e t (w : P.point) value :=
  let p := field a F_values_ in
  (NativeUnrTableCacheOrigin.declared_at p v e /\ value = Some (map_value T_values [])) \/
  (exists prefix u node tau own h K addr idx k site fs returned back,
    let start := at_host i tau own h
      (Invoke 137 [RLoc p;RLoc (at_cell addr);RLoc (at_cell idx)] k) K in
    List.length prefix < n /\ runs (initial i sigma) prefix (u,node) /\
    calling node = Some start /\ fst (r : NativeUnrTableRouting.store) = fst u /\ locate (fst u) start = Some site /\
    body (AtSite site start) fs (AtClient returned back) /\
    snd (A.active (fst w)) = AtClient returned back /\
    fst (t : NativeUnrTableRouting.store) = save (fst u) returned /\ value = fetch (response_memory back) p /\
    exists rows, fetch (response_memory back) p = Some (map_value T_values rows)).

Lemma previous_cache : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall pre r v e t w a q,
  let p := field a F_values_ in
  List.length pre < n -> runs (initial i sigma) pre (r,v) ->
  stepP (r,v) = Some (e,(t,w)) -> addresses (fst t) p = Some q ->
  (addresses (fst r) p = Some q /\ leaves_table p (fst r) v e (fst t) w q /\ text_preserves a v w) \/
  exists value, cache_event i sigma n a r v e t w value.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs pre r v e t w a q p Lt Run Step Addr.
  assert (Same : same_place p (field (root p) F_values_) = true).
  { unfold p,same_place. cbn [root NativeCxxValue.member at_cell]. now rewrite Nat.eqb_refl. }
  destruct (NativeUnrTableCacheOrigin.cache_step _ _ _ _ _ _ _ Same Step Addr) as [Start|[Decl _]].
  2: { right. eexists. left. exact (conj Decl eq_refl). }
  assert (Keep : (forall s, writes_site v e w s -> slot s = q -> memory (node_store s) = store (fst r)) ->
    addresses (fst r) p = Some q /\ leaves_table p (fst r) v e (fst t) w q).
  { intro Flat. split;[exact Start|]. split;[right;exists a,F_values_;split;[reflexivity|split;[discriminate|exact Addr]]|].
    intros site Write. destruct (Nat.eq_dec (slot site) q) as [Eq|Other];[right;exact (Flat _ Write Eq)|now left]. }
  destruct (returned_edit _ _ _ _ _ Step) as [Outside|(s & Write & Save & b & E & wait & ctx & st & Text)].
  { left. destruct (Outside a) as [Out Kept]. destruct Keep as [A B].
    - intros s Write <-.
      exact (cache_writes Empty _ _ _ Ready Ow Fit Earlier Inputs pre _ _ _ _ _ _ Lt Run Write Start Out).
    - exact (conj A (conj B Kept)). }
  assert (Unique : forall site, writes_site v e w site -> s = site).
  { destruct Write as (back & After & _). intros site (other & End & _).
    rewrite After in End. now injection End. }
  pose proof (text_origin _ _ _ Ready Ow Fit Earlier _ _ _ (Nat.lt_le_incl _ _ Lt) Run) as Source.
  destruct Write as (back & After & How).
  unfold in_text in Source. rewrite Text in Source,How.
  assert (Receive : exists final, table_step E ctx st = Some (e,final) /\
         receive E wait final = Some (s,back)) by (destruct b;exact How).
  destruct Receive as (final & One & Back).
  assert (End : segment_step (AtText E wait ctx st) = Some (e,AtClient s back)).
  { cbn [segment_step]. rewrite One. unfold deliver. now rewrite Back. }
  destruct Source as (prefix & u & node & site & events & Short & Head & Mem & Call & Found & Course).
  destruct (prior_call (storage_at_launch Empty) _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ Short Head Call)
    as (pi & tau & own & h & K & id & args & k & Caller & Past & Base & Owned & Link).
  rewrite Caller in Call,Found,Course,Base.
  pose proof (include_return _ _ _ _ _ Course End) as Path.
  rewrite <- Mem in Start,Found,Save.
  pose proof (prior_dispatch _ _ _ _ Earlier (Nat.lt_le_incl _ _ Short)) as Before.
  pose proof (proj2 (numbered_run _ _ _ _ _ Head)) as Small.
  assert (Cases : (addresses (fst r) p = Some q /\ leaves_table p (fst r) v e (fst t) w q /\ text_preserves a v w) \/
    exists addr idx next, Invoke id args k =
      Invoke 137 [RLoc p;RLoc (at_cell addr);RLoc (at_cell idx)] next).
  { assert (Effects : text_preserves a v w \/
        exists addr idx next, Invoke id args k =
          Invoke 137 [RLoc p;RLoc (at_cell addr);RLoc (at_cell idx)] next).
    { unfold text_preserves,preserves_map. rewrite Text,After,Caller. cbn [snd client_memory].
      destruct (src own h) as [M c] eqn:Client. destruct (space (fst u)) as [D m] eqn:Heap.
      destruct (mutates (Invoke id args k)) eqn:Mut.
      - exact (write_return i (fst u) tau own h K M c D _ site events E wait ctx st final s back a
          Base Link Mut Found Course Back).
      - left. rewrite (proj2 (read_return_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Base Heap Small Link Mut Found Path)).
        intros rows Get. exact Get. }
    destruct Effects as [Kept|Changed];[|now right].
    assert (Idle : (forall site, writes_site v e w site -> slot site = q -> memory (node_store site) = store (fst r)) ->
        addresses (fst r) p = Some q /\ leaves_table p (fst r) v e (fst t) w q /\ text_preserves a v w).
    { intro Flat. destruct (Keep Flat) as [A B]. exact (conj A (conj B Kept)). }
    destruct (Nat.eq_dec (slot s) q) as [Eq|Other].
    2: { left. apply Idle. intros site' Wrote Slot. rewrite <- (Unique _ Wrote) in Slot. contradiction. }
    pose proof (saved_for Empty _ _ Ready _ _ _ _ _ _ _ _ _ _ _ _ _ Head Call Past Base Before Link
      Found Path Owned) as Effect.
    rewrite <- Eq in Start.
    destruct (proj2 Effect a Start) as [Unchanged|Hit];[|now right].
    left. apply Idle. intros site' Wrote _. rewrite <- (Unique _ Wrote),<- Mem. exact Unchanged. }
  destruct Cases as [Done|(addr & idx & next & Eq)];[now left|].
  injection Eq as Id Args Ret. subst id args k.
  pose proof (Empty _ _ Ready _ _ _ _ _ _ _ _ _ Head Call Past Base Before Owned Link eq_refl) as Typed.
  destruct (src own h) as [M c] eqn:Client. destruct (space (fst u)) as [D m] eqn:Heap.
  destruct (NativeUnrTableCacheRegions.value_receipt i (fst u) tau own h K M c D m a addr idx next
    site _ s back Owned Heap Small Base Typed Link Found Path) as (_ & slot' & tag & tree & rows & _ & _ & _ & _ & Get).
  right. eexists. right.
  exists prefix,u,node,tau,own,h,K,addr,idx,next,site,(events ++ [e]),s,back.
  exact (conj Short (conj Head (conj Call (conj (eq_sym Mem) (conj Found
    (conj Path (conj After (conj Save (conj eq_refl (ex_intro _ rows Get)))))))))).
Qed.

Lemma cache_suffix : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall a q x es z, runs x es z ->
  forall prefix, runs (initial i sigma) prefix x ->
  List.length prefix + List.length es <= n -> addresses (fst (fst z)) (field a F_values_) = Some q ->
  (addresses (fst (fst x)) (field a F_values_) = Some q /\
    passes_table (field a F_values_) q x es /\ protected_suffix a x es) \/
  exists pre r v e t w post value,
    es = pre ++ e :: post /\ runs x pre (r,v) /\
    stepP (r,v) = Some (e,(t,w)) /\ runs (t,w) post z /\
    addresses (fst t) (field a F_values_) = Some q /\
    cache_event i sigma n a r v e t w value /\ passes_table (field a F_values_) q (t,w) post /\
    protected_suffix a (t,w) post.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs a q x es z Run.
  induction Run as [x|[r v] e [t w] fs z Step Tail IH];intros prefix Start Bound End.
  - left. split;[exact End|]. split;intros [|] * Eq;discriminate.
  - cbn [List.length] in Bound.
    destruct (IH _ (one_more _ _ _ _ _ Start Step) ltac:(rewrite length_app;cbn [List.length];lia) End)
      as [[Here Safe]|(pre & u & b & j & out & d & post & value & -> & Before & Rest)].
    2: { right. exists (e::pre),u,b,j,out,d,post,value.
         split;[reflexivity|]. split;[econstructor;eassumption|exact Rest]. }
    destruct (previous_cache Empty _ _ _ Ready Ow Fit Earlier Inputs prefix _ _ _ _ _ a q ltac:(lia)
      Start Step Here) as [[Prev Idle]|[value Event]].
    + assert (All : forall pre y j out post, e::fs = pre ++ j::post -> runs (r,v) pre y ->
          stepP y = Some (j,out) ->
          leaves_table (field a F_values_) (fst (fst y)) (snd y) j (fst (fst out)) (snd out) q /\
          text_preserves a (snd y) (snd out)).
      { intros [|first before] y j out post Eq Walk One.
        - inversion Walk;subst. injection Eq as <- <-. rewrite Step in One. injection One as <-. exact Idle.
        - inversion Walk as [|? f nextPoint tail ? Step0 Steps];subst. rewrite Step in Step0.
          injection Step0 as <- <-. injection Eq as Eq. split.
          + exact (proj1 Safe before y j out post Eq Steps One).
          + exact (proj2 Safe before y j out post Eq Steps One). }
      left. split;[exact Prev|]. split;intros pre y j out post Eq Walk One.
      * exact (proj1 (All _ _ _ _ _ Eq Walk One)).
      * exact (proj2 (All _ _ _ _ _ Eq Walk One)).
    + right. exists [],r,v,e,t,w,fs,value.
      exact (conj eq_refl (conj (Stay _ _ _ _) (conj Step (conj Tail (conj Here (conj Event Safe)))))).
Qed.

Definition latest i sigma es z a value :=
  exists pre r v e t w post q,
    es = pre ++ e :: post /\ runs (initial i sigma) pre (r,v) /\
    stepP (r,v) = Some (e,(t,w)) /\ runs (t,w) post z /\
    addresses (fst t) (field a F_values_) = Some q /\
    cache_event i sigma (List.length es) a r v e t w value /\
    passes_table (field a F_values_) q (t,w) post.

Theorem last_cache : empty_at_launch ->
  forall i sigma, ready i -> owed i -> fit (environment i) ->
  forall es z a q, runs (initial i sigma) es z ->
  earlier i sigma (List.length es) -> receivers_before i sigma (List.length es) ->
  addresses (fst (fst z)) (field a F_values_) = Some q ->
  exists value, latest i sigma es z a value.
Proof.
  intros Empty i sigma Ready Ow Fit es z a q Run Earlier Inputs Addr.
  destruct (cache_suffix Empty _ _ _ Ready Ow Fit Earlier Inputs a q _ _ _ Run []
    (Stay _ _ _ _) (Nat.le_refl _) Addr)
    as [[Bad _]|(pre & r & v & e & t & w & post & value & From)];[discriminate|].
  exists value,pre,r,v,e,t,w,post,q.
  destruct From as (Split & Before & Step & Tail & Found & Event & Safe & _).
  exact (conj Split (conj Before (conj Step (conj Tail (conj Found (conj Event Safe)))))).
Qed.

Lemma history_at_last : forall i sigma es z a s,
  latest i sigma es z a (fetch (memory s) (field a F_values_)) ->
  cache_history i sigma (List.length es) (fst (fst z)) s a.
Proof.
  intros i sigma es z a s (pre & r & v & e & t & w & post & q & -> & Prefix & Step & Tail & Addr & Event & Safe).
  assert (Lt : List.length pre < List.length (pre ++ e :: post)).
  { rewrite length_app. cbn [List.length]. lia. }
  assert (Bound : List.length (pre ++ [e]) + List.length post <= List.length (pre ++ e :: post)).
  { rewrite !length_app. cbn [List.length]. lia. }
  pose proof (one_more _ _ _ _ _ Prefix Step) as Through.
  destruct Event as [[Decl Fetch]|(prefix & u & node & tau & own & h & K & addr & idx & k &
    site & fs & returned & back & Short & Head & Call & Same & Found & Path & Writes & Save & Get & _)].
  - left. split;[|exact Fetch].
    exists (pre ++ [e]),(t,w),post,z.
    split;[exact Bound|]. split;[exact Through|]. split;[exact Tail|]. split;[reflexivity|]. split.
    { right. intros slot Got. cbn [fst] in Got. rewrite Addr in Got. now injection Got as <-. }
    right. destruct v as [[active c notes replies] num].
    destruct Decl as (b & site & E & tau & K & own & h & fs & k & Act & Root & Eq).
    cbn [fst A.active] in Act. subst active.
    exists pre,r,b,site,E,tau,(VObj C_Builder fs),k,K,own,h,c,notes,replies,num,e,
      (i_order T_values),(i_key T_values),(i_value T_values),[].
    split;[exact Lt|]. split;[exact Prefix|]. split;[exact Step|]. split;[exact Fetch|].
    change (a = next (client h)) in Root. rewrite <- Root.
    destruct fs as [|[key val] rest];[repeat split;now right;right;left|].
    destruct val;try (repeat split;now right;right;left).
  - right. exists prefix,u,node,tau,own,h,K,addr,idx,k,site,fs,returned,back,(pre ++ [e]),(t,w),post,z.
    split;[exact Short|]. split;[exact Head|]. split;[exact Call|]. split;[exact Found|]. split;[exact Path|].
    split;[exact Bound|]. split;[exact Through|]. split;[exact Save|]. split;[exact Tail|].
    split;[reflexivity|]. split;[|exact Get].
    right. intros slot Got. rewrite Save in Addr. change (addresses (fst u) (field a F_values_) = Some q) in Addr.
    rewrite Addr in Got. now injection Got as <-.
Qed.

Lemma declared_field_value : forall i r v d e t w a f,
  P.observes i v d -> stepP (r,v) = Some (e,(t,w)) ->
  NativeUnrTableCacheOrigin.declared_at (field a f) v e ->
  exists fs site back, e = BeginCell (VObj C_Builder fs) /\
    snd (A.active (fst w)) = AtClient site back /\
    fetch (response_memory back) (field a f) = field_get f fs.
Proof.
  intros i [R pending] [[active side notes policy] num] d e t w a f View Step
    (b & site & E & tau & K & own & h & fs & k & Act & Root & Eq).
  cbn [fst A.active] in Act. subst active. change (a = next (client h)) in Root. subst a.
  destruct num as [|num].
  2: { destruct (P.pending_tick _ _ _ _ (proj2 View)) as (z & Tick & _). discriminate Tick. }
  destruct View as [Base [Client _]]. cbn [A.client_point] in Client. subst side.
  destruct Base as (_ & _ & _ & [_ Seen] & _).
  assert (Tidy : H.tidy (actual i) own h) by (destruct d;cbn [snd] in Seen;inversion Seen;assumption).
  set (val := VObj C_Builder fs) in *.
  pose proof (proj1 (H.tidy_declared _ _ val _ Tidy)) as Free.
  assert (Skip : prepare (R,pending)
    (A.Point (b,AtClient site (E,(tau,H.PRunning (Begin val k) K own h)))
     (E,(tau,H.PRunning (Begin val k) K own h)) notes policy,0) = Some R)
    by (destruct pending as [[[p j]|] mark];reflexivity).
  unfold stepP in Step. rewrite Skip in Step.
  exists fs. unfold select,calling in Step. cbn [at_table calls_table] in Step.
  unfold P.stepP,A.stepP,loan_step in Step. cbn [A.active at_table calls_table snd] in Step.
  destruct b;injection Step as <- <- <-.
  all: eexists _,_; split;[reflexivity|];split;[reflexivity|];
    change (fetch (memory (src own (NativeUnrBufferClient.declared val h)))
      (field (next (client h)) f) = field_get f fs);
    rewrite NativeUnrBufferClient.declared_view by exact Free;
    unfold fetch;cbn [memory born NativeCxxValue.member root at_cell next view lookup];
    rewrite Nat.eqb_refl;change (match field_get f fs with Some x => Some x | None => None end =
      field_get f fs);
    destruct (field_get f fs);reflexivity.
Qed.

Lemma declared_cache_value : forall i r v d e t w a,
  P.observes i v d -> stepP (r,v) = Some (e,(t,w)) ->
  NativeUnrTableCacheOrigin.declared_at (field a F_values_) v e ->
  exists fs site back, e = BeginCell (VObj C_Builder fs) /\
    snd (A.active (fst w)) = AtClient site back /\
    fetch (response_memory back) (field a F_values_) = field_get F_values_ fs.
Proof. intros. exact (declared_field_value i r v d e t w a F_values_ H H0 H1). Qed.

Lemma cache_after_event : forall i sigma n a r v e t w value d,
  P.observes i v d -> stepP (r,v) = Some (e,(t,w)) ->
  cache_event i sigma n a r v e t w value ->
  (exists fs, NativeUnrTableCacheOrigin.declared_at (field a F_values_) v e /\
     e = BeginCell (VObj C_Builder fs) /\ value = Some (map_value T_values []) /\
     field_get F_values_ fs <> Some (map_value T_values [])) \/
  (exists site back rows, snd (A.active (fst w)) = AtClient site back /\
     value = Some (map_value T_values rows) /\ fetch (response_memory back) (field a F_values_) = value).
Proof.
  intros * View Step [[Decl ->]|(prefix & u & node & tau & own & h & K & addr & idx & k &
    site & fs & returned & back & _ & _ & _ & _ & _ & _ & End & _ & -> & rows & Get)].
  - destruct (declared_cache_value _ _ _ _ _ _ _ _ View Step Decl) as (fs & site & back & Eq & End & Read).
    destruct (field_get F_values_ fs) as [x|] eqn:Field.
    2: { left. exists fs. split;[exact Decl|]. split;[exact Eq|]. split;[reflexivity|]. rewrite Field. discriminate. }
    destruct (NativeCxxOperands.value_same x (map_value T_values [])) eqn:Test.
    + apply NativeCxxOperands.value_same_iff in Test. subst x. right. exists site,back,[].
      exact (conj End (conj eq_refl Read)).
    + left. exists fs. split;[exact Decl|]. split;[exact Eq|]. split;[reflexivity|]. rewrite Field.
      intro Same. injection Same as Same. apply NativeCxxOperands.value_same_iff in Same. congruence.
  - right. exists returned,back,rows. exact (conj End (conj Get eq_refl)).
Qed.

Lemma protected_map_after : forall f T a x es before y e w post, protected_map a f T x es ->
  es = before ++ e :: post -> runs x before y -> stepP y = Some (e,w) ->
  protected_map a f T w post.
Proof.
  intros * Safe Split Before Step pre u ev last tail Parts Walk One.
  eapply (Safe ((before ++ [e]) ++ pre) u ev last tail).
  - rewrite Split,Parts,<- !app_assoc. reflexivity.
  - exact (routed_join _ _ _ _ _ (one_more _ _ _ _ _ Before Step) Walk).
  - exact One.
Qed.

Lemma protected_after : forall a x es before y e w post, protected_suffix a x es ->
  es = before ++ e :: post -> runs x before y -> stepP y = Some (e,w) ->
  protected_suffix a w post.
Proof. exact (protected_map_after F_values_ T_values). Qed.

Definition field_loss f T i sigma rows a x post z :=
  let p := field a f in
  exists pre y e w rest, post = pre ++ e :: rest /\ runs x pre y /\
    changed_step i sigma T rows p y e w /\
    changed_client i sigma (snd y) e (snd w) p T rows /\ runs w rest z /\
    exists b start pi d back,
      let client := A.client_point (fst (snd y)) in
      A.active (fst (snd y)) = (b,AtClient start client) /\
      past_to i sigma pi d /\ B.observes i client d /\
      at_table client = false /\ B.stepP client = Some (e,back) /\
      fetch (client_memory client) p = Some (map_value T rows) /\
      fetch (client_memory back) p <> Some (map_value T rows) /\ protected_map a f T w rest.

Lemma only_field_loss : forall f T i sigma rows a x post z,
  protected_map a f T x post ->
  changed_on i sigma T rows (field a f) x post z ->
  field_loss f T i sigma rows a x post z.
Proof.
  intros * Safe (pre & y & e & w & rest & Split & Before & Change & Client & Run).
  exists pre,y,e,w,rest. split;[exact Split|]. split;[exact Before|].
  split;[exact Change|]. split;[exact Client|]. split;[exact Run|].
  destruct Client as (b & site & back & End & _ & Get & Lost & _ &
    [(b0 & E & wait & ctx & st & final & Text & _)|(b0 & start & pi & d & Here & Past & View & Outside & Move)]).
  - destruct Change as (pi & d & fs & last & s & g & t & _ & _ & Step & _).
    specialize (Safe _ _ _ _ _ Split Before Step). unfold preserves_map in Safe.
    rewrite Text,End in Safe. exfalso. exact (Lost (Safe _ Get)).
  - exists b0,start,pi,d,back.
    destruct Change as (pi' & d' & fs & last & s & g & t & _ & _ & Step & _).
    exact (conj Here (conj Past (conj View (conj Outside (conj Move
      (conj Get (conj Lost (protected_map_after _ _ _ _ _ _ _ _ _ _ Safe Split Before Step)))))))).
Qed.


Definition client_loss := field_loss F_values_ T_values.

Lemma only_client_loss : forall i sigma rows a x post z,
  protected_suffix a x post ->
  changed_on i sigma T_values rows (field a F_values_) x post z ->
  client_loss i sigma rows a x post z.
Proof. exact (only_field_loss F_values_ T_values). Qed.

Definition cache_interference i sigma es z s a :=
  let p := field a F_values_ in
  exists pre r v e t w post q rows,
    es = pre ++ e :: post /\ runs (initial i sigma) pre (r,v) /\
    stepP (r,v) = Some (e,(t,w)) /\ runs (t,w) post z /\
    addresses (fst t) p = Some q /\
    cache_event i sigma (List.length es) a r v e t w (Some (map_value T_values rows)) /\
    passes_table p q (t,w) post /\
    fetch (memory s) p <> Some (map_value T_values rows) /\
    ((exists fs, NativeUnrTableCacheOrigin.declared_at (field a F_values_) v e /\
       e = BeginCell (VObj C_Builder fs) /\ rows = [] /\
       field_get F_values_ fs <> Some (map_value T_values [])) \/
     client_loss i sigma rows a (t,w) post z).

Theorem cache_recovered : empty_at_launch ->
  forall i sigma, ready i -> owed i -> fit (environment i) ->
  forall es z a q s, runs (initial i sigma) es z ->
  earlier i sigma (List.length es) -> receivers_before i sigma (List.length es) ->
  addresses (fst (fst z)) (field a F_values_) = Some q ->
  (forall last, P.observes i (snd z) last -> NativeUnrOpaque.store_of (snd last) = Some s /\
    ~ S.retired a (snd last)) ->
  cache_history i sigma (List.length es) (fst (fst z)) s a \/
  cache_interference i sigma es z s a.
Proof.
  intros Empty i sigma Ready Ow Fit es z a q s Run Earlier Inputs Addr Live.
  destruct (cache_suffix Empty _ _ _ Ready Ow Fit Earlier Inputs a q _ _ _ Run []
    (Stay _ _ _ _) (Nat.le_refl _) Addr)
    as [[Bad _]|(pre & r & v & e & t & w & post & value & Split & Prefix & Step & Tail &
      Found & Event & Safe & Protected)];[discriminate|].
  assert (Last : latest i sigma es z a value).
  { exists pre,r,v,e,t,w,post,q.
    exact (conj Split (conj Prefix (conj Step (conj Tail (conj Found (conj Event Safe)))))). }
  assert (Len : List.length pre < List.length es) by (rewrite Split,length_app;cbn [List.length];lia).
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Prefix [] (reply_at (actual i)) (begun i sigma)
    (Stay _ _ _ _) ltac:(cbn [List.length];lia) (Reached _ _ _ _ _ _ _)
    (P.first _ _ _ Ow Fit)) as (pi & d & Past & View & _).
  assert (Cases : exists rows, value = Some (map_value T_values rows) /\
      ((exists fs, NativeUnrTableCacheOrigin.declared_at (field a F_values_) v e /\
       e = BeginCell (VObj C_Builder fs) /\ rows = [] /\
          field_get F_values_ fs <> Some (map_value T_values [])) \/
       (exists site back, snd (A.active (fst w)) = AtClient site back /\
          fetch (response_memory back) (field a F_values_) = value))).
  { destruct (cache_after_event _ _ _ _ _ _ _ _ _ _ _ View Step Event)
      as [(fs & Start & Decl & Eq & Bad)|(site & back & rows & End & Eq & Get)].
    - exists []. split;[exact Eq|]. left. exists fs. exact (conj Start (conj Decl (conj eq_refl Bad))).
    - exists rows. split;[exact Eq|]. right. now exists site,back. }
  destruct Cases as (rows & -> & Cases).
  destruct (S.current_map T_values rows s (field a F_values_) eq_refl) as [[g Map]|Lost].
  { left. apply history_at_last. rewrite (map_fetch _ _ _ _ _ Map). exact Last. }
  right. exists pre,r,v,e,t,w,post,q,rows.
  split;[exact Split|]. split;[exact Prefix|]. split;[exact Step|]. split;[exact Tail|].
  split;[exact Found|]. split;[exact Event|]. split;[exact Safe|]. split;[exact Lost|].
  destruct Cases as [Bad|(site & back & End & Get)];[now left|].
  right. apply (only_client_loss _ _ _ _ _ _ _ Protected).
  exact (response_change Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ site back (field a F_values_) T_values rows s
    (one_more _ _ _ _ _ Prefix Step) Tail
    ltac:(rewrite Split,!length_app;cbn [List.length];lia) End eq_refl Get Live Lost).
Qed.

Lemma routed_clocks : forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n ->
  forall x es z, runs x es z ->
  forall pre, runs (initial i sigma) pre x -> List.length pre + List.length es <= n ->
  clock x <= clock z.
Proof.
  intros * Ready Ow Fit Earlier x es z Run pre Prefix Bound.
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Prefix [] (reply_at (actual i)) (begun i sigma)
    (Stay _ _ _ _) ltac:(cbn [List.length];lia) (Reached _ _ _ _ _ _ _)
    (P.first _ _ _ Ow Fit)) as (pi & d & Past & View & _).
  destruct (NativeUnrTableCacheOrigin.source_interval _ _ _ Ready Earlier _ _ _ Run _ _ _ Prefix Bound Past View)
    as (theta & events & last & Seen & Path & Final).
  unfold clock. rewrite <- (P.on_time _ _ _ View),<- (P.on_time _ _ _ Final).
  exact (proj1 (continued _ _ _ _ _ _ _ Ready Seen Path)).
Qed.

Lemma routed_order : forall x es y fs z, runs x es y -> runs x fs z ->
  y = z \/
  (exists a v rest, stepP y = Some (a,v) /\ runs v rest z /\ fs = es ++ a :: rest) \/
  (exists a v rest, stepP z = Some (a,v) /\ runs v rest y /\ es = fs ++ a :: rest).
Proof.
  intros x es y fs z Left. revert fs z.
  induction Left as [x|x a u es y One Tail IH];intros fs z Right;inversion Right;subst.
  - now left.
  - right. left. do 3 eexists. split;[eassumption|]. split;[eassumption|reflexivity].
  - right. right. exists a,u,es. exact (conj One (conj Tail eq_refl)).
  - match goal with H : stepP _ = _ |- _ => rewrite One in H; injection H as <- <- end.
    destruct (IH _ _ ltac:(eassumption)) as [Same|[(j & v & rest & Head & Run & ->)|
      (j & v & rest & Head & Run & ->)]].
    + now left.
    + right. left. exists j,v,rest. exact (conj Head (conj Run eq_refl)).
    + right. right. exists j,v,rest. exact (conj Head (conj Run eq_refl)).
Qed.

(* Two steps that advance the same clock on one deterministic run
   must be the same step, even with silent transitions in between. *)
Lemma same_advancing_step : forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> forall es x fs y,
  runs (initial i sigma) es x -> runs (initial i sigma) fs y ->
  List.length es <= n -> List.length fs <= n ->
  forall e u f v, stepP x = Some (e,u) -> stepP y = Some (f,v) ->
  clock x = clock y -> clock x < clock u -> clock y < clock v -> x = y /\ e = f.
Proof.
  intros i sigma n Ready Ow Fit Earlier es x fs y First Other Short Bound e u f v Step Next Eq Up More.
  destruct (routed_order _ _ _ _ _ First Other) as [->|[(j & t & rest & Head & Path & ->)|
    (j & t & rest & Head & Path & ->)]].
  - rewrite Next in Step. injection Step as -> _. now split.
  - rewrite Step in Head. injection Head as <- <-.
    pose proof (routed_clocks _ _ _ Ready Ow Fit Earlier _ _ _ Path _
      (one_more _ _ _ _ _ First Step) ltac:(rewrite !length_app in *;cbn [List.length] in *;lia)). lia.
  - rewrite Next in Head. injection Head as <- <-.
    pose proof (routed_clocks _ _ _ Ready Ow Fit Earlier _ _ _ Path _
      (one_more _ _ _ _ _ Other Next) ltac:(rewrite !length_app in *;cbn [List.length] in *;lia)). lia.
Qed.

Lemma declaration_clock : forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> forall es r v e t w a,
  runs (initial i sigma) es (r,v) -> List.length es < n ->
  stepP (r,v) = Some (e,(t,w)) ->
  NativeUnrTableCacheOrigin.declared_at (field a F_values_) v e ->
  clock (r,v) = a /\ a < clock (t,w).
Proof.
  intros * Ready Ow Fit Earlier es r v e t w a Prefix Len Step Decl.
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Prefix [] (reply_at (actual i)) (begun i sigma)
    (Stay _ _ _ _) ltac:(cbn [List.length];lia) (Reached _ _ _ _ _ _ _)
    (P.first _ _ _ Ow Fit)) as (pi & d & Past & View & _).
  split.
  - destruct (NativeUnrTableCacheOrigin.declaration_view _ _ _ _ _ View Decl)
      as (tau & K & own & h & fs & k & Root & -> & _).
    unfold clock. rewrite <- (P.on_time _ _ _ View). exact (eq_sym Root).
  - destruct r as [R old],v as [[active c sent policy] m].
    destruct Decl as (b & site & E & tau & K & own & h & fs & k & Active & Root & _).
    cbn [fst A.active] in Active. subst active. change (a = next (client h)) in Root. rewrite Root.
    exact (declaration_time _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Step).
Qed.

Definition builder_lifetime i sigma es z s a :=
  exists pre R old b site c notes policy m E tau pc pl q first count k K own h e t w post
    r b' site' u' tau' cmd K' own' h',
    let val := NativeUnrTableBuilder.empty_builder pc pl q first count in
    let x := ((R,old),(A.Point (b,AtClient site (E,(tau,H.PRunning (Begin val k) K own h))) c notes policy,m)) in
    let p := at_host i tau' own' h' cmd K' in
    es = pre ++ e :: post /\ runs (initial i sigma) pre x /\
    stepP x = Some (e,(t,w)) /\ runs (t,w) post z /\
    z = (r,(A.Point (b',AtClient site' p) p [] u',0)) /\
    s = src own' h' /\ a = next (client h) /\ In a (map fst (memory s)).

Lemma builder_field : forall i sigma es z s a,
  ready i -> owed i -> fit (environment i) -> earlier i sigma (List.length es) ->
  builder_lifetime i sigma es z s a ->
  (exists base, addresses (fst (fst z)) (field a F_divisions_) = Some base /\
   addresses (fst (fst z)) (field a F_variables_) = Some (S base) /\
   addresses (fst (fst z)) (field a F_values_) = Some (S (S base)) /\
   addresses (fst (fst z)) (field a F_ranges_) = Some (S (S (S base)))) /\
  (forall last, P.observes i (snd z) last -> NativeUnrOpaque.store_of (snd last) = Some s /\
    ~ S.retired a (snd last)) /\
  (forall prefix u node j y fs, runs (initial i sigma) prefix (u,node) ->
    List.length prefix < List.length es -> stepP (u,node) = Some (j,y) ->
    NativeUnrTableCacheOrigin.declared_at (field a F_values_) node j ->
    j = BeginCell (VObj C_Builder fs) -> field_get F_values_ fs = Some (map_value T_values [])).
Proof.
  intros * Ready Ow Fit Earlier (pre & R & old & b & site & c & notes & policy & m & E & tau &
    pc & pl & q & first & amount & k & K & own & h & e & t & w & post &
    r & b' & site' & u' & tau' & cmd & K' & own' & h' & Split & Prefix & Step & Tail & -> & -> & -> & Live).
  assert (Len : List.length pre + S (List.length post) <= List.length es)
    by (rewrite Split,length_app;reflexivity).
  split.
  - exists (next (space R)).
    exact (receiver_fields _ _ _ Ready Ow Fit Earlier pre R old b site c notes policy m E tau
      pc pl q first amount k K own h e t w post r b' site' u' tau' cmd K' own' h' Len Prefix Step Tail Live).
  - split.
    + intros last End. pose proof (running_source i tau' own' h' cmd K' last (proj1 End)) as Eq.
      subst last. split;[reflexivity|]. intros [_ Gone]. exact (Gone Live).
    + intros prefix u node j [t' w'] fs Run Short One Decl Eq.
      pose proof (proj1 (begin_committed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Step)) as Started.
      assert (Is : NativeUnrTableCacheOrigin.declared_at (field (next (client h)) F_values_)
        (A.Point (b,AtClient site (E,(tau,H.PRunning
          (Begin (NativeUnrTableBuilder.empty_builder pc pl q first amount) k) K own h))) c notes policy,m) e).
      { exists b,site,E,tau,K,own,h. unfold NativeUnrTableBuilder.empty_builder,enc_builder in Started.
        eexists _,k. exact (conj eq_refl (conj eq_refl Started)). }
      destruct (declaration_clock _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ Prefix ltac:(lia) Step Is)
        as [Start Up].
      destruct (declaration_clock _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ Run Short One Decl) as [At More].
      pose proof (proj2 (same_advancing_step _ _ _ Ready Ow Fit Earlier _ _ _ _ Prefix Run
        ltac:(lia) ltac:(lia) _ _ _ _ Step One (eq_trans Start (eq_sym At))
        (Nat.le_lt_trans _ _ _ (Nat.eq_le_incl _ _ Start) Up)
        (Nat.le_lt_trans _ _ _ (Nat.eq_le_incl _ _ At) More))) as Same.
      rewrite Eq,Started in Same. injection Same as <-. reflexivity.
Qed.

(* At an actual empty Builder declaration, a disagreement must come
   from a source write on the suffix retaining the physical slot. *)
Definition cache_write i sigma es z s a :=
  let p := field a F_values_ in
  exists pre r v e t w post q rows,
    es = pre ++ e :: post /\ runs (initial i sigma) pre (r,v) /\
    stepP (r,v) = Some (e,(t,w)) /\ runs (t,w) post z /\
    addresses (fst t) p = Some q /\
    cache_event i sigma (List.length es) a r v e t w (Some (map_value T_values rows)) /\
    passes_table p q (t,w) post /\
    fetch (memory s) p <> Some (map_value T_values rows) /\
    client_loss i sigma rows a (t,w) post z /\
    exists before y ev out rest b start,
      let client := A.client_point (fst (snd y)) in
      post = before ++ ev :: rest /\ runs (t,w) before y /\ stepP y = Some (ev,out) /\
      runs out rest z /\ A.active (fst (snd y)) = (b,AtClient start client) /\
      H.outside join (snd (snd client)) = true /\ direct_change i sigma client p T_values rows ev.

Theorem cache_at_builder : empty_at_launch ->
  forall i sigma, ready i -> owed i -> fit (environment i) ->
  forall es z s a, runs (initial i sigma) es z ->
  earlier i sigma (List.length es) -> receivers_before i sigma (List.length es) ->
  builder_lifetime i sigma es z s a ->
  cache_history i sigma (List.length es) (fst (fst z)) s a \/
  cache_write i sigma es z s a.
Proof.
  intros Empty i sigma Ready Ow Fit es z s a Run Earlier Inputs Builder.
  destruct (builder_field _ _ _ _ _ _ Ready Ow Fit Earlier Builder)
    as [(base & _ & _ & Addr & _) [Live Init]].
  destruct (cache_recovered Empty _ _ Ready Ow Fit _ _ _ _ _ Run Earlier Inputs Addr Live)
    as [Done|(pre & r & v & e & t & w & post & q & rows & Split & Prefix & Step &
      Tail & Found & Event & Safe & Lost & [(fs & Decl & Eq & _ & Bad)|Changed])].
  - now left.
  - exfalso. apply Bad. exact (Init _ _ _ _ _ _ Prefix
      ltac:(rewrite Split,length_app;cbn [List.length];lia) Step Decl Eq).
  - right. exists pre,r,v,e,t,w,post,q,rows.
    split;[exact Split|]. split;[exact Prefix|]. split;[exact Step|]. split;[exact Tail|].
    split;[exact Found|]. split;[exact Event|]. split;[exact Safe|]. split;[exact Lost|].
    split;[exact Changed|].
    destruct Changed as (before & y & j & out & rest & Parts & Walk & Change & Client & RunOut &
      b & start & pi & d & back & Here & _).
    exists before,y,j,out,rest,b,start.
    split;[exact Parts|]. split;[exact Walk|]. split.
    + destruct Change as (? & ? & ? & ? & ? & ? & ? & _ & _ & One & _). exact One.
    + split;[exact RunOut|]. split;[exact Here|].
      pose proof (routed_join _ _ _ _ _ (one_more _ _ _ _ _ Prefix Step) Walk) as Head.
      exact (client_assignment i sigma (List.length es) Ready Ow Fit Earlier
        ((pre ++ [e]) ++ before) y j out a F_values_ T_values rows
        ltac:(rewrite Split,Parts;repeat rewrite length_app;cbn [List.length];rewrite length_app;lia)
        Head Change Client b start Here).
Qed.

(* The remaining comparison is on the client heap.  The routed run
   supplies the actual last installation or emplace and the interval
   protecting its physical table. *)
Definition cache_contents i sigma n R s a :=
  cache_history i sigma n R s a \/
  (exists es z q, runs (initial i sigma) es z /\ List.length es = n /\
    fst (fst z) = R /\ addresses R (field a F_values_) = Some q /\
    ((forall value, latest i sigma es z a value -> fetch (memory s) (field a F_values_) = value) \/
     ((forall last, P.observes i (snd z) last -> NativeUnrOpaque.store_of (snd last) = Some s /\
        ~ S.retired a (snd last)) /\ ~ cache_interference i sigma es z s a))) \/
  exists es z, runs (initial i sigma) es z /\ List.length es = n /\ fst (fst z) = R /\
    builder_lifetime i sigma es z s a /\ ~ cache_write i sigma es z s a.

Theorem cache_from_contents : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall R s a, cache_contents i sigma n R s a -> cache_history i sigma n R s a.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs R s a [Done|[(es & z & q & Run & <- & <- & Addr & [Agree|[Live Clean]])|
     (es & z & Run & <- & <- & Builder & Clean)]].
  - exact Done.
  - destruct (last_cache Empty _ _ Ready Ow Fit _ _ _ _ Run Earlier Inputs Addr) as [value Last].
    apply history_at_last. rewrite (Agree _ Last). exact Last.
  - destruct (cache_recovered Empty _ _ Ready Ow Fit _ _ _ _ _ Run Earlier Inputs Addr Live)
      as [History|Change];[exact History|contradiction].
  - destruct (cache_at_builder Empty _ _ Ready Ow Fit _ _ _ _ Run Earlier Inputs Builder)
      as [History|Change];[exact History|contradiction].
Qed.

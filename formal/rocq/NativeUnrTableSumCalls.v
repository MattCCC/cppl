From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelOrderedTable
  NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeUnrTarget
  NativeUnrLibrary NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers
  NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored NativeUnrTableMachine
  NativeUnrTableProjection NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableLoan
  NativeUnrTableSites NativeUnrTableSearch NativeUnrTableAgreement NativeUnrTableLogic NativeUnrTableTree
  NativeUnrTableSubtractCalls NativeUnrTableSubtractBridge NativeUnrTableSubtractDispatch NativeUnrTableRangeSteps
  NativeUnrTableCoefficients NativeKernelCertificate NativeArithmeticCertificate Certificate
  NativeUnrTableStorage NativeUnrTableRouting.
From CppL Require NativeUnrTableCallbacks NativeUnrBufferSource NativeUnrTableSubtractLoop NativeCxxLogic.
From CppL Require Import NativeUnrTableReceivers NativeUnrTableOwnership NativeUnrTableOrigin
  NativeUnrTableInput NativeUnrTableBufferFrame NativeUnrTableChangedStep NativeUnrTableRegionUpdate NativeUnrTableAddressPath
  NativeUnrTableAlive NativeUnrTableClientPath NativeUnrTableSubtractReference NativeUnrTableLastCache NativeUnrTableBuilderFrame NativeUnrTableSumRequest
  NativeUnrTableRowAccess NativeUnrTableCombination NativeUnrTableRequests NativeUnrTableCopiedRows NativeUnrTableAllocation NativeUnrTableRecorded NativeUnrTableSecured NativeUnrTableRevisit.
From CppL Require NativeUnrTableCacheTag NativeUnrTableLoanGuard NativeUnrBufferEndpoint
  NativeUnrTableInsert NativeUnrTableBuilder NativeUnrTableArguments NativeUnrTableStable NativeUnrOpaque NativeUnrBufferAgreement.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,H.PRunning cmd K own h)) : B.point).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation runs := (walk point event stepP).
Local Abbreviation host_walk := (walk B.point event non_table_step).

(* Natural-order searches use the same insertion rank regardless of
   node addresses. The platform sees the same allocation at the same clock. *)
Lemma term_result : forall E c p g t keys v f t' keys' g' b r requests
    u names j u' names' h d result events,
  indexed t keys -> indexed u names -> rows t = rows u ->
  term_change E c p g t keys v false f t' keys' g' b r requests ->
  term_change E c p g u names v false j u' names' h d result events ->
  f = j /\ rows t' = rows u' /\ g' = h /\ r = result /\ requests = events.
Proof.
  intros * Left Right Same First Second.
  assert (Position : forall i there k present, stands keys v i there -> stands names v k present ->
    i = k /\ there = present).
  { intros * One Two.
    pose proof (position_stands _ _ _ _ _ 0 Left One) as A.
    pose proof (position_stands _ _ _ _ _ 0 Right Two) as B.
    rewrite Same,B in A.
    pose proof (f_equal (fun f : prog (nat * bool) => f (fun w => Write (snd w) (at_cell (fst w)) VUnit Cleaned)) A) as Eq.
    cbn [done fst snd Nat.add] in Eq. injection Eq as <- <-. now split. }
  inversion First;subst; inversion Second;subst;
    match goal with
    | H1 : stands _ _ _ _, H2 : stands _ _ _ _ |- _ =>
      destruct (Position _ _ _ _ H1 H2) as [Rank Found];try discriminate Found;subst
    end.
  all: repeat split;congruence.
Qed.

Lemma subscript_table : forall R M c D p q k, linked R M c D (Invoke 138 [RLoc p;RLoc q] k) ->
  exists slot tag t keys g, addresses R p = Some slot /\ table_in D slot tag t /\
    keyed_by t keys /\ map_at T_terms (rows t) g (State M c) p.
Proof.
  intros * Link. remember (Invoke 138 [RLoc p;RLoc q] k) as cmd eqn:Shape.
  destruct Link as
    [T rs g l id t slot tag cont Addr Id
    |T rs g l id t slot tag cont x index Addr Id
    | | |T slot tag t keys g l j ix id args raw x cont Addr Order Key Tabled Keys Map Object Got Fit Args Coerce
    | | | | |slot tag t keys g seq a env j scale kind cur ret v y acc l scope cont Addr Tabled Keys Map
    |slot tag t keys g seq a env donor kind cur ret v y l j cont Addr Tabled Keys Map];
    try discriminate Shape.
  - destruct Args;discriminate Shape.
  - injection Shape as <- <- <-. exists slot,tag,t,keys,g. exact (conj Addr (conj Tabled (conj Keys Map))).
  - injection Shape as <- <- <-. exists slot,tag,t,keys,g. exact (conj Addr (conj Tabled (conj Keys Map))).
Qed.

Lemma same_map : forall t u g h s p,
  map_at T_terms (rows t) g s p -> map_at T_terms (rows u) h s p ->
  g = h /\ rows t = rows u.
Proof.
  intros * (v & Left & _ & One) (w & Right & _ & Two).
  rewrite Left in Right. injection Right as <- <-. rewrite One in Two. injection Two as Eq. now split.
Qed.

Local Abbreviation body := (walk segment event segment_step).
Local Abbreviation clocked := NativeUnrTableCallbacks.at_clock.

Lemma term_return : forall i R tau own h K M c D m p q ix k site es returned back
    t keys g saved N f r tree next_keys gen physical reqs,
  let cmd := Invoke 138 [RLoc p;RLoc q] k in
  let y := at_host i tau own h cmd K in
  space R = State D m -> NativeCxxLogic.below m D ->
  B.observes i y (tau,Running cmd K (State M c)) -> linked R M c D cmd ->
  locate R y = Some site -> body (AtSite site y) es (AtClient returned back) ->
  indexed t keys -> map_at T_terms (rows t) g (State M c) p -> own_object p ->
  fetch M q = Some (V_index ix) -> fits_index ix ->
  term_saved own h saved M N p g gen tree ->
  term_change (actual i) c p g t keys ix false f tree next_keys gen physical r reqs ->
  receiver returned = p /\ back = response_point (actual i) tau own (clocked saved f) k K r 0 /\
  requests es = reqs /\ response_memory back = N.
Proof.
  intros * Mem Small View Link Found Run Index Map Object Read Fit Store Plan.
  destruct (subscript_table _ _ _ _ _ _ _ Link) as (slot & tag & u & names & stamp & Addr & Stored & Keys & Mapped).
  destruct (same_map _ _ _ _ _ _ Map Mapped) as [<- Same].
  assert (Client : B.client_at i y (tau,Running cmd K (State M c))).
  { destruct View as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  pose proof (located_at R (actual i) tau own h 138 [RLoc p;RLoc q] k K
    p slot site eq_refl Addr Found) as Site. rewrite Site,Mem in Run.
  destruct (term_segment i tau (local_store site) tau own h k K M c D m (calls R) (claims R)
    slot tag u names g p q ix false (conj eq_refl (conj eq_refl (conj Stored (conj Keys Small))))
    Mapped Object Read Fit ltac:(discriminate) Client)
    as (full & b & fs & steps & out & M' & j & result & after & ks & g' &
      Raw & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Back & _ & _ & Saved & Change).
  destruct (one_receipt _ _ _ Run eq_refl _ _ Raw eq_refl) as [-> Eq].
  injection Eq as -> ->.
  destruct (term_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Index (proj1 Keys) Same Plan Change) as [<- [Rows [<- [<- Cost]]]].
  split;[reflexivity|]. split;[|split;[exact (eq_sym Cost)|]].
  assert (Match : saved = out).
  { unfold term_saved,row_saved in Store,Saved. rewrite Rows in Store.
    destruct (Nat.eqb gen g);destruct Store as [One _], Saved as [Two _];congruence. }
  - now subst out.
  - assert (Equal : N = M').
    { unfold term_saved,row_saved in Store,Saved. rewrite Rows in Store.
      destruct (Nat.eqb gen g);destruct Store as [_ One], Saved as [_ Two];congruence. }
    rewrite Equal. destruct Back as [[_ See] _]. destruct r;inversion See;reflexivity.
Qed.

Theorem routed_subscript : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre u v e es z dest tau own h K p q ix k t keys g saved N f r tree next_keys gen physical reqs,
  let cmd := Invoke 138 [RLoc p;RLoc q] k in
  let y := at_host i tau own h cmd K in
  let start := src own h in
  let back := response_point (actual i) tau own (clocked saved f) k K r 0 in
  List.length pre < n -> runs (initial i init) pre (u,v) -> calling v = Some y ->
  runs (u,v) (e::es) z -> calling (snd z) = Some dest ->
  indexed t keys -> map_at T_terms (rows t) g start p -> own_object p ->
  fetch (memory start) q = Some (V_index ix) -> fits_index ix ->
  term_saved own h saved (memory start) N p g gen tree ->
  term_change (actual i) (next start) p g t keys ix false f tree next_keys gen physical r reqs ->
  exists fs x post returned,
    e::es = fs ++ post /\ runs (u,v) fs x /\ runs x post z /\
    receiver returned = p /\ snd x = (A.outside (delivered true (AtClient returned back)) returned back,0) /\
    fst (fst x) = save (fst u) returned /\ requests fs = reqs /\ response_memory back = N /\
    exists site, locate (fst u) y = Some site /\ body (AtSite site y) fs (AtClient returned back).
Proof.
  intros * Ready Ow Bound Earlier Prior. intros * Lt Run Call Path End Index Map Object Read Fit Store Plan.
  pose proof NativeUnrTableCacheTag.launched_cache as Empty.
  destruct (prior_link (storage_at_launch Empty) _ _ _ Ready Ow Bound Earlier Prior
    pre u v tau own h K 138 [RLoc p;RLoc q] k Lt Run Call) as (pi & Past & View & Owned & Link).
  destruct (member_until _ _ _ _ _ _ Path Call End)
    as (s & fs & x & post & out & last & num & Found & Cut & Head & Tail & Text & At & Saved & _ & Time).
  specialize (Time (sub_immediate y eq_refl)). subst num.
  pose proof (proj2 (numbered_run _ _ _ _ _ Run)) as Small.
  unfold start in *. destruct (src own h) as [M c] eqn:Source.
  destruct (space (fst u)) as [D m] eqn:Space.
  destruct (term_return i (fst u) tau own h K M c D m p q ix k s fs out last
    t keys g saved N f r tree next_keys gen physical reqs
    Space Small View Link Found Text Index Map Object Read Fit Store Plan) as [Receiver [Eq [Charges Memory]]].
  subst last. exists fs,x,post,out.
  split;[exact Cut|]. split;[exact Head|]. split;[exact Tail|]. split;[exact Receiver|].
  split;[exact At|]. split;[exact Saved|]. split;[exact Charges|]. split;[exact Memory|].
  exists s. now split.
Qed.

Lemma live_terms : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n ->
  forall pre x post z returned p a b site u tau own h cmd K val slot,
  let y := at_host i tau own h cmd K in
  runs (initial i init) pre x -> runs x post z -> List.length pre + List.length post <= n ->
  snd x = (A.outside false returned p,0) -> host_walk p post y ->
  snd z = (A.Point (b,AtClient site y) y [] u,0) ->
  a < clock x ->
  fetch (memory (src own h)) (at_cell a) = Some val ->
  passes_table (at_cell a) slot x post.
Proof.
  intros * Ready Ow Fit Earlier. intros * Start Tail Len At Steps End Old Read.
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Start [] (reply_at (actual i)) (begun i init)
    (Stay _ _ _ _) ltac:(cbn [List.length];lia) (Reached _ _ _ _ _ _ _)
    (P.first _ _ _ Ow Fit)) as (pi & d & Past & View & _).
  unfold clock in Old. rewrite <- (P.on_time _ _ _ View) in Old.
  refine (standalone_frame _ _ _ Ready Ow Fit Earlier _ _ _ Tail _ _ _ a slot _ _ _ Start Len
    Past View Old _ At Steps).
  intros target See. rewrite End in See.
  rewrite (running_source i tau own h cmd K target (proj1 See)).
  intros [_ Gone]. apply Gone. unfold fetch in Read. cbn [root at_cell] in Read.
  destruct (lookup a (memory (src own h))) as [c|] eqn:Found;[|discriminate].
  exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Found)).
Qed.

Lemma unchanged_field : forall p es q l, host_walk p es q ->
  existsb (NativeUnrTableBuilder.affects l) (effects es) = false ->
  forall x site z, snd x = (A.outside false site p,0) -> runs x es z ->
  passes_table (at_cell (root l)) 0 x es -> existsb (NativeUnrTableBuilder.affects l) es = false.
Proof.
  intros * Walk. induction Walk as [p|p e y fs q One More IH];intros None x site z At Path Frame.
  - reflexivity.
  - destruct x as [r v]. cbn [snd] in At. subst v.
    inversion Path as [|? j [t w] ? ? Step Rest];subst.
    pose proof (unarmed_step _ _ _ _ _ _ _ One Step) as Eq. subst w.
    pose proof (proj1 (Frame [] _ _ _ _ eq_refl (Stay _ _ _ _) Step)) as Left.
    destruct Left as [Spare|(k & f & Bad & _)];[|discriminate Bad].
    assert (Kept : NativeUnrTableBuilder.affects l e = false /\
      existsb (NativeUnrTableBuilder.affects l) (effects fs) = false).
    { destruct e;try (apply orb_false_iff in None;exact None);split;try reflexivity;try exact None.
      apply Nat.eqb_neq. exact Spare. }
    cbn [existsb]. rewrite (proj1 Kept).
    refine (IH (proj2 Kept) (t,(A.outside false site y,0)) site _ eq_refl Rest _).
    intros prefix u j w suffix Cut Lead Tick.
    apply (Frame (e :: prefix) u j w suffix);[now rewrite Cut|econstructor;eassumption|assumption].
Qed.

Lemma unchanged_gap : forall p es q, host_walk p es q -> effects es = [] ->
  forall x site z a, snd x = (A.outside false site p,0) -> runs x es z ->
  passes_table (at_cell a) 0 x es -> existsb (NativeUnrTableBuilder.affects (at_cell a)) es = false.
Proof. intros * Walk Free x site z a. apply (unchanged_field _ _ _ (at_cell a) Walk). now rewrite Free. Qed.

Lemma paid_split : forall gap, Forall NativeUnrTableLoanGuard.passive gap ->
  forall events suffix l value d v rest, effects events = [ChangeCell false l value] ->
  events ++ suffix = gap ++ ChangeCell false d v :: rest ->
  exists tail, events = gap ++ ChangeCell false d v :: tail /\ effects tail = [] /\ rest = tail ++ suffix.
Proof.
  intros gap Idle. induction Idle as [|j gap Quiet More IH];intros [|e events] suffix l value d v rest Only Parts;
    try discriminate Only;cbn [app] in Parts.
  - injection Parts as Eq Cut. subst e.
    change (ChangeCell false d v :: effects events = [ChangeCell false l value]) in Only.
    exists events. split;[reflexivity|]. injection Only as _ _ Eq. now split.
  - injection Parts as Eq Cut. subst j. destruct (IH events suffix l value d v rest) as (tail & Eq & Kept).
    + destruct e;try contradiction;exact Only.
    + exact Cut.
    + exists tail. split;[cbn [app];now rewrite Eq|exact Kept].
Qed.

Lemma drop_walk : forall (X : Type) (tick : X -> option (event * X)) x es y,
  walk X event tick x es y ->
  forall fs z, walk X event tick x (es ++ fs) z -> walk X event tick y fs z.
Proof.
  intros * Run. induction Run as [x|x e y es t Step Rest IH];intros fs z Path.
  - exact Path.
  - inversion Path as [|? j mid ? ? One Tail];subst.
    rewrite Step in One. injection One as <-. exact (IH _ _ Tail).
Qed.

Lemma settled_projection : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre x events y suffix z dest returned q p l value b site u tau own h cmd K rs,
  let mid := at_host i tau own h cmd K in
  runs (initial i init) pre x -> runs x events y -> runs y suffix z ->
  List.length pre + List.length events <= n ->
  snd x = (A.outside true returned q,0) -> receiver returned = p -> outside_vector p -> root p < clock x ->
  host_walk q events mid -> effects events = [ChangeCell false l value] ->
  snd y = (A.Point (b,AtClient site mid) mid [] u,0) ->
  host_walk mid suffix dest -> calling (snd z) = Some dest ->
  fetch (memory (src own h)) p = Some (map_value T_terms rs) ->
  b = false /\ indexed_history i init n (fst (fst y)) (src own h) p T_terms rs.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Start Run Tail Len At P Kind Old Head Only Mid Next Call Fetch.
  pose proof (routed_join _ _ _ _ _ Run Tail) as Whole.
  pose proof (NativeUnrTableArguments.walks_together _ _ _ Head _ _ Next) as Steps.
  pose proof (proj1 (client_gap _ _ _ Steps _ _ _ _ At Whole)) as Quiet.
  pose proof (proj1 (client_gap _ _ _ Head _ _ _ _ At Run)) as Early.
  destruct x as [r choice]. cbn [snd] in At. subst choice.
  destruct (payment_in_run _ _ _ Ready Ow Fit Earlier Prior pre r returned q (events ++ suffix)
    z dest ltac:(lia) Start Whole Quiet Call)
    as (gap & t & rho & held & mem & J & k & g & j & v & w & rest & Parts & Prefix & Idle & Step & After & _).
  destruct (paid_split gap Idle _ _ _ _ _ _ _ Only Parts) as (es & Eq & Free & _).
  set (d := referenced_term (receiver returned) g j) in *.
  pose proof (one_more _ _ _ _ _ Prefix Step) as ToWrite.
  replace events with ((gap ++ [ChangeCell false d v]) ++ es) in Run,Early,Len
    by (rewrite <- app_assoc;exact (eq_sym Eq)).
  pose proof (drop_walk _ _ _ _ _ ToWrite _ _ Run) as Rest.
  pose proof (before_suffix _ _ _ _ ToWrite Early) as Pure.
  destruct (disarmed_write i _ _ _ _ _ _ _ _ _ _ Step) as (out & after & Place & Same).
  destruct (unarmed_prefix _ _ _ Rest _ _ Place Pure) as (last & Walk & Finish).
  rewrite Mid in Finish. injection Finish as -> _ EqMid. subst last.
  split;[reflexivity|]. split;[exact Fetch|]. apply IndexedHere.
  assert (Smaller : List.length (pre ++ (gap ++ [ChangeCell false d v])) + List.length es <= n)
    by (rewrite length_app in Len;rewrite length_app;lia).
  pose proof (routed_join _ _ _ _ _ Start ToWrite) as Begin.
  assert (Older : root p < clock w).
  { refine (Nat.lt_le_trans _ _ _ Old (routed_clocks _ _ _ Ready Ow Fit Earlier _ _ _ ToWrite _ Start _)).
    rewrite length_app in Len. lia. }
  assert (Root : exists obj, fetch (memory (src own h)) (at_cell (root p)) = Some obj).
  { unfold fetch in Fetch.
    destruct (lookup (root p) (memory (src own h))) as [[tag obj]|] eqn:Read;[|discriminate].
    exists obj. exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Read). }
  destruct Root as [obj Read].
  pose proof (live_terms _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ (root p) _ _ _ tau own h cmd K _ 0
    Begin Rest Smaller Place Walk Mid Older Read) as Frame.
  pose proof (unchanged_field _ _ _ p Walk ltac:(now rewrite Free) _ _ _ Place Rest Frame) as Clear.
  rewrite <- P.
  refine (paid_rows NativeUnrTableCacheTag.launched_cache _ _ _ Ready Ow Fit Earlier Prior
    (pre ++ gap) t returned rho held mem J k g j v w out after es y (src own h) T_terms rs _
    (routed_join _ _ _ _ _ Start Prefix) Step Place Rest _).
  - rewrite !length_app in Smaller. rewrite length_app. cbn [List.length] in Smaller. lia.
  - split;[rewrite P;exact Kind|]. split.
    + exists out,after,mid. rewrite P. exact (conj Place (conj Walk Clear)).
    + split.
      * exists out,after. split;[|exact Same]. exact (f_equal (fun v => snd (A.active (fst v))) Place).
      * exists false,site,u,tau,own,h,cmd,K. exact (conj eq_refl Mid).
Qed.

Lemma settled_reference : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre x events y suffix z dest returned q a l value b site u tau own h cmd K rs,
  let mid := at_host i tau own h cmd K in
  runs (initial i init) pre x -> runs x events y -> runs y suffix z ->
  List.length pre + List.length events <= n ->
  snd x = (A.outside true returned q,0) -> receiver returned = at_cell a -> a < clock x ->
  host_walk q events mid -> effects events = [ChangeCell false l value] ->
  snd y = (A.Point (b,AtClient site mid) mid [] u,0) ->
  host_walk mid suffix dest -> calling (snd z) = Some dest ->
  fetch (memory (src own h)) (at_cell a) = Some (map_value T_terms rs) ->
  b = false /\ indexed_history i init n (fst (fst y)) (src own h) (at_cell a) T_terms rs.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Start Run Tail Len At P Old Head Only Mid Next Call Fetch.
  exact (settled_projection _ _ _ Ready Ow Fit Earlier Prior pre x events y suffix z dest returned q
    (at_cell a) l value b site u tau own h cmd K rs Start Run Tail Len At P I Old Head Only Mid Next Call Fetch).
Qed.

Local Abbreviation past_to i init pi d :=
  (reaches drawing reply event count (stepping i) pi (begun i init) d).

Definition sum_receiver s cmd :=
  exists a rs, observed_receiver s cmd = Some (at_cell a) \/ adjusting s cmd (at_cell a) T_terms rs.

Definition sum_request i init n R cmd s :=
  row_origin i init n R cmd s /\ sum_receiver s cmd.

Definition checker_request (concrete : bool) :=
  if concrete then sum_request else row_origin.

Lemma attached_later : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre x post z returned p a b site u tau own h cmd K pi s rs,
  let y := at_host i tau own h cmd K in
  runs (initial i init) pre x -> runs x post z -> List.length pre + List.length post <= n ->
  snd x = (A.outside false returned p,0) -> host_walk p post y ->
  snd z = (A.Point (b,AtClient site y) y [] u,0) -> a < clock x ->
  past_to i init pi (tau,Running cmd K (src own h)) ->
  indexed_history i init n (fst (fst x)) s (at_cell a) T_terms rs ->
  fetch (memory (src own h)) (at_cell a) = Some (map_value T_terms rs) ->
  (observed_receiver (src own h) cmd = Some (at_cell a) \/ adjusting (src own h) cmd (at_cell a) T_terms rs) ->
  sum_request i init n (fst (fst z)) cmd (src own h).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Start Tail Len At Steps End Old Past History Fetch Use.
  pose proof NativeUnrTableCacheTag.launched_cache as Empty.
  destruct (indexed_table Empty _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _ History)
    as (slot & tag & t & keys & stamp & Address & Table & Sorted & _ & Rows).
  pose proof (live_terms _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ a _ _ _ tau own h cmd K _ slot
    Start Tail Len At Steps End Old Fetch) as Frame.
  destruct (table_path_frame Empty _ _ _ Ready Ow Fit Earlier Prior _ _ _ Tail
    _ _ _ _ _ Len Start Frame Address Table) as (Link & Last & _).
  destruct (fetched_rows (src own h) (at_cell a) (i_order T_terms) (i_key T_terms) (i_value T_terms) rs Fetch)
    as (g & Map). rewrite <- Rows in Map.
  split;[|now exists a,rs].
  left;left. destruct Use as [Read|Add].
  - assert (Size : read_size (fst (fst z)) (memory (src own h)) (next (src own h)) (at_cell a)).
    { exists T_terms,(rows t),g,slot,tag,t. exact (conj Link (conj Map (conj Last (NativeUnrTableInsert.rows_cells t)))). }
    pose proof (observed_link _ _ _ _ _ _ _ _ _ Ready Past Read Size) as Bound.
    destruct cmd;try discriminate Read. intros _ _ _ _. exact Bound.
  - exact (adjust_at_receiver _ _ _ _ _ _ _ _ _ _ _ _ Link Last Sorted Map Rows Add).
Qed.

Lemma refused_rows : forall i init n pre u v tau own h K p q ix k site fs returned back x rs,
  let cmd := Invoke 138 [RLoc p;RLoc q] k in
  let start := at_host i tau own h cmd K in
  List.length pre < n -> runs (initial i init) pre (u,v) -> calling v = Some start ->
  fetch (memory (src own h)) q = Some (V_index ix) ->
  locate (fst u) start = Some site -> body (AtSite site start) fs (AtClient returned back) ->
  fst (fst x) = save (fst u) returned -> List.length (pre ++ fs) <= n -> runs (u,v) fs x ->
  response_memory back = memory (src own h) ->
  fetch (memory (src own h)) p = Some (map_value T_terms rs) ->
  indexed_history i init n (fst (fst x)) (src own h) p T_terms rs.
Proof.
  intros * Lt Begin Call Key Found Path End Len Run Same Fetch.
  split;[exact Fetch|]. apply IndexedHere. right;right.
  exists pre,u,v,tau,own,h,K,138%positive,q,ix,[],k,site,fs,returned,back,
    returned,(response_memory back),(pre ++ fs),x,[],x.
  split;[exact Lt|]. split;[exact Begin|]. split;[exact Call|]. split;[reflexivity|].
  split;[exact Key|]. split;[exact Found|]. split;[exact Path|].
  split;[left;split;[left;now split|exact End]|]. split;[cbn;lia|].
  split;[exact (routed_join _ _ _ _ _ Begin Run)|]. split;[constructor|]. split;[reflexivity|].
  left. split;[intros slot Address [|] * Eq;discriminate|now rewrite Same].
Qed.

Lemma refused_unchanged : forall E c p g t keys v f tree next_keys gen physical e reqs own h saved M N,
  term_saved own h saved M N p g gen tree ->
  term_change E c p g t keys v false f tree next_keys gen physical (Thrown e) reqs ->
  N = M.
Proof.
  intros * Store Failed. inversion Failed;subst. unfold term_saved,row_saved in Store.
  rewrite Nat.eqb_refl in Store. exact (proj2 Store).
Qed.

Lemma client_platform : forall i init n, ready i -> owed i -> fit (environment i) -> earlier i init n ->
  forall pre x flag site p, runs (initial i init) pre x -> List.length pre <= n ->
  snd x = (A.outside flag site p,0) -> fst p = actual i.
Proof.
  intros * Ready Ow Fit Earlier. intros * Start Len At.
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Start [] (reply_at (actual i)) (begun i init)
    (Stay _ _ _ _) Len (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit)) as (pi & d & Past & View & _).
  rewrite At in View. exact (proj1 (proj1 View)).
Qed.

Section Sum.
Context (i : invocation) (init : nat -> nat) (n a cq : nat)
  (z : point) (b : bool) (active : site) (u rho : nat -> nat)
  (held : nat -> bool) (mem : hstore) (cmd : command) (J : list frame).
Local Abbreviation dest := (at_host i rho held mem cmd J).
Local Abbreviation state_at_request := (src held mem).
Local Abbreviation asked_at := (snd z = (A.Point (b,AtClient active dest) dest [] u,0)).
Local Abbreviation result := (sum_request i init n (fst (fst z)) cmd state_at_request).
Local Abbreviation past pi := (past_to i init pi (rho,Running cmd J state_at_request)).

Definition next_receiver (full : hstore) p events :=
  host_walk p events dest ->
  forall t, read_table (memory (blocks full)) cq = Some t ->
  fetch (memory state_at_request) (at_cell a) = Some (map_value T_terms (rows t)) ->
  (observed_receiver state_at_request cmd = Some (at_cell a) \/
    adjusting state_at_request cmd (at_cell a) T_terms (rows t)) ->
  result.

Lemma installed_at_step : forall pi, ready i -> owed i -> fit (environment i) -> earlier i init n ->
  receivers_before i init n -> asked_at -> past pi -> calling (snd z) = Some dest ->
  forall pre x events y suffix returned q l value mid full flag site,
  runs (initial i init) pre x -> runs x events y -> runs y suffix z ->
  List.length pre + List.length (events ++ suffix) <= n ->
  snd x = (A.outside true returned q,0) -> receiver returned = at_cell a -> a < clock x ->
  host_walk q events mid -> effects events = [ChangeCell false l value] ->
  snd y = (A.outside flag site mid,0) -> settled_sum a cq full mid ->
  next_receiver full mid suffix.
Proof.
  intros pi Ready Ow Fit Earlier Prior End Past Call. intros * Start Run Tail Len At P Old Head Only Mid Full
    Next t Read Fetch Use.
  rewrite length_app in Len.
  pose proof (routed_join _ _ _ _ _ Start Run) as Begin.
  pose proof (client_platform i init n Ready Ow Fit Earlier _ _ _ _ _ Begin
    ltac:(rewrite length_app;lia) Mid) as E.
  destruct mid as [E' [tau op]]. cbn [fst] in E. subst E'.
  destruct op as [c K own h| | |];try contradiction.
  destruct Full as (tree & Seen & Got).
  rewrite Read in Seen. injection Seen as <-.
  destruct (settled_reference i init n Ready Ow Fit Earlier Prior
    pre x events y suffix z dest returned q a l value flag site (turn (actual i)) tau own h c K (rows t)
    Start Run Tail ltac:(lia) At P Old Head Only Mid Next Call Got) as [-> History].
  refine (attached_later _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _ _ a _ _ _ rho held mem cmd J _ _ _
    Begin Tail _ Mid Next End _ Past History Fetch Use).
  - rewrite length_app. lia.
  - exact (Nat.lt_le_trans _ _ _ Old (routed_clocks _ _ _ Ready Ow Fit Earlier _ _ _ Run _ Start ltac:(lia))).
Qed.

Definition reached_sum (last : hstore) y x events :=
  exists prefix mid tail flag site,
    events = prefix ++ tail /\ runs x prefix mid /\ runs mid tail z /\
    snd mid = (A.outside flag site y,0) /\ next_receiver last y tail.

Lemma due_here : forall full p t,
  read_table (memory (blocks full)) cq = Some t ->
  coefficient_at a (rows t) p ->
  (exists seq, rows t = enc_terms seq) ->
  next_receiver full p [] -> p = dest -> result.
Proof.
  intros * Read Access Shape Credit ->.
  destruct Access as [Got [(k & Eq)|(env & key & scale & kind & cur & ret & v & y & Facts)]].
  - refine (Credit (Stay _ _ _ _) _ Read Got _). left. rewrite Eq. reflexivity.
  - destruct Shape as (seq & Rows).
    refine (Credit (Stay _ _ _ _) _ Read Got _).
    right. split;[reflexivity|]. exists seq. split;[exact Rows|]. left.
    exists a,env,key,scale,kind,cur,ret,v,y. exact (conj eq_refl Facts).
Qed.

Lemma next_in_client : forall first p steps y, host_walk p steps y ->
  forall x es flag site, runs x es z -> snd x = (A.outside flag site p,0) ->
  calling (snd z) = Some dest -> next_receiver first p es -> reached_sum first y x es.
Proof.
  intros * Walk. intros * Run At Call Credit.
  assert (Start : exists s, snd (A.active (fst (snd x))) = AtClient s p)
    by (rewrite At;exists site;reflexivity).
  destruct (to_next_call _ _ _ Walk _ _ _ _ Run Start Call) as (mid & tail & -> & Prefix & Rest & _).
  destruct (client_gap _ _ _ Walk _ _ _ _ At Prefix) as [_ (b' & s & Mid)].
  exists steps,mid,tail,b',s. split;[reflexivity|]. split;[exact Prefix|]. split;[exact Rest|].
  split;[exact Mid|]. intros More. apply Credit.
  exact (NativeUnrTableArguments.walks_together _ _ _ Walk _ _ More).
Qed.

Lemma issued_clock : ready i -> owed i -> fit (environment i) -> earlier i init n ->
  forall pre x flag site tau own h c K t g,
  let p := at_host i tau own h c K in
  runs (initial i init) pre x -> List.length pre <= n ->
  snd x = (A.outside flag site p,0) ->
  map_at T_terms (rows t) g (src own h) (at_cell a) -> a < clock x.
Proof.
  intros Ready Ow Fit Earlier. intros * Start Len At Map.
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Start [] (reply_at (actual i)) (begun i init)
    (Stay _ _ _ _) Len (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit)) as (pi & d & Past & View & _).
  assert (Here : snd (A.active (fst (snd x))) = AtClient site p) by now rewrite At.
  assert (Get : fetch (response_memory p) (at_cell a) = Some (map_value T_terms (rows t)))
    by exact (map_fetch _ _ _ _ _ Map).
  destruct (response_at _ _ _ _ _ _ _ View Here Get) as (st & Store & Eq & Low).
  unfold clock. rewrite <- (P.on_time _ _ _ View). rewrite <- Eq in Get.
  exact (NativeCxxLogic.fetch_root _ _ _ _ Get Low).
Qed.

Lemma through_subscript : forall pi,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  asked_at -> past pi -> calling (snd z) = Some dest ->
  forall pre u0 v e es tau own h K q ix k t keys g saved N f r tree next_keys gen physical reqs last y,
  let c := Invoke 138 [RLoc (at_cell a);RLoc q] k in
  let p := at_host i tau own h c K in
  let start := src own h in
  let back := response_point (actual i) tau own (clocked saved f) k K r 0 in
  List.length pre + S (List.length es) = n -> runs (initial i init) pre (u0,v) -> calling v = Some p ->
  runs (u0,v) (e::es) z -> a < clock (u0,v) ->
  indexed t keys -> map_at T_terms (rows t) g start (at_cell a) ->
  fetch (memory start) q = Some (V_index ix) -> fits_index ix ->
  term_saved own h saved (memory start) N (at_cell a) g gen tree ->
  term_change (actual i) (next start) (at_cell a) g t keys ix false f tree next_keys gen physical r reqs ->
  (match r with
   | Normal _ => exists events l value, host_walk back events y /\
       effects events = [ChangeCell false l value] /\ settled_sum a cq last y
   | Thrown _ => y = back /\ read_table (memory (blocks last)) cq = Some t
   end) ->
  reached_sum last y (u0,v) (e::es).
Proof.
  intros pi Ready Ow Fit Earlier Prior End Past Call.
  intros * Len Start Entry Run Age Index Map Key Good Store Plan After.
  assert (Lt : List.length pre < n) by lia.
  destruct (routed_subscript _ _ _ Ready Ow Fit Earlier Prior pre u0 v e es z dest tau own h K
    (at_cell a) q ix k t keys g saved N f r tree next_keys gen physical reqs Lt Start Entry Run Call
    Index Map (conj eq_refl (Forall_nil _)) Key Good Store Plan)
    as (fs & x & post & out & Parts & Head & Tail & Rec & At & Saved & Cost & Memory & site & Find & Path).
  assert (Bound : List.length (pre ++ fs) + List.length post = n).
  { pose proof (f_equal (@List.length event) Parts) as Equal. rewrite length_app in Equal.
    rewrite length_app. cbn [List.length] in Equal. lia. }
  pose proof (routed_join _ _ _ _ _ Start Head) as Begin.
  assert (Old : a < clock x).
  { refine (Nat.lt_le_trans _ _ _ Age (routed_clocks _ _ _ Ready Ow Fit Earlier _ _ _ Head _ Start _)).
    rewrite length_app in Bound. lia. }
  destruct r as [loc|err].
  - destruct After as (events & l & value & Walk & Only & Full).
    assert (Here : exists t0, snd (A.active (fst (snd x))) = AtClient t0 back)
      by (rewrite At; exists out;reflexivity).
    destruct (to_next_call _ _ _ Walk _ _ _ _ Tail Here Call)
      as (mid & suffix & Cut & Prefix & Rest & _).
    destruct (client_gap _ _ _ Walk _ _ _ _ At Prefix) as [_ (flag & s & Mid)].
    exists (fs ++ events),mid,suffix,flag,s.
    split;[now rewrite Parts,Cut,app_assoc|].
    split;[exact (routed_join _ _ _ _ _ Head Prefix)|]. split;[exact Rest|]. split;[exact Mid|].
    exact (installed_at_step pi Ready Ow Fit Earlier Prior End Past Call _ _ _ _ _ out back l
      value y last flag s Begin Prefix Rest ltac:(rewrite <- Cut;lia) At Rec Old Walk Only Mid Full).
  - destruct After as [-> Same].
    exists fs,x,post,false,out.
    split;[exact Parts|]. split;[exact Head|]. split;[exact Tail|]. split;[exact At|].
    intros Walk t0 Read Fetch Use.
    rewrite Same in Read. injection Read as <-.
    pose proof (refused_unchanged _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Store Plan) as Unchanged.
    rewrite Unchanged in Memory.
    pose proof (refused_rows i init n pre u0 v tau own h K (at_cell a) q ix k site fs out back x (rows t)
      Lt Start Entry Key Find Path Saved ltac:(lia) Head Memory (map_fetch _ _ _ _ _ Map)) as History.
    exact (attached_later _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _ _ a _ _ _ rho held mem cmd J _ _ _
      Begin Tail ltac:(lia) At Walk End Old Past History Fetch Use).
Qed.

Theorem before_scan : forall pi,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  asked_at -> past pi -> calling (snd z) = Some dest ->
  forall full p last y, coefficient_flow a cq full p last y ->
  forall pre x events flag site,
  List.length pre + List.length events = n -> runs (initial i init) pre x ->
  snd x = (A.outside flag site p,0) -> runs x events z ->
  next_receiver full p events ->
  result \/ reached_sum last y x events.
Proof.
  intros pi Ready Ow Fit Earlier Prior End Past Call. intros * Flow.
  induction Flow as
    [full p es y Walk
    |A p B mid C y First IH1 Second IH2
    |E tau own h k K q ix t keys g saved N f r tree next_keys gen physical reqs first last y
      place view p back Read Use Enc Index Map Key Good Store Plan After];
    intros pre x events flag site Len Start At Run Credit.
  - right. exact (next_in_client _ _ _ _ Walk _ _ _ _ Run At Call Credit).
  - destruct (IH1 _ _ _ _ _ Len Start At Run Credit)
      as [Found|(fs & w & post & b' & s & Cut & Head & Tail & Mark & Can)].
    + now left.
    + destruct (IH2 (pre ++ fs) w post b' s
        ltac:(rewrite Cut,length_app in Len;rewrite length_app;lia)
        (routed_join _ _ _ _ _ Start Head) Mark Tail Can)
        as [Found|(gs & v & rest & b0 & s0 & Cut' & Prefix & Rest & Here & Next)].
      * now left.
      * right. exists (fs ++ gs),v,rest,b0,s0.
        split;[now rewrite Cut,Cut',app_assoc|].
        exact (conj (routed_join _ _ _ _ _ Head Prefix) (conj Rest (conj Here Next))).
  - destruct events as [|e es].
    + left. refine (due_here _ _ _ Read Use Enc Credit _).
      assert (Same : x = z) by now inversion Run.
      rewrite Same,End in At. exact (eq_sym (f_equal (fun v => A.client_point (fst v)) At)).
    + right.
      pose proof (client_platform i init n Ready Ow Fit Earlier _ _ _ _ _ Start ltac:(lia) At) as Same.
      change (E = actual i) in Same. subst E.
      destruct x as [r0 v].
      pose proof (issued_clock Ready Ow Fit Earlier _ _ _ _ tau own h _ K t g Start ltac:(lia) At Map) as Age.
      assert (Entry : calling v = Some p) by (cbn [snd] in At;subst v;reflexivity).
      exact (through_subscript pi Ready Ow Fit Earlier Prior End Past Call pre r0 v e es tau own h K q ix k
        t keys g saved N f r tree next_keys gen physical reqs last y Len Start Entry Run Age
        Index Map Key Good Store Plan After).
Qed.

End Sum.

From CppL Require Import NativeKernelInterface NativeUnrTableIndexGuard NativeUnrTableIteration
  NativeUnrTableContradiction NativeUnrTableSumExit NativeUnrTableSumLoop NativeUnrTableBirth
  NativeUnrTableRegistrationConstrain NativeUnrTableArguments NativeUnrTableSource
  NativeUnrTablePathStep NativeUnrTableRegistrationHost.
From CppL Require NativeUnrTableRegistrationRange NativeUnrTableSearch.
Local Abbreviation F_active_ := ltac:(kernel_symbol "active_") (only parsing).
From CppL Require Import NativeKernelContradiction NativeUnrTableCheckSum.
From CppL Require NativeKernelRefutes.
Local Abbreviation on_client y p := (exists site, snd (A.active (fst (snd y))) = AtClient site p).

From CppL Require Import NativeUnrTableZeroScan NativeUnrTableIterators NativeUnrTableQueries.

Lemma scan_read : forall a rs g s id args k v,
  let p := at_cell a in
  map_at T_terms rs g s p -> range_answer p g (List.length rs) id args v ->
  target (memory s) id args = Some p /\ mutates (Invoke id args k) = false /\
  observed_receiver s (Invoke id args k) = Some p.
Proof.
  intros * Map [[Eq [-> Val]]|[Eq (j & Bound & -> & Val)]].
  - destruct Eq as [->| ->]; repeat split;reflexivity.
  - apply nth_error_Some in Bound.
    destruct (nth_error rs j) as [[l r]|] eqn:Entry;[|contradiction].
    pose proof (map_row _ _ _ _ _ _ _ _ Map Entry) as Row.
    change (fetch (memory s) (NativeUnrSource.row_at (stamped g p) j) = Some (VPair l r)) in Row.
    assert (See : indexed_receiver s (VIter (stamped g p) j) = Some p).
    { change (match fetch (memory s) (NativeUnrSource.row_at (stamped g p) j)
        with Some _ => Some p | None => None end = Some p). now rewrite Row. }
    destruct Eq as [->| ->];(split;[reflexivity|split;[reflexivity|exact See]]).
Qed.

Lemma scan_return : forall i R tau own h K M c D m a rs g id args k v site es out last,
  let p := at_cell a in let cmd := Invoke id args k in let y := at_host i tau own h cmd K in
  space R = State D m -> NativeCxxLogic.below m D ->
  B.observes i y (tau,Running cmd K (State M c)) -> linked R M c D cmd ->
  locate R y = Some site -> body (AtSite site y) es (AtClient out last) ->
  map_at T_terms rs g (State M c) p -> range_answer p g (List.length rs) id args v ->
  last = at_host i tau own h (k v) K.
Proof.
  intros * Space Low View Link Found Text Map Answer.
  destruct (scan_read _ _ _ _ _ _ k _ Map Answer) as [Target [Read _]].
  change (target M id args = Some p) in Target.
  assert (Size : read_size R M c p).
  { refine (member_size _ _ _ _ _ _ _ _ Read Target). rewrite Space. exact Link. }
  destruct Size as (T & pairs & tag & slot & gen & t & Addr & Stored & Table & Count).
  pose proof (map_fetch _ _ _ _ _ Stored) as Get. rewrite (map_fetch _ _ _ _ _ Map) in Get.
  unfold map_value in Get. injection Get as Keys Values Order Rows. subst pairs.
  assert (Client : B.client_at i y (tau,Running cmd K (State M c))).
  { destruct View as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  pose proof (caller_clock _ _ _ _ _ _ _ _ Client) as Clock.
  assert (From : target (memory (src own h)) id args = Some p).
  { rewrite (running_view _ _ _ _ _ _ _ Client). exact Target. }
  pose proof (located_at R (actual i) tau own h id args k K p slot site From Addr Found) as Where.
  rewrite Space in Table. cbn [memory] in Table. rewrite Where,Space in Text.
  unfold y,cmd in Text,Client.
  destruct Answer as [[Ids [-> ->]]|[Ids (j & Bound & -> & ->)]].
  - destruct (query_segment i tau tau T_terms rs g p M c id t slot gen (local_store site) D m
      (calls R) (claims R) k K own h (or_intror Ids) Count Map Table Client)
      as (fs & _ & Raw & _).
    destruct (one_receipt _ _ _ Text eq_refl _ _ Raw eq_refl) as [_ Eq].
    rewrite Clock in Eq. injection Eq as _ Back.
    destruct Ids as [->| ->]; unfold query_result in Back;rewrite <- Count in Back;exact Back.
  - rewrite Count in Bound. apply nth_error_Some in Bound.
    destruct (nth_error (cells t) j) as [node|] eqn:Node;[|contradiction].
    destruct Ids as [->| ->].
    + destruct (iterator_segment i tau tau T_terms rs g p M c 123 t slot gen (local_store site) D m
        (calls R) (claims R) k K own h p j node (or_introl eq_refl) Count Map Low Table Node
        ltac:(discriminate) Client) as (fs & _ & Raw & _).
      destruct (one_receipt _ _ _ Text eq_refl _ _ Raw eq_refl) as [_ Eq].
      rewrite Clock in Eq. injection Eq as _ Back. exact Back.
    + destruct (iterator_segment i tau tau T_terms rs g p M c 125 t slot gen (local_store site) D m
        (calls R) (claims R) k K own h p j node (or_intror (or_intror eq_refl)) Count Map Low Table Node
        ltac:(discriminate) Client) as (fs & _ & Raw & _).
      destruct (one_receipt _ _ _ Text eq_refl _ _ Raw eq_refl) as [_ Eq].
      rewrite Clock in Eq. injection Eq as _ Back. exact Back.
Qed.

Section Scan.

Context (i : invocation) (init : nat -> nat) (n a : nat)
  (z : point) (b : bool) (active : site) (u rho : nat -> nat)
  (held : nat -> bool) (mem : hstore) (cmd : command) (J : list frame).
Local Abbreviation dest := (at_host i rho held mem cmd J).
Local Abbreviation state_at_request := (src held mem).
Local Abbreviation asked_at := (snd z = (A.Point (b,AtClient active dest) dest [] u,0)).
Local Abbreviation result := (sum_request i init n (fst (fst z)) cmd state_at_request).
Local Abbreviation past pi := (past_to i init pi (rho,Running cmd J state_at_request)).



Local Abbreviation next_read t p events :=
  (host_walk p events dest ->
    fetch (memory state_at_request) (at_cell a) = Some (map_value T_terms (rows t)) ->
    observed_receiver state_at_request cmd = Some (at_cell a) -> result).

Lemma through_read : forall pi,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  asked_at -> past pi -> calling (snd z) = Some dest ->
  forall pre u0 v e es tau own h K id args k t g answer,
  let c := Invoke id args k in let p := at_host i tau own h c K in
  let back := at_host i tau own h (k answer) K in
  List.length pre + S (List.length es) = n -> runs (initial i init) pre (u0,v) -> calling v = Some p ->
  runs (u0,v) (e::es) z -> a < clock (u0,v) ->
  map_at T_terms (rows t) g (src own h) (at_cell a) ->
  range_answer (at_cell a) g (List.length (rows t)) id args answer ->
  exists fs x post out, e::es = fs ++ post /\ runs (u0,v) fs x /\ runs x post z /\
    snd x = (A.outside false out back,0) /\ next_read t back post.
Proof.
  intros pi Ready Ow Fit Earlier Prior End Past Call.
  intros * Len Start Entry Run Age Map Answer.
  assert (Lt : List.length pre < n) by lia.
  pose proof NativeUnrTableCacheTag.launched_cache as Empty.
  destruct (prior_link (storage_at_launch Empty) _ _ _ Ready Ow Fit Earlier Prior
    pre u0 v tau own h K id args k Lt Start Entry) as (theta & EarlierCall & View & Owned & Link).
  destruct (scan_read _ _ _ _ _ _ k _ Map Answer) as [Target [Read _]].
  destruct (member_until _ _ _ _ _ _ Run Entry Call)
    as (site & fs & x & post & out & last & num & Found & Cut & Head & Tail & Text & At & Saved & _ & Time).
  destruct (read_flags i tau own h K id args k Read) as [Off NoPay].
  specialize (Time NoPay). subst num. change (subscript p = false) in Off. rewrite Off in At.
  assert (Done : delivered false (AtClient out last) = false)
    by (unfold delivered;destruct (snd (snd last));reflexivity).
  rewrite Done in At.
  assert (Same : last = back).
  { pose proof (proj2 (numbered_run _ _ _ _ _ Start)) as Low.
    destruct (src own h) as [M d] eqn:Source.
    destruct (space (fst u0)) as [D m] eqn:Space.
    exact (scan_return i (fst u0) tau own h K M d D m a (rows t) g id args k answer site fs out last
      Space Low View Link Found Text Map Answer). }
  subst last. exists fs,x,post,out.
  split;[exact Cut|]. split;[exact Head|]. split;[exact Tail|]. split;[exact At|].
  intros Walk Fetch Use.
  assert (Bound : List.length (pre ++ fs) + List.length post <= n).
  { pose proof (f_equal (@List.length event) Cut) as Equal. rewrite length_app in Equal.
    rewrite length_app. cbn [List.length] in Equal. lia. }
  assert (Old : a < clock x).
  { refine (Nat.lt_le_trans _ _ _ Age (routed_clocks _ _ _ Ready Ow Fit Earlier _ _ _ Head _ Start _)).
    rewrite length_app in Bound. lia. }
  pose proof (routed_join _ _ _ _ _ Start Head) as Begin.
  assert (Known : known_read i init n (fst (fst z)) state_at_request (at_cell a)).
  { exists (pre ++ fs),x,post,z.
    split;[exact Bound|]. split;[exact Begin|]. split;[exact Tail|]. split;[reflexivity|]. split.
    - right. intros slot _. exact (live_terms _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ a _ _ _ rho held mem cmd J _ slot
        Begin Tail Bound At Walk End Old Fetch).
    - left. exists pre,u0,v,tau,own,h,K,id,args,k,site,fs,out,back,(at_cell a).
      split;[exact Lt|]. split;[exact Start|]. split;[exact Entry|]. split;[exact Target|].
      split;[change ((a =? a) && true = true); now rewrite Nat.eqb_refl|].
      split;[exact Read|]. split;[exact Found|]. split;[exact Text|]. split.
      + rewrite Saved. intros slot tag tree Addr Table. exact (conj Addr Table).
      + exact (eq_trans Fetch (eq_sym (map_fetch _ _ _ _ _ Map))). }
  pose proof (known_size Empty _ _ _ Ready Ow Fit Earlier Prior _ _ _ Known) as Size.
  pose proof (observed_link _ _ _ _ _ _ _ _ _ Ready Past Use Size) as BoundNow.
  split;[|exists a,[];now left].
  left;left. destruct cmd;try discriminate Use. intros _ _ _ _. exact BoundNow.
Qed.

Theorem scan_until_return : forall pi,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  asked_at -> past pi -> calling (snd z) = Some dest ->
  forall t p y, scan_path (at_cell a) (rows t) p y ->
  forall pre x events flag site,
  List.length pre + List.length events = n -> runs (initial i init) pre x ->
  snd x = (A.outside flag site p,0) -> runs x events z ->
  next_read t p events ->
  result \/ exists fs mid suffix flag' site',
    events = fs ++ suffix /\ runs x fs mid /\ runs mid suffix z /\
    snd mid = (A.outside flag' site' y,0) /\ next_read t y suffix.
Proof.
  intros pi Ready Ow Fit Earlier Prior End Past Call t p y Path.
  induction Path as [p steps y Walk|p mid y One IH1 Two IH2|E tau own h K id args k g v Map Reply];
    intros pre x events flag site Len Start At Run Credit.
  - assert (Here : exists s, snd (A.active (fst (snd x))) = AtClient s p)
      by (rewrite At;exists site;reflexivity).
    destruct (to_next_call _ _ _ Walk _ _ _ _ Run Here Call)
      as (mid & tail & -> & Prefix & Rest & _).
    destruct (client_gap _ _ _ Walk _ _ _ _ At Prefix) as [_ (b' & s & Mid)].
    right. exists steps,mid,tail,b',s. split;[reflexivity|]. split;[exact Prefix|].
    split;[exact Rest|]. split;[exact Mid|]. intros More. apply Credit.
    exact (NativeUnrTableArguments.walks_together _ _ _ Walk _ _ More).
  - destruct (IH1 _ _ _ _ _ Len Start At Run Credit)
      as [Found|(fs & w & post & b' & s & Cut & Head & Tail & Mark & Can)].
    + now left.
    + destruct (IH2 (pre ++ fs) w post b' s
        ltac:(rewrite Cut,length_app in Len;rewrite length_app;lia)
        (routed_join _ _ _ _ _ Start Head) Mark Tail Can)
        as [Found|(gs & v & rest & b0 & s0 & Cut' & Prefix & Rest & Here & Next)].
      * now left.
      * right. exists (fs ++ gs),v,rest,b0,s0. split;[now rewrite Cut,Cut',app_assoc|].
        exact (conj (routed_join _ _ _ _ _ Head Prefix) (conj Rest (conj Here Next))).
  - pose proof (client_platform i init n Ready Ow Fit Earlier _ _ _ _ _ Start ltac:(lia) At) as Same.
    change (E = actual i) in Same. subst E.
    destruct events as [|e es].
    + left. assert (Eq : x = z) by now inversion Run. rewrite Eq,End in At.
      pose proof (f_equal (fun v => A.client_point (fst v)) At) as Hit.
      change (dest = at_host i tau own h (Invoke id args k) K) in Hit.
      injection Hit as T U V W X.
      subst rho cmd J held mem. apply Credit;[now constructor|exact (map_fetch _ _ _ _ _ Map)|].
      exact (proj2 (proj2 (scan_read _ _ _ _ _ _ k _ Map Reply))).
    + pose proof (issued_clock i init n a Ready Ow Fit Earlier _ _ _ _ tau own h _ K t g
         Start ltac:(lia) At Map) as Age.
      destruct x as [r0 w].
      assert (Entry : calling w = Some (at_host i tau own h (Invoke id args k) K)).
      { cbn [snd] in At. subst w.
        destruct Reply as [[[->| ->] [-> _]]|[[->| ->] (j & _ & -> & _)]]; reflexivity. }
      destruct (through_read pi Ready Ow Fit Earlier Prior End Past Call pre r0 w e es tau own h K
        id args k t g v Len Start Entry Run Age Map Reply) as (fs & mid & rest & out & Parts & Head & Tail & New).
      right. exists fs,mid,rest,false,out. exact (conj Parts (conj Head (conj Tail New))).
Qed.
End Scan.

Theorem contradiction_until_return : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall pre post r site tau own h pc q k K act ms r' b s u rho cmd J held mem,
  let c := check_call pc q k in
  let first := at_host i tau own h c K in
  let x := (r,(A.outside false site first,0)) in
  let a := next (src own h) in let M := memory (src own h) in
  let dest := at_host i rho held mem cmd J in
  es = pre ++ post -> runs (initial i init) pre x -> runs x post z ->
  z = (r',(A.Point (b,AtClient s dest) dest [] u,0)) -> at_table dest = true ->
  fetch M (NativeCxxValue.member pc F_active_) = Some (act_vector act) ->
  fetch M q = Some (sum_input ms) ->
  every constraint_fits act -> fits_size (List.length act) ->
  fits_size (List.length ms) -> fitting_positions ms ->
  (exists fs mid suffix out f answer,
     let final := response_point (actual i) tau own out k K answer 0 in
     post = fs ++ suffix /\ runs x fs mid /\ runs mid suffix z /\
     (exists flag st, snd mid = (A.outside flag st final,0)) /\
     B.client_at i final (tau,NativeUnrTableSearch.ends k K (State M f) answer) /\
     contradiction_answer act ms answer) \/
  sum_request i init (List.length es) (fst r') cmd (src held mem).
Proof.
  intros * Ready Ow Fit Earlier Prior.
  intros pre post r site tau own h pc q k K act ms r' b s u rho cmd J held mem
    c first x a M dest Split Start Tail End Table Act Sum Valid Size Len Positions.
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Start [] (reply_at (actual i))
    (begun i init) (Stay _ _ _ _) ltac:(rewrite Split,length_app;cbn [List.length];lia)
    (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit)) as (pi & d & Past & View & _).
  assert (See : B.observes i first d) by exact (proj1 View).
  pose proof (running_source i tau own h c K d See) as Same. subst d.
  set (origin := (tau,Running c K (State M a))).
  assert (Here : B.client_at i first origin).
  { destruct See as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  assert (Call : calling (snd z) = Some dest).
  { rewrite End. change ((if at_table dest then Some dest else None) = Some dest). now rewrite Table. }
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Tail _ _ _ Start ltac:(rewrite Split,length_app;lia)
    Past View) as (theta & here & Then & Now & _).
  rewrite End in Now. rewrite (running_source i rho held mem cmd J here (proj1 Now)) in Then.
  lazymatch goal with |- ?answer \/ _ =>
    assert (Finish : forall fs out f result,
      let final := response_point (actual i) tau own out k K result 0 in
      host_walk first fs final ->
      B.client_at i final (tau,NativeUnrTableSearch.ends k K (State M f) result) ->
      contradiction_answer act ms result -> answer)
  end.
  { intros fs out f result final Trace Done Good.
    destruct (to_next_call _ _ _ Trace _ _ _ _ Tail (ex_intro _ site eq_refl) Call)
      as (mid & suffix & Cut & Prefix & Rest & Last).
    exists fs,mid,suffix,out,f,result. exact (conj Cut (conj Prefix (conj Rest
      (conj (proj2 (client_gap _ _ _ Trace x false site mid eq_refl Prefix)) (conj Done Good))))). }
  destruct ms as [|m ms].
  { left. assert (Nil : through_call i origin (table_reply i (turn (actual i))) [] origin)
      by (apply keep_course;[constructor|intros [Bad|Bad];discriminate]).
    destruct (client_progress i origin [] (turn (actual i)) tau own h c K M a k K
      (State M (S a)) (empty_outcome (actual i) a) _ Nil Here
      (reject_empty (actual i) M a pc q k K Sum)) as (fs & events & last & _ & _ & Walk & _ & Done).
    refine (Finish events last (S a) (empty_outcome (actual i) a) Walk Done _).
    unfold empty_outcome. destruct (serve _ _ _ _);[exact I|right;exists empty_diagnostic;reflexivity]. }
  set (R := fst r).
  set (D := HStore (client h) (autos h) (space R) (calls R) (claims R)).
  pose proof (proj2 (numbered_run _ _ _ _ _ Start)) as Low.
  destruct (coefficient_run i tau own h M a pc q act (m::ms) k K D Act Sum Valid Size Len
    Positions Here Low) as (fs & events & out & f & result & full & Good & _ & [_ (before & p & Flow & Last)] &
    _ & _ & _ & _ & Done).
  pose proof (NativeUnrTableRegistrationRange.empty_terms D Low) as LeafAt.
  pose proof (read_table_exact _ _ _ _ (proj1 (proj2 (proj2 LeafAt)))) as Empty.
  destruct (before_scan i init (List.length es) a (next (blocks D)) z b s u rho held mem cmd J
    theta Ready Ow Fit Earlier Prior ltac:(now rewrite End) Then Call _ _ _ _ Flow pre x post false site
    ltac:(now rewrite Split,length_app) Start eq_refl Tail)
    as [Resolved|(steps & mid & rest & flag & ret & Cut & Head & Suffix & Arrived & Credit)].
  - intros Walk t Read Fetch Use.
    rewrite Empty in Read. injection Read as <-.
    pose proof (proj1 (client_gap _ _ _ Walk x false site z eq_refl Tail)) as First.
    replace (fst (fst z)) with (fst r') by now rewrite End.
    split;[|now exists a,[]].
    exact (first_sum_table _ _ _ _ Ready Ow Fit Earlier pre post r site tau own h pc q k K
      m ms r' b s u rho cmd J held mem Split Start Tail End Table Sum First Fetch Use).
  - right. now rewrite End in Resolved.
  - destruct Last as [->|(t & Current & Path)].
    + left. exists steps,mid,rest,out,f,result.
      split;[exact Cut|]. split;[exact Head|]. split;[exact Suffix|].
      split;[now exists flag,ret|exact (conj Done Good)].
    + destruct (scan_until_return i init (List.length es) a z b s u rho held mem cmd J theta
        Ready Ow Fit Earlier Prior ltac:(now rewrite End) Then Call t p _ Path
        (pre ++ steps) mid rest flag ret ltac:(rewrite Split,Cut,!length_app;lia)
        (routed_join _ _ _ _ _ Start Head) Arrived Suffix)
        as [ReadyNow|(more & w & tail & b0 & st & Pieces & Next & Rest & Here' & _)].
      * intros Walk Fetch Use. exact (Credit Walk _ Current Fetch (or_introl Use)).
      * right. now rewrite End in ReadyNow.
      * left. exists (steps ++ more),w,tail,out,f,result.
        split;[now rewrite Cut,Pieces,app_assoc|].
        split;[exact (routed_join _ _ _ _ _ Head Next)|]. split;[exact Rest|].
        split;[now exists b0,st|exact (conj Done Good)].
Qed.

Theorem farkas_until_return_with_result (concrete : bool) : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall pre post x tau own h k K M0 a q g ps pl act nodes L kind d ms r' b s u rho cmd J held mem,
  let c := depth_call a q kind d k in
  let first := at_host i tau own h c K in
  let n := next (src own h) in let M := memory (src own h) in
  let N := counted_store M a g ps pl act nodes in
  let dest := at_host i rho held mem cmd J in
  es = pre ++ post -> runs (initial i init) pre x -> on_client x first -> runs x post z ->
  z = (r',(A.Point (b,AtClient s dest) dest [] u,0)) -> at_table dest = true ->
  let memory_after := if nodes <? max_certificate_nodes L then N else M in
  NativeCxxLogic.extends M0 M -> NativeCxxLogic.below a M0 ->
  lookup a M = Some (Cell g (checker_object ps pl act nodes)) ->
  fetch M0 pl = Some (enc_limits L) -> limits_fit L ->
  fetch M0 q = Some (enc_certificate (FarkasSum ms)) -> fits_certificate (FarkasSum ms) ->
  every constraint_fits act -> fits_size (List.length act) ->
  nodes <= max_certificate_nodes L -> (Z.of_nat d < 4294967296)%Z ->

  (exists fs mid suffix out f answer,
     let final := response_point (actual i) tau own out k K answer 0 in
     post = fs ++ suffix /\ runs x fs mid /\ runs mid suffix z /\
     (exists flag st, snd mid = (A.outside flag st final,0)) /\
     B.client_at i final (tau,NativeUnrTableSearch.ends k K (State memory_after f) answer) /\
     n < f /\ (forall s v, answer = Normal v -> checker_response concrete s act (FarkasSum ms) v)) \/
  checker_request concrete i init (List.length es) (fst r') cmd (src held mem).
Proof.
  intros * Ready Ow Fit Earlier Prior.
  intros pre post x tau own h k K M0 a q g ps pl act nodes L kind d ms r' b s u rho cmd J held mem
    c first n M N dest Split Start Here Tail End Table memory_after Ext Below Obj Limits Fits Cert
    Size Valid Len Count Safe.
  assert (Bound : List.length pre <= List.length es) by (rewrite Split,length_app;lia).
  destruct (depth_entry _ _ _ _ Ready Ow Fit (prior_dispatch _ _ _ _ Earlier Bound)
    (fun fs Lt => Prior fs (Nat.lt_le_trans _ _ _ Lt Bound)) tau own h K a q kind d k ms
    Start Here (NativeCxxLogic.fetch_extends _ _ _ _ Cert Ext) Safe) as (site & Frame).
  destruct x as [r v]. cbn [snd] in Frame. subst v.
  pose proof (farkas_from_sum_with_result concrete _ _ _ _ Ready Ow Fit Earlier pre post r site tau own h k K M0
    a q g ps pl act nodes L kind d ms r' b s u rho cmd J held mem Split Start Tail End Table
    Ext Below Obj Limits Fits Cert Size Valid Len Count Safe
    (checker_request concrete i init (List.length es) (fst r') cmd (src held mem))) as Branch.
  lazymatch type of Branch with ?P -> _ => assert (Go : P) end.
  { intros events data rest p ret live F prior y A Parts Head Total Prefix Rest Clock Pc Sum.
    destruct Size as [Extent All].
    destruct (contradiction_until_return _ _ _ _ Ready Ow Fit Earlier Prior _ _ data site tau own live
      (at_cell a) p ret F act ms r' b s u rho cmd J held mem Total Prefix Rest End Table
      Pc Sum Valid Len Extent All) as [Done|Answer].
    - now left.
    - right. destruct concrete;[exact Answer|exact (proj1 Answer)]. }
  exact (Branch Go).
Qed.

Theorem farkas_until_return : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall pre post x tau own h k K M0 a q g ps pl act nodes L kind d ms r' b s u rho cmd J held mem,
  let c := depth_call a q kind d k in
  let first := at_host i tau own h c K in
  let n := next (src own h) in let M := memory (src own h) in
  let N := counted_store M a g ps pl act nodes in
  let dest := at_host i rho held mem cmd J in
  es = pre ++ post -> runs (initial i init) pre x -> on_client x first -> runs x post z ->
  z = (r',(A.Point (b,AtClient s dest) dest [] u,0)) -> at_table dest = true ->
  let memory_after := if nodes <? max_certificate_nodes L then N else M in
  NativeCxxLogic.extends M0 M -> NativeCxxLogic.below a M0 ->
  lookup a M = Some (Cell g (checker_object ps pl act nodes)) ->
  fetch M0 pl = Some (enc_limits L) -> limits_fit L ->
  fetch M0 q = Some (enc_certificate (FarkasSum ms)) -> fits_certificate (FarkasSum ms) ->
  every constraint_fits act -> fits_size (List.length act) ->
  nodes <= max_certificate_nodes L -> (Z.of_nat d < 4294967296)%Z ->

  (exists fs mid suffix out f answer,
     let final := response_point (actual i) tau own out k K answer 0 in
     post = fs ++ suffix /\ runs x fs mid /\ runs mid suffix z /\
     (exists flag st, snd mid = (A.outside flag st final,0)) /\
     B.client_at i final (tau,NativeUnrTableSearch.ends k K (State memory_after f) answer) /\
     n < f /\ (forall s v, answer = Normal v -> NativeKernelRefutes.answers s act (FarkasSum ms) v)) \/
  row_origin i init (List.length es) (fst r') cmd (src held mem).
Proof. exact (farkas_until_return_with_result false). Qed.

Definition active_sum i init es z R cmd final :=
  exists pre post x tau own h k K M0 a q g ps pl act nodes L kind d ms r' b s u rho J held mem,
  let c := depth_call a q kind d k in
  let first := at_host i tau own h c K in
  let n := next (src own h) in let M := memory (src own h) in
  let dest := at_host i rho held mem cmd J in
  es = pre ++ post /\ runs (initial i init) pre x /\ on_client x first /\ runs x post z /\
  z = (r',(A.Point (b,AtClient s dest) dest [] u,0)) /\ at_table dest = true /\
  NativeCxxLogic.extends M0 M /\ NativeCxxLogic.below a M0 /\
  lookup a M = Some (Cell g (checker_object ps pl act nodes)) /\
  fetch M0 pl = Some (enc_limits L) /\ limits_fit L /\
  fetch M0 q = Some (enc_certificate (FarkasSum ms)) /\ fits_certificate (FarkasSum ms) /\
  every constraint_fits act /\ fits_size (List.length act) /\
  nodes <= max_certificate_nodes L /\ (Z.of_nat d < 4294967296)%Z /\
  In n (map fst (memory (src held mem))) /\
  R = fst r' /\ final = src held mem.

Theorem active_sum_origin : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall R cmd final, active_sum i init es z R cmd final ->
  row_origin i init (List.length es) R cmd final.
Proof.
  intros * Ready Ow Fit Earlier Prior R cmd final.
  intros (pre & post & x & tau & own & h & k & K & M0 & a & q & g & ps & pl & act & nodes & L &
    kind & d & ms & r' & b & s & u & rho & J & held & mem &
    Split & Start & Here & Tail & End & Table & Ext & Below & Obj & Limits & Fits & Cert &
    Size & Valid & Len & Count & Safe & Live & -> & ->).
  pose (c := depth_call a q kind d k).
  assert (Bound : List.length pre <= List.length es) by (rewrite Split,length_app;lia).
  destruct (depth_entry _ _ _ _ Ready Ow Fit (prior_dispatch _ _ _ _ Earlier Bound)
    (fun fs Lt => Prior fs (Nat.lt_le_trans _ _ _ Lt Bound)) tau own h K a q kind d k ms
    Start Here (NativeCxxLogic.fetch_extends _ _ _ _ Cert Ext) Safe) as (site & Frame).
  destruct x as [r v]. cbn [snd] in Frame. subst v.
  destruct (farkas_until_return _ _ _ _ Ready Ow Fit Earlier Prior pre post _ tau own h k K M0
    a q g ps pl act nodes L kind d ms r' b s u rho cmd J held mem Split Start Here Tail End Table
    Ext Below Obj Limits Fits Cert Size Valid Len Count Safe)
    as [(fs & mid & suffix & out & f & answer & Cut & Head & Rest & (flag & st & Final) & Done & Grew & _)|Result].
  2: { exact Result. }
  exfalso. exact (live_depth i init es z Ready Ow Fit Earlier pre post r site tau own h c K a g ps pl
    act nodes L k r' b s u rho cmd J held mem fs mid suffix out f answer _ _
    Split Start End Live Cut Head Rest Final Done Grew).
Qed.

From CppL Require Import NativeUnrScope NativeUnrTableSorted.

Theorem table_with_active_sums :
  (forall i init, ready i ->
   forall pi es r b site u tau cmd K own h,
   let p := at_host i tau own h cmd K in let s := src own h in
   let d := (tau,Running cmd K s) in let z := (r,(A.Point (b,AtClient site p) p [] u,0)) in
   let n := List.length es in
   runs (initial i init) es z -> past_to i init pi d -> B.observes i p d ->
   earlier i init n -> owned_heap (fst r) ->
   (forall l, observed_receiver s cmd = Some l -> ~ known_read i init n (fst r) s l) ->
   requests_rows i init n (fst r) cmd s -> (at_table p = true -> needs_caller i init es z cmd s) ->
   row_origin i init n (fst r) cmd s \/ sum_caller i init n (fst r) cmd s \/
   after_payment i init n (fst r) cmd s \/ after_subscript i init n (fst r) cmd s \/
   active_sum i init es z (fst r) cmd s) ->
  m7 sorted_table.
Proof.
  intro Other. apply first_or_unpaid_induction.
  intros i init Ready pi es r b site u tau cmd K own h p s d z n Run Past View Earlier Owned First Request Prior More.
  destruct (Other i init Ready pi es r b site u tau cmd K own h Run Past View Earlier Owned First Request More)
    as [Read|[FirstSum|[Paid|[Due|Active]]]].
  - now left.
  - right;now left.
  - right;right;now left.
  - right;right;now right.
  - left. exact (active_sum_origin _ _ _ _ Ready (proj1 (proj2 View)) (proj1 (proj2 (proj2 View)))
      Earlier Prior _ _ _ Active).
Qed.

(* Exact caller write-back, including the moved local key, for the
   physical variables_.emplace reached by Builder::variable. *)
From Stdlib Require Import List Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelOrderedTable NativeKernelSourceDispatch
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrPlatforms NativeUnrKernelMembers NativeUnrBufferMachine NativeUnrTableStored NativeUnrTableMachine NativeUnrTableTree
  NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement NativeUnrTableCompared NativeUnrTableTurns
  NativeUnrTableCallbacks NativeUnrTableMembers NativeUnrTableQuestions NativeUnrTableSites
  NativeUnrTablePickedPolicy NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrTableBirth NativeUnrTableRegistrationFlow NativeUnrTableRegistrationHost NativeUnrTableRegistrationTerms
  NativeUnrTableRegistrationPhysical NativeUnrTableRegistrationNext
  NativeUnrTableArguments NativeUnrTablePathStep NativeUnrTablePathFind NativeUnrTablePathMove NativeUnrTablePathEmplace.
From CppL Require NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferReturn
  NativeUnrBufferSource NativeUnrBufferClient NativeUnrBufferTags NativeUnrTableInsert NativeKernelLinearValues NativeCxxLogic.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event non_table_step).

(* A committed variable node changes the local key and then the
   receiver. Reading the caller projection identifies these writes
   with the actual rows of the physical tree, including their order. *)
Local Abbreviation caller_view :=
  (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy).
Local Abbreviation store_at := NativeUnrBufferClient.assigned.

Definition committed_variable own h saved a addr kv vt' :=
  exists moved, store_at own false h (at_cell addr) (moved_from kv) = Some moved /\
    store_at own true moved (vars a) (map_value T_variables (rows vt')) = Some saved.

(* A write witness records its splice position without a bound. *)
Lemma splice_length : forall A j (v : A) xs,
  List.length (insert_at j v xs) = S (List.length xs).
Proof.
  intros. unfold insert_at. rewrite length_app. cbn [List.length].
  rewrite length_firstn, length_skipn. lia.
Qed.

Lemma variable_stores : forall own h saved M c N f a addr fields w s u ix vt vt',
  let kv := enc_typed w s u in
  caller_view own h = State M c -> NativeUnrBufferTags.tagged own M ->
  caller_view own (at_clock saved f) = State N f ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) -> fetch M (at_cell addr) = Some kv ->
  fetch M (vars a) = Some (map_value T_variables (rows vt)) ->
  fetch N (vars a) = Some (map_value T_variables (rows vt')) ->
  variable_writes own h saved a addr vt kv ix ->
  (saved = h /\ rows vt' = rows vt) \/
  (committed_variable own h saved a addr kv vt' /\
   List.length (rows vt') = S (List.length (rows vt))).
Proof.
  intros * View Tags Final Builder Key Before After Written.
  assert (End : memory (caller_view own saved) = N) by exact (f_equal memory Final).
  destruct Written as [->|(moved & j & First & Second)].
  { left. rewrite View in End. cbn [memory] in End. subst N.
    rewrite Before in After. injection After as Rows. now split. }
  assert (Apart : a <> addr) by (intro Eq; subst addr; rewrite Builder in Key; discriminate).
  assert (Free : own a = false).
  { pose proof (reads_value _ _ _ _ Tags Builder ltac:(intros; discriminate)) as Plain.
    change (own a && true = false) in Plain. now rewrite andb_true_r in Plain. }
  assert (Other : own addr = false).
  { pose proof (reads_value _ _ _ _ Tags Key ltac:(intros; discriminate)) as Plain.
    change (own addr && true = false) in Plain. now rewrite andb_true_r in Plain. }
  pose proof (NativeUnrBufferClient.assigned_view own false h (at_cell addr) (moved_from kv) Other) as A.
  rewrite View,First in A. cbn [memory] in A.
  destruct (assign false M (at_cell addr) (moved_from kv)) as [P|] eqn:Move; [|discriminate].
  injection A as Project. change (memory (caller_view own moved) = P) in Project.
  set (row := insert_at j (kv,V_index ix) (rows vt)) in *.
  pose proof (NativeUnrBufferClient.assigned_view own true moved (vars a) (map_value T_variables row) Free) as B.
  rewrite Project,Second in B. cbn [memory] in B.
  destruct (assign true P (vars a) (map_value T_variables row)) as [R|] eqn:SetAt; [|discriminate].
  injection B as Stored. change (memory (caller_view own saved) = R) in Stored. rewrite Stored in End. cbn [memory] in End. subst R.
  pose proof (record_updated M a addr kv ix vt j P N Before Apart Move SetAt) as Update.
  rewrite Update in After. injection After as Rows.
  right. split.
  - exists moved. split; [exact First|]. rewrite <- Rows. exact Second.
  - rewrite <- Rows. apply splice_length.
Qed.

Definition variable_outcome own h saved a addr kv g vt vt' physical f d r :=
  match physical with
  | Thrown e => r = Thrown e /\ saved = h /\ f = d
  | Normal v => exists j made, read_put vt' v = Some (j,made) /\
      if made then
        r = Normal (put_answer (stamped (S g) (vars a)) j true) /\
        committed_variable own h saved a addr kv vt' /\
        f = d + NativeUnrTableTurns.digits (List.length (rows vt))
      else r = Normal (put_answer (stamped g (vars a)) j false) /\ saved = h /\ f = d
  end.

Lemma reported_position : forall t q p j b physical, NoDup (cells t) ->
  ends_alike t q physical (Normal (put_answer p j b)) ->
  exists v, physical = Normal v /\ read_put t v = Some (j,b).
Proof.
  intros * Unique Seen. destruct physical as [v|e]; [|contradiction].
  exists v. split; [reflexivity|]. apply (read_put_exact t p j b v Unique).
  change (handed t q v (put_answer p j b)) in Seen.
  assert (Same : q = p) by (inversion Seen; reflexivity).
  now subst q.
Qed.

Lemma variable_response : forall E own h saved M c N f a addr fields w s u ix vt vt' g
    res d extra r physical version D m slot gen final,
  let kv := enc_typed w s u in
  caller_view own h = State M c -> NativeUnrBufferTags.tagged own M ->
  caller_view own (at_clock saved f) = State N f ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) -> fetch M (at_cell addr) = Some kv ->
  fetch M (vars a) = Some (map_value T_variables (rows vt)) ->
  variable_result E M a addr vt kv ix g res d extra N f r ->
  variable_writes own h saved a addr vt kv ix ->
  ends_alike vt' (stamped version (vars a)) physical r ->
  variable_link a N (memory (blocks final)) (next (blocks final)) slot gen vt' ->
  ((blocks final = State D m /\ vt' = vt /\ N = M /\ f = next (client final)) \/
   (exists j, next (blocks final) = S m /\ cells vt' = insert_at j m (cells vt) /\
      rows vt' = insert_at j (kv,V_index ix) (rows vt) /\
      f = next (client final) + NativeUnrTableTurns.digits (List.length (rows vt)))) ->
  variable_outcome own h saved a addr kv g vt vt' physical f (next (client final)) r.
Proof.
  intros * View Tags New Builder Key Before Change Written Equal (Table & _ & After) Growth.
  pose proof (proj2 (proj1 (NoDup_cons_iff _ _) (proj1 (proj2 (proj2 Table))))) as Unique.
  pose proof (variable_stores _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ View Tags New Builder Key Before After Written) as Stores.
  assert (Small : rows vt' = rows vt -> saved = h /\ f = next (client final)).
  { intros Same. split.
    - destruct Stores as [(-> & _)|(_ & Len)]; [reflexivity|rewrite Same in Len; lia].
    - destruct Growth as [(_ & _ & _ & Time)|(j & _ & _ & More & _)]; [exact Time|].
      rewrite Same in More. apply (f_equal (@List.length _)) in More.
      rewrite splice_length in More. lia. }
  assert (Same : N = M -> saved = h /\ f = next (client final)).
  { intros ->. apply Small. rewrite Before in After. injection After as Rows. symmetry. exact Rows. }
  assert (Raised : forall e, N = M -> r = Thrown e ->
      variable_outcome own h saved a addr kv g vt vt' physical f (next (client final)) r).
  { intros e Unchanged ->. destruct physical; [contradiction|].
    split; [now rewrite (Equal : _ = e)|exact (Same Unchanged)]. }
  destruct res as [[j [|]]|e]; cbn [variable_result] in Change.
  - destruct Change as (_ & Old & _ & ->).
    destruct (reported_position _ _ _ _ _ _ Unique Equal) as (v & -> & Pos).
    exists j,false. split; [exact Pos|exact (conj eq_refl (Same Old))].
  - destruct Change as (_ & Change). destruct (serve E d 0 _) as [e|] eqn:Serve.
    + destruct Change as (Old & _ & ->). exact (Raised e Old eq_refl).
    + destruct Change as (_ & -> & P & Move & Store).
      assert (Apart : a <> addr) by (intro Eq; subst addr; rewrite Builder in Key; discriminate).
      pose proof (record_updated M a addr kv ix vt j P N Before Apart Move Store) as Update.
      assert (Different : rows vt' <> rows vt).
      { intros Eq. rewrite Eq,Update in After. injection After as More.
        apply (f_equal (@List.length _)) in More.
        rewrite splice_length in More. lia. }
      destruct (reported_position _ _ _ _ _ _ Unique Equal) as (v & -> & Pos).
      exists j,true. split; [exact Pos|]. split; [reflexivity|]. split.
      * destruct Stores as [(_ & Eq)|(Commit & _)]; [contradiction|exact Commit].
      * destruct Growth as [(_ & -> & _)|(k & _ & _ & _ & Time)]; [now exfalso; apply Different|exact Time].
  - destruct Change as (_ & Old & _ & ->). exact (Raised e Old eq_refl).
Qed.

Lemma receive_variable : forall E tau a cq A g vt addr idx k K own h M c kv saved f
    final physical gen vt' r,
  let b := next (client final) in
  let w := waiting_variable (vars a) cq g vt A addr idx k K own h in
  let back := response_point E tau own (at_clock saved b) k K r (f - b) in
  caller_view own h = State M c -> fetch M (at_cell addr) = Some kv ->
  table_in (memory (blocks final)) cq gen vt' ->
  variable_outcome own h saved a addr kv g vt vt' physical f b r ->
  read_end w final physical = Some (saved,r,f - b) /\
  receive_site E tau w (exit_state final physical) =
    Some (Site (vars a) cq A (blocks final) (operation final) (asked final), back) /\
  host_walk back (List.repeat Tick (f - b)) (response_point E tau own (at_clock saved f) k K r 0).
Proof.
  intros * View Key Table Outcome.
  assert (End : read_end w final physical = Some (saved,r,f - b) /\
       b <= f /\ (forall e, r = Thrown e -> f - b = 0)).
  { unfold w. destruct physical as [v|e].
    - destruct Outcome as (j & made & Read & Effect).
      cbn [read_end waiting_variable saved_call NativeUnrBufferHost.p_index header].
      rewrite (read_table_exact _ _ _ _ Table),Read.
      destruct made.
      + destruct Effect as (-> & (moved & Move & Write) & ->).
        cbn [write_rows NativeUnrBufferHost.p_args NativeUnrBufferHost.p_held NativeUnrBufferHost.p_store object].
        rewrite View. cbn [memory]. rewrite Key,Move. cbn [waiting_variable object]. rewrite Write.
        rewrite Nat.add_comm, Nat.add_sub, NativeUnrTableInsert.rows_cells.
        split; [reflexivity|]. split; [lia|intros; discriminate].
      + destruct Effect as (-> & -> & ->). rewrite Nat.sub_diag.
        split; [reflexivity|]. split; [lia|auto].
    - destruct Outcome as (-> & -> & ->). rewrite Nat.sub_diag.
      split; [reflexivity|]. split; [lia|auto]. }
  destruct End as (Read & Time & No). split; [exact Read|]. split.
  - destruct physical; cbn [receive_site exit_state]; unfold resume_site; rewrite Read; reflexivity.
  - pose proof (finish_digits E tau own (at_clock saved b) k K r (f - b) No) as Done.
    rewrite digits_store in Done.
    replace (next (client (at_clock saved b)) + (f - b)) with f in Done
      by (change (f = b + (f - b)); lia).
    exact Done.
Qed.

Definition delivered_variable i sigma own h k K M c
    a A D m op part slot gen vt addr idx ix w s u
    policy es tau saved N f r final vt' physical events :=
  let key := at_cell addr in let index := at_cell idx in let kv := enc_typed w s u in
  let p := vars a in let current := Invoke 137 [RLoc p;RMove key;RLoc index] k in
  let start := (sigma,Running current K (State M c)) in
  let here := at_host i sigma own h current K in
  let area := Site p slot A (State D m) op part in
  let target := (tau,ends k K (State N f) r) in
  let b := next (client final) in
  let after := Site p slot A (blocks final) (operation final) (asked final) in
  let back := response_point (actual i) tau own (at_clock saved b) k K r (f - b) in
  let ready := response_point (actual i) tau own (at_clock saved f) k K r 0 in
  let emitted := events ++ exit_event physical :: List.repeat Tick (f - b) in
  es <> [] /\ through_call i start (table_reply i policy) es target /\
  walk segment event segment_step (AtSite area here) (events ++ [exit_event physical]) (AtClient after back) /\
  host_walk back (List.repeat Tick (f - b)) ready /\
  Forall defined emitted /\ requests emitted = requests es /\
  (forall n j ds, In (RequestAt n j ds) es -> c <= n < f) /\
  (forall F e, caused F es e -> caused F emitted e) /\
  NativeUnrBufferEndpoint.clock ready = f /\ client_at i ready target /\
  variable_link a N (memory (blocks final)) (next (blocks final)) slot gen vt' /\
  variable_writes own h saved a addr vt kv ix /\
  (forall value, r = Normal value -> key_present kv vt') /\
  ((blocks final = State D m /\ vt' = vt /\ N = M /\ f = b) \/
   (exists j, next (blocks final) = S m /\ cells vt' = insert_at j m (cells vt) /\
     rows vt' = insert_at j (kv,V_index ix) (rows vt) /\
     f = b + NativeUnrTableTurns.digits (List.length (rows vt)))).

Lemma selected_write : forall i sigma own h k K M c
    a A D m op part slot gen vt addr idx ix w s u fields
    g res d extra policy es tau saved N f r final vt' physical version events clock,
  let key := at_cell addr in let index := at_cell idx in let kv := enc_typed w s u in
  let p := vars a in let current := Invoke 137 [RLoc p;RMove key;RLoc index] k in
  let start := (sigma,Running current K (State M c)) in
  let here := at_host i sigma own h current K in
  let area := Site p slot A (State D m) op part in
  client_at i here start -> variable_link a M D m slot gen vt ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) -> fetch M key = Some kv ->
  map_at T_variables (rows vt) g (State M c) p ->
  variable_result (actual i) M a addr vt kv ix g res d extra N f r ->
  variable_writes own h saved a addr vt kv ix ->
  ends_alike vt' (stamped version p) physical r ->
  through_call i start (table_reply i policy) es (tau,ends k K (State N f) r) ->
  client_at i (response_point (actual i) tau own (at_clock saved f) k K r 0) (tau,ends k K (State N f) r) ->
  variable_link a N (memory (blocks final)) (next (blocks final)) slot gen vt' ->
  walk cursor event (table_step (actual i) (Context addr vt M p key g))
    (InTable c sigma (emplace_start [] M c D m op part slot key index TReturn []))
    events (InTable clock tau (lands TReturn [] final physical)) ->
  Forall defined events -> requests events = requests es ->
  (forall value, r = Normal value -> key_present kv vt') ->
  ((blocks final = State D m /\ vt' = vt /\ N = M /\ f = next (client final)) \/
   (exists j, next (blocks final) = S m /\ cells vt' = insert_at j m (cells vt) /\
     rows vt' = insert_at j (kv,V_index ix) (rows vt) /\
     f = next (client final) + NativeUnrTableTurns.digits (List.length (rows vt)))) ->
  delivered_variable i sigma own h k K M c a A D m op part slot gen vt addr idx ix w s u
    policy es tau saved N f r final vt' physical events.
Proof.
  intros * area At Link Builder Key Map Change Written Equal InvokeCall Back Next Run Safe Price Nonempty More.
  destruct (entering _ _ _ _ _ _ _ _ _ _ At) as (_ & View & Tags & _).
  pose proof (projected_view _ _ _ _ _ _ _ _ _ Back) as New.
  pose proof (variable_response (actual i) own h saved M c N f a addr fields w s u ix vt vt' g
    res d extra r physical version D m slot gen final View Tags New Builder Key (proj2 (proj2 Link))
    Change Written Equal Next More) as Outcome.
  destruct (receive_variable (actual i) tau a slot A g vt addr idx k K own h M c kv saved f
    final physical gen vt' r View Key (proj1 Next) Outcome) as (_ & Leave & Finish).
  split.
  { destruct (invocation_prefix i (table_reply i policy) sigma 137 [RLoc p;RMove key;RLoc index] k K
       (State M c) es tau (State N f) r [] _ (proj1 InvokeCall)
       ltac:(constructor) ltac:(intros [Bad|Bad]; discriminate)) as (rest & -> & _).
    discriminate. }
  split; [exact InvokeCall|]. split.
  { eapply (member_complete area here _ (Context addr vt M p key g) T_variables 137 _ _ events clock tau final physical).
    - exact (dispatch_variable (actual i) sigma p slot A (State D m) op part g addr idx k K own h M c vt Map View).
    - unfold context_at,waiting_variable,area.
      cbn [node_store NativeUnrTableProjection.slot memory saved_call NativeUnrBufferHost.p_store NativeUnrBufferHost.p_args
           NativeUnrBufferHost.p_held at_cell].
      rewrite (read_table_exact _ _ _ _ (proj1 Link)),View. reflexivity.
    - exact Run.
    - exact Leave. }
  split; [exact Finish|]. split.
  { apply Forall_app. split; [exact Safe|]. constructor; [destruct physical; exact I|].
    apply Forall_forall. intros ev InTicks. apply repeat_spec in InTicks. subst ev. exact I. }
  split; [rewrite exit_requests; exact Price|]. split.
  { pose proof (course_runs (environment i) (NativeUnrHost.entered captured) (opened captured)
      (table_reply i policy) _ _ _ (proj1 InvokeCall)) as Actual.
    assert (Live : ~ spoiled (ends k K (State N f) r)) by (intros [Bad|Bad]; destruct r; discriminate).
    pose proof (proj2 (proj2 (NativeUnrBufferReturn.requests_between _ _ _ _ Actual Live))) as Range.
    destruct r; exact Range. }
  split; [apply causes_transfer; rewrite exit_requests; exact Price|].
  split; [destruct r; reflexivity|]. split; [exact Back|].
  exact (conj Next (conj Written (conj Nonempty More))).
Qed.

(* The same choice stream drives both machines through this call.
   The receiver reads the stopped tree. In particular no saved client
   state, return value or clock adjustment is an input to the segment. *)
Theorem variables_picks : forall i plan sigma own h k K M c
    a A D m op part slot gen vt addr idx ix w s u budget fields,
  let key := at_cell addr in let index := at_cell idx in let kv := enc_typed w s u in
  let p := vars a in let current := Invoke 137 [RLoc p;RMove key;RLoc index] k in
  let start := (sigma,Running current K (State M c)) in
  let here := at_host i sigma own h current K in
  client_at i here start -> variable_link a M D m slot gen vt ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) -> fetch M key = Some kv ->
  fetch M index = Some (V_index ix) -> fits_index ix ->
  variable_budget vt budget -> NativeKernelLinearValues.key_fits (w,s,u) ->
  exists policy es tau saved N f r final vt' physical events,
    NativeUnrTableTurns.outside c f plan policy /\ c <= f /\
    delivered_variable i sigma own h k K M c a A D m op part slot gen vt addr idx ix w s u
      policy es tau saved N f r final vt' physical events.
Proof.
  intros * At Link Builder Key Index Fit Budget Good.
  destruct (variables_emplace i plan sigma own h k K M c a D m slot gen vt addr idx ix w s u []
    op part TReturn [] budget fields At Link Builder Key Index Fit Budget Good)
    as (g & marks & earlier & notes & res & d & policy & qs & last & extra & N & f & r & es & tau &
      saved & final & vt' & physical & version & events & clock & Map & Split & Result & Script & _ & _ & Out & Le &
      Cost & Paid & Change & Written & Steps & Equal & InvokeCall & Back & Marked & Next & Run & Safe &
      Price & Nonempty & More).
  exists policy,es,tau,saved,N,f,r,final,vt',physical,events.
  split; [exact Out|]. split; [exact Le|].
  exact (selected_write i sigma own h k K M c a A D m op part slot gen vt addr idx ix w s u fields
    g res d extra policy es tau saved N f r final vt' physical version events clock
    At Link Builder Key Map Change Written Equal InvokeCall Back Next Run Safe Price Nonempty More).
Qed.

(* The ordinary source call and the cursor proof both run the body
   until it stops. Determinism identifies all emitted events and the
   actual unused choices, including when a comparator raises. *)
Lemma same_body : forall i pi x fs y,
  course drawing reply event count (stepping i) pi x fs y ->
  (forall answer, stepping i answer y = None) ->
  forall gs z, course drawing reply event count (stepping i) pi x gs z ->
  (forall answer, stepping i answer z = None) -> fs = gs /\ y = z.
Proof.
  intros i pi x fs y Run. induction Run as [x|x e y fs z Step Trace IH];
    intros End gs out More Done; inversion More as [|? f v rest ? Head Tail]; subst.
  - now split.
  - unfold on in Head. rewrite End in Head. discriminate.
  - unfold on in Step. rewrite Done in Step. discriminate.
  - rewrite Step in Head. injection Head as <- <-.
    destruct (IH End _ _ Tail Done) as [-> ->]. now split.
Qed.

Definition registered_variable i origin pre initial a D m action part slot_id root_id vt addr idx w s u ix :=
  (exists trail plan sigma own h K state e,
    let target := (sigma,Unwound e K state) in
    let final := (actual i,(sigma,NativeUnrBufferHost.PUnwound e K own h)) in
    host_walk initial trail final /\
    through_call i origin (table_reply i plan) (pre ++ trail) target /\ client_at i final target) \/
  exists trail policy sigma own h k K L c es tau saved N f r final vt' physical events,
    let cmd := vars_call a (at_cell idx) (at_cell addr) k in
    let start := (sigma,Running cmd K (State L c)) in
    let target := (tau,ends (fun _ => k) K (State N f) r) in
    host_walk initial trail (at_host i sigma own h cmd K) /\
    through_call i origin (table_reply i policy) (pre ++ trail) start /\
    client_at i (at_host i sigma own h cmd K) start /\
    through_call i origin (table_reply i policy) ((pre ++ trail) ++ es) target /\
    forall A, delivered_variable i sigma own h (fun _ => k) K L c a A D m action part slot_id root_id
      vt addr idx ix w s u policy es tau saved N f r final vt' physical events.

Theorem registration_write : forall i origin pre initial a D m action part slot_id root_id vt
    addr idx w s u ix,
  NativeCxxLogic.below m D ->
  variable_attempt i origin pre initial a [] D m action part slot_id root_id vt
    TReturn [] addr idx w s u ix ->
  registered_variable i origin pre initial a D m action part slot_id root_id vt addr idx w s u ix.
Proof.
  intros * Below [Early|Reached]; [now left|right].
  destruct Reached as (trail & policy & sigma & own & h & k & K & L & c & fields & g & marks & stop &
    earlier & notes & res & d & qs & last & extra & N & f & r & es & tau & saved &
    Before & Enter & At & Table & Map & Builder & Key & Index & Fit & Stop & Walk & Chosen & Script &
    Taken & Quiet & (body & -> & Body) & Change & Written & Call & Returned & Back).
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  assert (Link : variable_link a L D m slot_id root_id vt)
    by exact (conj Table (conj Below (map_fetch _ _ _ _ _ Map))).
  assert (Apart : a <> addr) by (intro Eq; subst addr; rewrite Builder in Key; discriminate).
  destruct (recorded_search _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Link Low Key Apart Index Fit Stop Walk Chosen Change)
    as (Cost & final & vt' & physical & version & Steps & Equal & Next & Nonempty & More).
  pose proof (finish_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ Steps) as Full.
  pose proof (proj2 (proj1 (NoDup_cons_iff _ _) (proj1 (proj2 (proj2 Table))))) as Unique.
  destruct Chosen as (Split & Result & _).
  destruct (scheduled_variables i policy vt a addr idx c L w s u ix g _ marks _ Full
    earlier notes qs last res d extra N f r Unique Low Apart Key Index Fit Map Split Cost Result
    Script Taken Change Quiet sigma) as (events & fs & rho & clock & Run & Safe & Price & Aligned).
  destruct (same_body _ _ _ _ _ Aligned ltac:(intros; reflexivity) _ _ Body
    ltac:(intros; reflexivity)) as [-> End]. injection End as ->.
  exists trail,policy,sigma,own,h,k,K,L,c,(Action Control :: body),tau,saved,N,f,r,final,vt',physical,events.
  split; [exact Before|]. split; [exact Enter|]. split; [exact At|]. split; [exact Returned|].
  intros A. exact (selected_write i sigma own h (fun _ => k) K L c a A D m action part slot_id root_id
    vt addr idx ix w s u fields g res d extra policy _ tau saved N f r final vt' physical version events clock
    At Link Builder Key Map Change Written Equal Call Back Next Run Safe Price Nonempty More).
Qed.

(* The recursive source already carries the typed key, newly declared
   index and both linked tables. Its emplace also restores the pending
   count and the unchanged division map for the following bound. *)
Theorem repeated_write : forall i origin a pending D m slot gen vt cq gq t w s x y r op part,
  let u := quotient w s x y in
  variable_budget vt (S r) -> NativeKernelLinearValues.key_fits (w,s,u) ->
  new_entry i origin a pending D m slot gen vt cq gq t w s x y r ->
  (client_exit i origin \/
   moved i origin a pending D m slot gen vt cq gq t w s x y r [] op part TReturn []) /\
  exists history trace initial events sigma own h k K M c addr idx ix dt A B method j
      policy es tau saved N f answer final vt' physical marks g',
    let cmd := vars_call a (at_cell idx) (at_cell addr) k in
    let here := at_host i sigma own h cmd K in
    let start := (sigma,Running cmd K (State M c)) in
    let prefix := history ++ trace in
    requests events = requests trace /\
    walk NativeUnrBufferEndpoint.point event non_table_step initial events here /\
    through_call i origin (table_reply i policy) prefix start /\ client_at i here start /\
    read_return i origin policy (prefix ++ es) tau own (at_clock saved f) (fun _ => k) K N f answer
      a (S pending) (memory (blocks final)) (next (blocks final)) slot gen vt' cq gq t dt g' A B method j /\
    forall locals, delivered_variable i sigma own h (fun _ => k) K M c a locals D m op part slot gen
      vt addr idx ix w s u policy es tau saved N f answer final vt' physical marks.
Proof.
  intros * Budget Good Entry.
  destruct (move_return i origin a pending D m slot gen vt cq gq t w s x y r [] op part TReturn []
    Budget Good Entry) as [Witness End].
  split; [exact End|].
  destruct Witness as (plan & history & trace & initial & events & sigma & own & h & k & K & M & c &
    addr & idx & ix & dt & A & B & method & j & fields & Same & Before & At & Link & Builder & Key &
    vg & log & earlier & notes & res & bound & policy & qs & last & extra & N & f & answer &
    es & tau & saved & g' & final & vt' & physical & version & Map & _ & _ & _ & _ & _ & _ & _ &
    Change & Written & _ & Equal & Call & Reached & (marks & clock & Run & Safe & Price) &
    Return & Nonempty & More).
  exists history,trace,initial,events,sigma,own,h,k,K,M,c,addr,idx,ix,dt,A,B,method,j,
    policy,es,tau,saved,N,f,answer,final,vt',physical,marks,g'.
  split; [exact Same|]. split; [exact Before|]. split; [exact Reached|]. split; [exact At|].
  split; [exact Return|]. destruct Return as (_ & Back & _ & _ & Next).
  intros locals. exact (selected_write i sigma own h (fun _ => k) K M c a locals D m op part slot gen
    vt addr idx ix w s u fields vg res bound extra policy _ tau saved N f answer final vt' physical version
    marks clock At Link Builder Key Map Change Written Equal Call Back Next Run Safe Price Nonempty More).
Qed.

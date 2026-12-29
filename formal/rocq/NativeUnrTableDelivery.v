From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelOrderedTable
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrCalls NativeUnrBufferMachine NativeUnrKernelMembers
  NativeUnrTableMachine NativeUnrTableSource NativeUnrTableCode NativeUnrTableLogic NativeUnrTableTree
  NativeUnrTableInsert NativeUnrTableMembers NativeUnrTableSites NativeUnrTableParked NativeUnrTableStored
  NativeUnrChoices NativeUnrTableSearch NativeUnrTableAgreement NativeUnrTableCompared NativeUnrTableTurns
  NativeUnrSpecialSource NativeUnrTableStack NativeUnrTableDispatch NativeUnrTableCallbacks NativeUnrTableQuestions
  NativeUnrTablePicked NativeUnrTablePickedWalk NativeUnrTablePickedPolicy NativeUnrTablePickedDivisions
  NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks NativeUnrTableRecorded.
From CppL Require NativeUnrTableBirth.
From CppL Require NativeUnrRun NativeUnrMarks NativeCxxDirected NativeCxxOrderBridge NativeCxxHeapLogic NativeCxxLogic
  ResourceCall NativeUnrBufferReturn
  NativeUnrBufferHost NativeUnrBufferSource NativeUnrBufferJoin NativeUnrBufferEndpoint.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation turning := NativeCxxOrderBridge.turning.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation runs_table E ctx := (walk cursor event (table_step E ctx)).
Local Abbreviation width ctx := (List.length (cells (original_tree ctx))).
Module B := NativeUnrBufferEndpoint.

(* On insertion the library consults again, after the physical write.
   Receipt reports the exact number of ticks for this second interval. *)
Definition posted (base : nat -> nat) b n :=
  match n with
  | 0 => base
  | S _ => finish_code base b
  end.

Lemma posted_before : forall base b n j, j < b ->
  posted base b n j = base j.
Proof.
  intros * Before. destruct n;[reflexivity|].
  unfold posted,finish_code. now rewrite (proj2 (Nat.ltb_lt _ _) Before).
Qed.

Lemma posted_quiet : forall E base b n M,
  settles (turning E (posted base b (digits n))) n (State M b) (State M (b + digits n)).
Proof.
  intros. eapply (finish_quiet E base). intros j Bound.
  unfold posted. destruct (digits n);[lia|reflexivity].
Qed.

Lemma last_posted : forall i t key c M ns b f, f = b + final_digits t ns ->
  forall u, last_consult i (posted u b (f - b)) t key c M ns b f.
Proof.
  intros * -> u. rewrite Nat.add_comm, Nat.add_sub, Nat.add_comm.
  destruct ns as [|[l x|l x|l x y|p|j a ds denial|j ds [e|]] [|extra rest]]; try exact I.
  apply posted_quiet.
Qed.

(* The comparison cursor precedes the writeback. Its answer already
   specifies all later turns, including any remaining clock ticks. *)
Lemma recorded_call : forall i x es z code cursor b ticks,
  cursor <= b ->
  through_call i x (table_reply i (posted (finish_code code cursor) b ticks)) es z ->
  through_call i x (table_reply i (finish_code code cursor)) es z.
Proof.
  intros * Before (_ & Led & Shift).
  assert (Same : forall j, table_reply i (finish_code code cursor) j =
    table_reply i (posted (finish_code code cursor) b ticks) j).
  { intros j. destruct ticks;[reflexivity|].
    assert (Read : finish_code code cursor j = finish_code (finish_code code cursor) b j).
    { unfold finish_code. destruct (Nat.ltb j b) eqn:Lt;[reflexivity|].
      apply Nat.ltb_ge in Lt. now rewrite (proj2 (Nat.ltb_ge j cursor) ltac:(lia)). }
    unfold table_reply,reply_at,posted. cbn [turning NativeCxxOrderBridge.turning turn].
    now rewrite <- Read. }
  split;[exact (proj1 (Shift _ (fun j _ => Same j)))|].
  split;[exact Led|]. intros pi Agree. apply Shift. intros j Time. now rewrite Agree,Same.
Qed.

Lemma search_answers : forall i n t M p q g c x ms y
  (Walk : picked_walk (actual i) (Auto (at_cell n)) t M p q g c x ms y)
  T rows pre ns qs last d u (sigma : nat -> nat),
  NoDup (cells t) -> NativeCxxLogic.below c M -> map_at T rows g (State M c) p ->
  ms = pre ++ noting ns -> script (Auto (at_cell n)) (cells t) pre qs last ->
  taken_script (actual i) u M (List.length (cells t)) p q g c qs last d ->
  let ctx := Context n t M p q g in
  exists es tau f, runs_table (actual i) ctx (InTable c sigma x) es (InTable f tau y) /\
    f <= d /\ forall b number, d <= b ->
    let code := collected (actual i) ctx (InTable c sigma x) es (turn (actual i)) in
    let plan := posted (finish_code code f) b number in
    taken_script (actual i) plan M (width ctx) p q g c qs last d.
Proof.
  intros i n t M p q g c x ms y Walk T rows pre ns qs last d u sigma Unique Low Mp Split Script Taken ctx.
  destruct (drawn_dialogue i u _ _ _ _ _ _ _ _ _ _ _ _ Walk I Unique Low Mp pre ns qs last d
    Split Script Taken sigma) as (es & _ & tau & Follow & _).
  destruct (collected_script i n _ _ _ _ _ _ _ _ _ Walk _ _ _ Unique Follow Low pre ns qs last d u
    Split Script Taken (turn (actual i)) (fun _ _ => eq_refl)) as (f & Run & Range & _ & Replay).
  exists es,tau,f. split;[exact Run|]. split;[exact (proj2 Range)|]. intros b number Bound code plan.
  apply Replay. intros j Time. apply posted_before. lia.
Qed.

(* Recover an allocation denial from the actual callback or table events.
   A failed comparator and the row acquisition are distinct causes. *)
Lemma followed_failure : forall i ks t M p q g c x ms y
  (Walk : picked_walk (actual i) ks t M p q g c x ms y) sigma es tau,
  followed i Walk sigma es tau -> forall err, storage_failure err = true ->
  ((exists a b, In (Refused a b err) ms) \/
   (exists j ds, In (Note (Acquired j ds (Some err))) ms /\ serve (actual i) j 0 ds = Some err)) ->
  exists j k ds, In (j,k,ds) (requests es) /\ serve (actual i) j k ds = Some err.
Proof.
  intros * Run. induction Run as [c x es ns y Steps Def sigma|c x es h a b k K z f r tail y Steps Def Cl Rank L R Le Typed
                  Pick More sigma body mid rest tau C Cost Later IH]; intros err Failure Why.
  - destruct Why as [(a & b & Found)|(j & ds & Found & Served)].
    + apply in_map_iff in Found as (n & Bad & _). discriminate.
    + apply in_map_iff in Found as (n & Same & Here). injection Same as ->.
      exists j,0,ds. split;[|exact Served]. unfold requests. rewrite (truns_questions _ _ _ _ _ _ Steps).
      apply in_flat_map. exists (Acquired j ds (Some err)). now split;[|left].
  - assert (Case : r = Thrown err \/
      ((exists a b, In (Refused a b err) tail) \/
       (exists j ds, In (Note (Acquired j ds (Some err))) tail /\ serve (actual i) j 0 ds = Some err))).
    { destruct Why as [(l & v & [Head|Inside])|(j & ds & [Head|Inside] & Served)].
      - destruct r;try discriminate. injection Head as _ _ ->. now left.
      - right. left. now exists l,v.
      - destruct r;discriminate.
      - right. right. now exists j,ds. }
    unfold requests. rewrite !flat_map_app.
    destruct Case as [Hit|Next].
    + destruct (Cost err Hit Failure) as (n & slot & ds & Used & Fail).
      exists n,slot,ds. split;[apply in_or_app;right;apply in_or_app;now left|exact Fail].
    + destruct (IH err Failure Next) as (n & slot & ds & Used & Fail).
      exists n,slot,ds. split;[apply in_or_app;right;apply in_or_app;now right|exact Fail].
Qed.

Lemma division_charge : forall i ks X t M p q g c x pre ns y
  (Walk : picked_walk (actual i) ks t M p q g c x (pre ++ noting ns) y) sigma es tau
  row N j res d t' M' g' b f r,
  followed i Walk sigma es tau -> search_result ks X t pre res ->
  division_change (actual i) t row p N j res d ns t' M' g' b f r ->
  charged (actual i) r (requests es).
Proof.
  intros * Follow Search Change err Raise Fail. subst r.
  apply (followed_failure _ _ _ _ _ _ _ _ _ _ _ Walk _ _ _ Follow err Fail).
  destruct res as [[l [|]]|ex];cbn [division_change] in Change.
  - destruct Change as (_ & _ & _ & Bad & _). discriminate.
  - destruct (serve (actual i) d 0 _) as [e|] eqn:Serve;
      destruct Change as (-> & _ & _ & Eq & _);[|discriminate].
    injection Eq as <-. right. do 2 eexists. split;[|exact Serve]. apply in_or_app. right. now left.
  - destruct Change as (_ & _ & _ & Eq & _). injection Eq as <-.
    destruct (refused_walks _ _ _ _ _ Search) as (ms & a & other & _ & _ & _ & -> & _).
    left. exists a,other. apply in_or_app. left. apply in_or_app. now right;left.
Qed.

Theorem recorded_division : forall i A n B m op j cq gq t dt key M c p g sigma k K own entry,
  let E := actual i in
  let v := Keys.enc_key key in
  let s := Site p cq (State A n) (State B m) op j in
  let y := invoked E sigma p v k K own entry in
  let start := (sigma,Running (Invoke 136 (division_args p key) k) K (State M c)) in
  table_in B cq gq t -> NativeCxxLogic.below m B -> (depth t < 2 ^ 28)%Z ->
  rows t = map division_row dt -> every Keys.key_fits dt -> Keys.key_fits key ->
  map_at T_divisions (rows t) g (State M c) p -> own_object p ->
  B.client_at i y start ->
  exists h r saved r' M' f tau es fs,
    let target := (tau, ends k K (State M' f) r') in
    let b := next (client h) in
    let back := response_point E tau own (at_clock saved b) k K r' (f - b) in
    let final := response_point E tau own (at_clock saved f) k K r' 0 in
    let w := waiting_for p cq g t v k K own entry in
    let plan := answers s y es in
    walk segment event segment_step (AtSite s y) es (AtClient (stored_at p cq h) back) /\
    receipt (AtSite s y) es (f - b) /\
    read_end w h r = Some (saved,r',f - b) /\
    walk B.point event non_table_step back (List.repeat Tick (f - b)) final /\
    through_call i start (table_reply i plan) fs target /\
    B.client_at i final target /\ requests fs = requests es /\ charged E r' (requests fs) /\ b <= f.
Proof.
  intros * Tb Bl Depth Rows Fit Key Mp Own Seen.
  pose proof (NativeUnrTableBirth.running_below _ _ _ _ _ _ _ _ Seen) as Low.
  destruct (divisions_run E [] A n B m op j cq gq t dt key M c p g TReturn []
             Tb Bl Depth Rows Fit Key Low Mp Own (turn E))
    as (pre & ns & res & d & qs & last & h & r & t' & M' & g' & f & r' & old &
        Res & Script & Pick & Walk & Auto & Table & Map & Hand & Change & Le & _).
  destruct (final_charge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change) as (Order & Time & _).
  pose proof (proj2 (proj1 (NoDup_cons_iff _ _) (proj1 (proj2 (proj2 Tb))))) as Unique.
  destruct (entering _ _ _ _ _ _ _ _ _ _ Seen) as (Tidy & View & Tags & _).
  pose proof (separate_map _ _ _ _ _ _ _ Tags Mp Own) as Free.
  pose proof (dispatch_exact E sigma p cq (State A n) (State B m) op j g t v k K own entry M c
    Mp Own View Free) as Send.
  pose proof (context_exact p cq A n B m op j gq t g key k K own entry M c Tb View) as Setup.
  assert (Apart : root p <> c) by
    (pose proof (NativeCxxLogic.fetch_root _ _ _ _ (map_fetch _ _ _ _ _ Mp) Low); lia).
  assert (Temp : NativeCxxLogic.below (S c) (held_key key c M)).
  { apply NativeCxxLogic.below_cons.
    - exact (NativeCxxLogic.below_later _ (S c) _ Low (Nat.le_succ_diag_r _)).
    - exact (Nat.lt_succ_diag_r _). }
  pose proof (fresh_map _ _ _ _ _ _ _ (Cell 0 v) (S c) Apart Mp) as Src.
  destruct (search_answers i n t _ _ _ _ _ _ _ _ Walk _ _ pre ns qs last d old sigma
    Unique Temp Src eq_refl Script (Pick old (fun _ _ => eq_refl))) as (first & picks & z & Initial & Cut & Replay).
  pose proof (answers_member s y _ _ _ _ _ _ _ _ _ _ _ Send Setup Initial) as Digest.
  set (b := next (client h)) in *.
  set (answer := answers s y (first ++ [exit_event r])).
  set (u := posted answer b (f - b)).
  assert (Taken : taken_script E u (held_key key c M) (List.length (cells t)) p (at_cell c) g (S c) qs last d).
  { unfold u,answer. rewrite Digest. exact (Replay b (f - b) Order). }
  destruct (scheduled_call i u t key n c M p g _ pre ns _ Walk qs last res d t' M' g' b f r'
             Unique Low Mp Own Res Script Taken Change (last_posted i t key c M ns b f Time answer) Map sigma)
    as (events & body & tau & Follow & Cost & Call).
  destruct (scheduled_invocation _ _ _ _ _ _ _ _ _ _ Call k K) as [Through Give].
  destruct (resume_call i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mp Own Change ltac:(lia)
               _ _ sigma tau k K Give own entry Seen) as (saved & Write & Moves & After & Last).
  pose proof (read_end_exact _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change Table Hand
                 own entry saved Write v k K) as End.
  assert (Return : forall rho, receive_site E rho (waiting_for p cq g t v k K own entry) (exit_state h r) =
    Some (stored_at p cq h,response_point E rho own (at_clock saved b) k K r' (f - b))).
  { intros rho. destruct r; cbn [receive_site exit_state]; unfold resume_site; rewrite End; reflexivity. }
  destruct (followed_driver _ _ _ _ _ _ _ _ _ _ _ Walk _ _ _ Unique Follow) as (clock & Run).
  pose proof (segment_complete _ _ _ _ _ _ first z picks h r Send Setup Initial _ _ (Return picks)) as Before.
  pose proof (segment_complete _ _ _ _ _ _ events clock tau h r Send Setup Run _ _ (Return tau)) as Path.
  pose proof (proj1 (one_receipt _ _ _ Before eq_refl _ _ Path eq_refl)) as Same.
  exists h,r,saved,r',M',f,tau,(events ++ [exit_event r]),(Action Control :: body).
  split;[exact Path|]. split.
  { rewrite <- Same. exact (receipt_member s y _ _ _ _ _ _ _ _ _ _ _ Send Setup Initial _ _ _ End). }
  split;[exact End|]. split;[exact Moves|].
  split.
  { unfold u,answer in Through. rewrite <- Same,Digest. rewrite Digest in Through.
    exact (recorded_call _ _ _ _ _ _ _ _ (Nat.le_trans _ _ _ Cut Order) Through). }
  split;[exact Last|].
  split;[exact (eq_trans (eq_sym Cost) (eq_sym (exit_requests events r 0)))|].
  split;[|lia]. change (charged E r' (requests body)). rewrite <- Cost.
  eapply division_charge;[exact Follow|exact Res|exact Change].
Qed.

From CppL Require Import NativeUnrTableRangeSteps NativeUnrTableLoan NativeUnrTableValuesClient.
From CppL Require NativeUnrTableValuesReceipt NativeUnrTableExecution NativeUnrTableEndpoint.
Module Host := NativeUnrTableEndpoint.

Lemma inserted_return : forall i init old origin first plan fs sigma own h k K M c result
    events s t back ticks,
  let last := response_point (actual i) sigma own h k K result 0 in
  let target := (sigma,ends k K (State M c) result) in
  let emitted := events ++ List.repeat Tick ticks in
  ready i -> B.observes i first origin ->
  reaches drawing reply event count (stepping i) old (begun i init) origin ->
  subscript first = false ->
  walk segment event segment_step (AtSite s first) events (AtClient t back) ->
  walk B.point event non_table_step back (List.repeat Tick ticks) last ->
  copy_cost (actual i) fs emitted ->
  through_call i origin (table_reply i plan) fs target ->
  B.client_at i last target -> charged (actual i) result (requests fs) ->
  Host.returns_to i (Host.outside false s first) emitted t last target.
Proof.
  intros * Ready (_ & Owed & Fit & _) Past NotLoan Run Wait Cost Call Seen Paid.
  assert (Path : physical_path first emitted last).
  { eapply physical_join;[eapply physical_member;exact Run|constructor;exact Wait]. }
  pose proof (NativeUnrTableValuesReceipt.refused_copy _ _ _ _ _ _ _
    emitted (course_runs _ _ _ _ _ _ _ (proj1 Call)) Cost) as Cause.
  pose proof (loan_member _ _ _ _ _ Run) as Loan.
  rewrite NotLoan in Loan.
  assert (Free : delivered false (AtClient t back) = false)
    by (cbn [delivered];destruct (snd (snd back));reflexivity).
  rewrite Free in Loan.
  pose proof (loan_join _ _ _ _ _ Loan (loan_client t _ _ _ Wait)) as Trace.
  eapply Host.resumed_run;[exact Ready| |exact Trace].
  eapply NativeUnrTableExecution.resume_trace;
    [exact Ready|exact Owed|exact Fit|exact Past|exact Path| |exact Cause|exact Call|exact Seen|exact Paid].
  exists [fs],[emitted]. cbn [List.concat]. rewrite !app_nil_r.
  split;[reflexivity|]. split;[reflexivity|]. constructor;[exact Cost|constructor].
Qed.

Theorem division_return : forall i A n B m op j cq gq t dt key M c p g sigma k K own entry init old,
  let E := actual i in
  let v := Keys.enc_key key in
  let s := Site p cq (State A n) (State B m) op j in
  let y := invoked E sigma p v k K own entry in
  let start := (sigma,Running (Invoke 136 (division_args p key) k) K (State M c)) in
  ready i -> B.observes i y start ->
  reaches drawing reply event count (stepping i) old (begun i init) start ->
  table_in B cq gq t -> NativeCxxLogic.below m B -> (depth t < 2 ^ 28)%Z ->
  rows t = map division_row dt -> every Keys.key_fits dt -> Keys.key_fits key ->
  map_at T_divisions (rows t) g (State M c) p -> own_object p ->
  exists h saved r M' f tau es fs,
    let target := (tau, ends k K (State M' f) r) in
    let b := next (client h) in
    let plan := answers s y es in
    let emitted := es ++ List.repeat Tick (f - b) in
    let last := response_point E tau own (at_clock saved f) k K r 0 in
    through_call i start (table_reply i plan) fs target /\
    receipt (AtSite s y) es (f - b) /\
    (let back := response_point E tau own (at_clock saved b) k K r (f - b) in
      walk segment event segment_step (AtSite s y) es (AtClient (stored_at p cq h) back) /\
      walk B.point event non_table_step back (List.repeat Tick (f - b)) last) /\
    requests fs = requests emitted /\ charged E r (requests emitted) /\
    Host.returns_to i (Host.outside false s y) emitted (stored_at p cq h) last target.
Proof.
  intros * Ready View Past Table Bl Depth Rows Fit Key Mp Own.
  assert (Client : B.client_at i y start).
  { destruct View as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  destruct (recorded_division i A n B m op j cq gq t dt key M c p g sigma k K own entry
    Table Bl Depth Rows Fit Key Mp Own Client) as (h & r & saved & r' & M' & f & tau & es & fs &
      Run & Due & _ & Wait & Call & Back & Same & Paid & Order).
  set (b := next (client h)) in *.
  assert (Rest : requests fs = requests (es ++ List.repeat Tick (f - b))).
  { rewrite Same. unfold requests. rewrite flat_map_app.
    replace (flat_map question (List.repeat Tick (f - b))) with (@nil request) by
      (generalize (f - b);intros l;induction l;[reflexivity|exact IHl]).
    now rewrite app_nil_r. }
  exists h,saved,r',M',f,tau,es,fs. split;[exact Call|]. split;[exact Due|]. split;[exact (conj Run Wait)|]. split;[exact Rest|].
  split;[rewrite Rest in Paid;exact Paid|].
  eapply inserted_return;[exact Ready|exact View|exact Past|reflexivity|exact Run|exact Wait| |exact Call|exact Back|exact Paid].
  exists (requests fs),[]. cbn [flat_map]. rewrite app_nil_r. exact (conj eq_refl (eq_sym Rest)).
Qed.

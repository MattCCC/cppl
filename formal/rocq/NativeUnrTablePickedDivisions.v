(* OrderedTable divisions_.try_emplace with a materialized key.
   Lift the picked source search through the real marked member and
   the physical caller. Keep the requests made by each individual
   execution through normal return and both causes of propagation. *)
From Stdlib Require Import List ZArith Bool Arith Lia String.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableSource
  NativeUnrTableCode NativeUnrTableLogic NativeUnrTableTree NativeUnrTableRead NativeUnrTableInsert
  NativeUnrTableMembers NativeUnrTableStored NativeUnrTableSites NativeUnrMachine NativeUnrLibrary
  NativeUnrChoices NativeUnrTableSearch NativeUnrTableAgreement NativeUnrTableCompared NativeUnrTableTurns
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableDispatch NativeUnrTableInsertCalls NativeUnrTableGrant
  NativeUnrTableStack NativeUnrTableCallbacks NativeUnrTableQuestions
  NativeUnrTablePicked NativeUnrTablePickedWalk NativeUnrTablePickedPolicy.
From CppL Require NativeUnrRun NativeCxxOrderBridge NativeCxxLogic NativeCxxHeapLogic NativeUnrBufferLogic NativeUnrRealize.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Open Scope prog_scope.
Local Abbreviation kernel_marks := NativeUnrRun.kernel_marks.
Local Abbreviation turning := NativeCxxOrderBridge.turning.
Local Abbreviation run_entry := NativeUnrRun.kernel_enter.
Local Abbreviation run_open := NativeUnrRun.kernel_open.
Local Abbreviation row_need T := ([Row (i_key T) (i_value T)]).

(* Allow the requests before a row operation to vary with the concrete
   execution. The silent setup, continued operation and teardown still
   use the existing exact-request lemmas. *)
Definition reports {A} E (m : prog A) s (P : list request -> Prop) t r : Prop :=
  forall k K, leads E run_entry run_open (fun es => P (requests es)) (Running (m k) K s) (ends k K t r).

Lemma silent_suffix : forall E x y z (P : list request -> Prop),
  leads E run_entry run_open (fun es => P (requests es)) x y ->
  goes E run_entry run_open [] y z ->
  leads E run_entry run_open (fun es => P (requests es)) x z.
Proof.
  intros E x y z P Begin Rest. eapply leads_trans; [exact Begin|exact Rest|].
  intros es fs Paid Quiet. unfold requests in *. rewrite flat_map_app, Quiet, app_nil_r. exact Paid.
Qed.

Lemma reports_next : forall E A B (m : prog A) (f : A -> prog B) s t a P u r,
  arrives E run_entry run_open m s [] t (Normal a) -> reports E (f a) t P u r ->
  reports E (sequel m f) s P u r.
Proof.
  intros E A B m f s t a P u r Before After k K. unfold sequel.
  eapply silent_prefix; [exact (Before _ K)|exact (After k K)].
Qed.

Definition request_suffix (P : list request -> Prop) (tail rs : list request) :=
  exists first, P first /\ rs = first ++ tail.

Lemma reports_then : forall E A B (m : prog A) (f : A -> prog B) s t a P rs u r,
  reports E m s P t (Normal a) -> arrives E run_entry run_open (f a) t rs u r ->
  reports E (sequel m f) s (request_suffix P rs) u r.
Proof.
  intros E A B m f s t a P rs u r Before After k K. unfold sequel.
  eapply leads_trans; [exact (Before _ K)|exact (After k K)|].
  intros es fs First Last. exists (requests es). split; [exact First|]. rewrite <- Last. apply flat_map_app.
Qed.

Lemma reports_cell : forall E A v (body : place -> prog A) s P c M d r,
  reports E (body (at_cell (next s))) (born v s) P (State ((next s,c) :: M) d) r ->
  reports E (with_cell v body) s P (State M d) r.
Proof.
  intros E A v body s P c M d r R k K. unfold with_cell.
  eapply silent_prefix; [eapply goes_begin; apply goes_here|].
  eapply silent_suffix; [exact (R _ _)|]. destruct r; cbn [ends].
  - apply goes_leave. apply goes_here.
  - apply goes_unwind. apply goes_here.
Qed.

Lemma reports_keyed : forall E A T kv a s key q s0 (body : rv -> place -> prog A) P s1 s2 r,
  key_given T kv a s key q s0 -> closes a s s1 s2 -> reports E (body key q) s0 P s1 r ->
  reports E (keyed kernel_layout (i_key T) a body) s P s2 r.
Proof.
  intros E A T kv a s key q s0 body P s1 s2 r G C Run.
  destruct a as [v|q'|q']; cbn [key_given closes keyed] in *.
  - destruct G as (Co & -> & -> & ->). destruct C as (c & M & d & -> & ->). rewrite Co.
    eapply reports_next; [apply arrives_done|]. exact (reports_cell _ _ kv _ s P c M d r Run).
  - destruct G as ((F & Ok & Ty) & -> & -> & ->). subst s2.
    eapply reports_next; [exact (arrives_load E run_entry run_open s q' kv F Ok)|]. rewrite Ty. exact Run.
  - destruct G as ((F & Ok & Ty) & -> & -> & ->). subst s2.
    eapply reports_next; [exact (arrives_load E run_entry run_open s q' kv F Ok)|]. rewrite Ty. exact Run.
Qed.

Lemma reports_table : forall E i u args s P t r, Marks.table_at kernel_marks i = Some u ->
  reports E (Text.table_program kernel_layout kernel_tables kernel_marks i u args) s P t r ->
  reports E (Invoke i args) s P t r.
Proof.
  intros E i u args s P t r Entry Body k K.
  eapply leads_next; [intro pick; reflexivity|]. cbn [step perform].
  rewrite (NativeUnrRun.kernel_tabled _ _ _ Entry).
  eapply silent_suffix; [exact (Body Return (Caller k :: K))|]. destruct r as [v|e]; cbn [ends].
  - refine (goes_step _ _ _ _ (Action Control) _ _ [] _ (goes_here _ _ _ _)). intros; reflexivity.
  - refine (goes_step _ _ _ _ (Action Unwind) _ _ [] _ (goes_here _ _ _ _)). intros; reflexivity.
Qed.

Theorem reports_ordered : forall E T o rows g s p i m args P t r,
  Marks.table_entry kernel_marks (Marks.Calls m) (Text.forms args) = Some i ->
  (m = "find" \/ m = "emplace" \/ m = "try_emplace") ->
  i_order T = Some o -> map_at T rows g s p ->
  reports E (Text.compared_method kernel_layout (key_order o) m p args) s P t r ->
  reports E (Invoke i (RLoc p :: args)) s P t r.
Proof.
  intros E T o rows g s p i m args P t r Entry Which Order Mp Body.
  eapply reports_table; [exact (Marks.table_entry_found _ _ _ _ Entry)|].
  unfold Text.table_program. rewrite Entry, Pos.eqb_refl.
  assert (Choose : Text.library_method kernel_layout (NativeCxxSemantics.functors kernel_tables) m (RLoc p) args =
                   Text.map_method kernel_layout (NativeCxxSemantics.functors kernel_tables) m (RLoc p) args)
    by (destruct Which as [->|[->| ->]]; reflexivity).
  rewrite Choose. unfold Text.map_method. cbn [located]. unfold Text.by_order.
  eapply reports_next; [exact (as_map_arrives _ _ _ _ _ _ _ _ Mp)|].
  cbn [fst]. rewrite Order. exact Body.
Qed.

(* No request invariance is needed on the searching prefix of a marked
   insertion. A raising comparison bypasses acquisition and construction. *)
Theorem reports_insert : forall E T o rows g s p m id a b kv key q s0 P s1 res tail s2 s3 r,
  insert_method m id -> i_order T = Some o -> map_at T rows g s p ->
  key_given T kv a s key q s0 -> closes a s s2 s3 ->
  reports E (find_row (key_order o) p (RLoc q) (List.length rows)) s0 P s1 res ->
  (match res with
   | Normal (i,there) => arrives E run_entry run_open
       (library_put T (key_order o) p key (obtain b) rows i there) s1 tail s2 r
   | Thrown e => tail = [] /\ s2 = s1 /\ r = Thrown e
   end) ->
  reports E (Invoke id [RLoc p; a; b]) s (request_suffix P tail) s3 r.
Proof.
  intros E T o rows g s p m id a b kv key q s0 P s1 res tail s2 s3 r Choice Order Map Given Cl Find Rest.
  eapply reports_ordered; [exact (insert_entry m id a b Choice)| |exact Order|exact Map|].
  - destruct Choice as [[-> _]|[-> _]]; now auto.
  - change (reports E (compared_emplace kernel_layout (key_order o) p a (obtain b)) s (request_suffix P tail) s3 r).
    unfold compared_emplace. eapply reports_next; [exact (as_map_arrives _ _ _ _ _ _ _ _ Map)|].
    cbv beta iota. eapply reports_keyed; [exact Given|exact Cl|]. destruct res as [[i there]|e].
    + eapply reports_then; [exact Find|]. rewrite library_put_is in Rest. exact Rest.
    + destruct Rest as (-> & -> & ->). intros k K. unfold sequel.
      eapply leads_weaken; [exact (Find _ K)|]. intros es Cost.
      exists (requests es). split; [exact Cost|symmetry; apply app_nil_r].
Qed.

Lemma reports_reaches : forall E A (m : prog A) s P t r, reports E m s P t r ->
  (forall rs, P rs -> charged E r rs) ->
  NativeUnrRealize.reaches E run_entry run_open
    (Some match r with Normal a => Returned t a | Thrown e => Raised t e end) m s.
Proof.
  intros E A m s P t [a|e] Run Pay k K.
  - exact (leads_comes _ _ _ _ _ _ (Run k K)).
  - eapply leads_weaken; [exact (Run k K)|]. intros es Cost Storage.
    destruct (Pay _ Cost e eq_refl Storage) as (d & i & ds & In & Sv).
    exists d,i,ds. exact (conj (asked_for es d i ds In) Sv).
Qed.

Lemma refused_last : forall ks X t ms e qs last, refused ks X t ms e -> script ks (cells t) ms qs last ->
  exists z, last = Some (z,e).
Proof.
  intros ks X t ms e qs [[z f]|] R S;
    destruct (refused_walks _ _ _ _ _ R) as (pre & a & b & _ & _ & _ & -> & _).
  - destruct S as (pre' & a' & b' & Eq & _). apply app_inj_tail in Eq as [_ End].
    injection End as _ _ <-. exists z. reflexivity.
  - apply Forall2_app_inv_l in S as (_ & ys & _ & Last & _).
    inversion Last as [|m z rest zs (l & v & x & y & Eq & _) _]. discriminate Eq.
Qed.

Lemma charged_trace : forall E M n p q g qs z e d c rs,
  search_trace E M n p q g c qs (Some (z,e)) d rs -> charged E (Thrown (A:=rv) e) rs.
Proof.
  intros E M n p q g qs z e d. induction qs as [|[a bit] qs IH]; intros c rs Trace.
  - destruct Trace as (es & Eq & Run & Paid). intros x Same S. injection Same as <-. exact (Paid e eq_refl S).
  - destruct Trace as (mid & first & rest & -> & _ & Tail). intros x Same S.
    destruct (IH _ _ Tail x Same S) as (b & i & ds & In & Sv).
    exists b,i,ds. split; [apply in_or_app; right; exact In|exact Sv].
Qed.

Lemma charged_refusal : forall E ks X t ms e qs last M p q g c d suffix rs,
  refused ks X t ms e -> script ks (cells t) ms qs last ->
  request_suffix (search_trace E M (List.length (cells t)) p q g c qs last d) suffix rs ->
  charged E (Thrown (A:=rv) e) rs.
Proof.
  intros E ks X t ms e qs last M p q g c d suffix rs R S (first & Trace & ->).
  destruct (refused_last _ _ _ _ _ _ _ R S) as [z ->]. intros x Same Storage.
  destruct (charged_trace _ _ _ _ _ _ _ _ _ _ _ _ Trace x Same Storage) as (b & i & ds & In & Sv).
  exists b,i,ds. split; [apply in_or_app; left; exact In|exact Sv].
Qed.

(* Each of the four physical stops selects a unique result and search
   clock in divisions_source. In particular a denial and a grant use
   the clock of the very request on that path. *)
Lemma same_descent : forall ks X t ms i f, descent ks X t ms i f ->
  forall j a, descent ks X t ms j a -> i = j /\ f = a.
Proof.
  intros ks X t ms i f D. induction D; intros j result R; inversion R; subst; try solve [split; reflexivity].
  all: match goal with
       | H : descent _ _ _ _ _ _ |- _ =>
         destruct (IHD _ _ H) as [-> ->]; split; reflexivity
       end.
Qed.

Lemma no_refusal : forall ks X t ms i f, descent ks X t ms i f ->
  forall e, refused ks X t ms e -> False.
Proof.
  intros ks X t ms i f D. induction D; intros e R; inversion R; subst; eapply IHD; eassumption.
Qed.

Lemma same_refusal : forall ks X t ms e, refused ks X t ms e ->
  notes_of ms = [] /\ forall f, refused ks X t ms f -> e = f.
Proof.
  intros ks X t ms e R. induction R.
  all: split; [try reflexivity; exact (proj1 IHR)|].
  all: intros f R'; inversion R'; subst; try reflexivity; eapply (proj2 IHR); eassumption.
Qed.

Lemma result_unique : forall ks X t ms r, search_result ks X t ms r ->
  notes_of ms = [] /\ forall r', search_result ks X t ms r' -> r = r'.
Proof.
  intros ks X t ms [[i [|]]|e] R; cbn [search_result] in R.
  - destruct R as (a & D). split; [exact (descent_records_nothing _ _ _ _ _ _ D)|].
    intros [[j [|]]|f] R'; cbn [search_result] in R'.
    + destruct R' as (b & D'). rewrite (proj1 (same_descent _ _ _ _ _ _ D _ _ D')). reflexivity.
    + discriminate (proj2 (same_descent _ _ _ _ _ _ D _ _ R')).
    + contradiction (no_refusal _ _ _ _ _ _ D _ R').
  - split; [exact (descent_records_nothing _ _ _ _ _ _ R)|].
    intros [[j [|]]|f] R'; cbn [search_result] in R'.
    + destruct R' as (a & D'). discriminate (proj2 (same_descent _ _ _ _ _ _ R _ _ D')).
    + rewrite (proj1 (same_descent _ _ _ _ _ _ R _ _ R')). reflexivity.
    + contradiction (no_refusal _ _ _ _ _ _ R _ R').
  - destruct (same_refusal _ _ _ _ _ R) as [No Same]. split; [exact No|].
    intros [[j [|]]|f] R'; cbn [search_result] in R'.
    + destruct R' as (a & D'). contradiction (no_refusal _ _ _ _ _ _ D' _ R).
    + contradiction (no_refusal _ _ _ _ _ _ R' _ R).
    + rewrite (Same f R'). reflexivity.
Qed.

Definition picked_stop ks X t ms y pre ns r d :=
  ms = pre ++ noting ns /\ search_result ks X t pre r /\
  (ns = [] /\ table_clock y = Some d \/ exists ds denial, ns = [Acquired d ds denial]).

Lemma same_search_stop : forall E ks X t M p q g c ms y pre ns r d,
  picked_stop ks X t ms y pre ns r d -> search_leads E ks t M p q g c pre r d ->
  forall xs notes res time, picked_stop ks X t ms y xs notes res time ->
    search_leads E ks t M p q g c xs res time.
Proof.
  intros E ks X t M p q g c ms y pre ns r d (-> & Res & Fin) Begin xs notes res time (Equal & R & End).
  destruct (result_unique _ _ _ _ _ Res) as [Quiet Same].
  assert (Mark : ns = notes).
  { apply (f_equal notes_of) in Equal. rewrite !notes_of_app, !notes_of_noting,
      Quiet, (proj1 (result_unique _ _ _ _ _ R)) in Equal. exact Equal. }
  subst notes. apply app_inv_tail in Equal. subst xs. rewrite <- (Same res R).
  assert (Time : d = time).
  { destruct Fin as [[-> F]|(ds & denial & ->)], End as [[Eq G]|(ds' & denial' & Eq')]; congruence. }
  subst time. exact Begin.
Qed.

(* Once no more marks can be emitted, every branch of opens is a
   physical execution with no more comparison calls. *)
Lemma quiet_finish : forall E T x (P : tconfig -> Prop), i_order T <> None ->
  opens E kernel_special T x (fun ms y => ms = [] /\ P y) ->
  exists es y, truns E kernel_special x es [] y /\ Forall defined es /\ P y.
Proof.
  intros E T x P Custom Run.
  destruct (opens_next _ _ _ _ _ Run Custom) as (es & ns & y & Steps & Def & Exit).
  destruct Exit as [[Quiet Done]|(o & a & b & k & K & h & _ & _ & Yes & _)].
  - destruct ns; [exists es,y; exact (conj Steps (conj Def Done))|discriminate].
  - destruct (opens_has_result _ _ _ _ _ (Yes (client h) true)) as (ms & z & Empty & _).
    apply app_eq_nil in Empty as [_ Bad]. discriminate.
Qed.

Lemma finish_walk : forall E ks t M p q g c x ms y,
  picked_walk E ks t M p q g c x ms y -> forall es z, truns E kernel_special y es [] z ->
  Forall defined es -> picked_walk E ks t M p q g c x ms z.
Proof.
  intros E ks t M p q g c x ms y Walk.
  induction Walk as [c x fs ns y Run Def|c x fs h a b k K z d r tail y Steps Def Clock Rank L R Le Typed Pick More IH];
    intros es last S Yes.
  - pose proof (truns_trans _ _ _ _ _ _ _ _ _ Run S) as All. rewrite app_nil_r in All.
    eapply WalkEnd; [exact All|apply Forall_app; exact (conj Def Yes)].
  - exact (WalkAsk _ _ _ _ _ _ _ _ _ fs h a b k K z d r tail last Steps Def Clock Rank L R Le Typed Pick
               (IH _ _ S Yes)).
Qed.

Lemma pop_walk : forall E ks t M p q g c x ms C A n B op j v n2 k K r,
  picked_walk E ks t M p q g c x ms
    (lands (fun a => TLeave (TReturn a)) (TAutomatic n :: TCaller k :: K)
      (HStore C (State ((n,v) :: A) n2) B op j) r) ->
  picked_walk E ks t M p q g c x ms (lands k K (HStore C (State A n2) B op j) r).
Proof.
  intros E ks t M p q g c x ms C A n B op j v n2 k K r Walk.
  destruct r as [a|e]; cbn [lands] in *.
  - refine (finish_walk _ _ _ _ _ _ _ _ _ _ _ Walk [Action Destroy; Action Control] _ _ _).
    + refine (TNext E kernel_special _ _ _ _ [] _ _ _).
      * cbn [tstep tperform]. rewrite NativeUnrBufferLogic.popped_top. reflexivity.
      * refine (TNext E kernel_special _ _ _ _ [] _ _ (TRest _ _ _)). reflexivity.
    + repeat constructor.
  - refine (finish_walk _ _ _ _ _ _ _ _ _ _ _ Walk [Action Destroy; Action Unwind] _ _ _).
    + refine (TNext E kernel_special _ _ _ _ [] _ _ _).
      * cbn [tstep tunwind]. rewrite NativeUnrBufferLogic.popped_top. reflexivity.
      * refine (TNext E kernel_special _ _ _ _ [] _ _ (TRest _ _ _)). reflexivity.
    + repeat constructor.
Qed.

(* No change to the rows on a hit or exception. A miss makes exactly
   one acquisition. After a successful insertion the source also reads
   the final quiet digits, past the last physical client clock. *)
Definition division_change E t row p M g (res : ending (nat * bool)) d ns t' M' g' client_time f r' :=
  let same := t' = t /\ M' = M /\ g' = g in
  match res with
  | Normal (i,true) =>
      ns = [] /\ client_time = d /\ f = d /\ r' = Normal (put_answer (stamped g p) i false) /\ same
  | Thrown e => ns = [] /\ client_time = d /\ f = d /\ r' = Thrown e /\ same
  | Normal (i,false) =>
      let denial := serve E d 0 (row_need T_divisions) in
      ns = [Acquired d (row_need T_divisions) denial] /\ client_time = S d /\
      match denial with
      | Some e => f = S d /\ r' = Thrown e /\ same
      | None => f = S d + digits (List.length (cells t)) /\
          r' = Normal (put_answer (stamped (S g) p) i true) /\ g' = S g /\
          (exists b, cells t' = insert_at i b (cells t)) /\ rows t' = insert_at i row (rows t) /\
          assign true M p (map_value T_divisions (rows t')) = Some M'
      end
  end.

Definition division_complete E A n cq gq t key M c p g x k K base :=
  let kv := Keys.enc_key key in
  let ks := Auto (at_cell n) in
  let L := (c,Cell 0 kv) :: M in
  let count := List.length (cells t) in
  exists pre ns res d qs last h r t' M' g' f r' u,
    search_result ks (eq (Some kv)) t pre res /\
    script ks (cells t) pre qs last /\
    (forall plan, inside (S c) d u plan -> taken_script E plan L count p (at_cell c) g (S c) qs last d) /\
    picked_walk E ks t L p (at_cell c) g (S c) x (pre ++ noting ns) (lands k K h r) /\
    memory (autos h) = A /\ table_in (memory (blocks h)) cq gq t' /\
    map_at T_divisions (rows t') g' (State M' f) p /\ ends_alike t' (stamped g' p) r r' /\
    division_change E t (division_row key) p M g res d ns t' M' g' (next (client h)) f r' /\
    S c <= d /\ outside (S c) f base u /\ inside d (next (client h)) base u /\
    alike E (turning E u) /\
    forall v, inside c f u v ->
    reports (turning E v) (Invoke 136 [RLoc p; RVal kv; RVal (VBool true)]) (State M c)
      (request_suffix (search_trace E L count p (at_cell c) g (S c) qs last d) (wanted ns)) (State M' f) r' /\
    NativeUnrRealize.reaches (turning E v) run_entry run_open
      (Some (NativeUnrTableStack.returned (State M' f) r'))
      (Invoke 136 [RLoc p; RVal kv; RVal (VBool true)]) (State M c).

Lemma reports_turns : forall E u A (m : prog A) s P t r, reports (turning E u) m s P t r ->
  forall v, inside (next s) (next t) u v -> reports (turning E v) m s P t r.
Proof.
  intros E u A m s P t r Run v Same k K. destruct r;
    apply (proj2 (proj2 (segment_turns E _ _ u _ _ _ (Run k K) (fun F => F)))); exact Same.
Qed.

(* Assemble the two returns around the selected search. The remaining
   exact trace is empty on hit or throw, and one row request on miss. *)
Lemma division_report : forall E u t M c kv p g P d res ns left M' f r',
  map_at T_divisions (rows t) g (State M c) p ->
  key_given T_divisions kv (RVal kv) (State M c) (RMove (at_cell c)) (at_cell c) (born kv (State M c)) ->
  reports (turning E u) (find_row (key_order C_TypedTermOrder) p (RLoc (at_cell c)) (List.length (cells t)))
    (born kv (State M c)) P (State ((c,Cell 0 kv) :: M) d) res ->
  (match res with
   | Normal (i,there) => arrives (turning E u) run_entry run_open
       (library_put T_divisions (key_order C_TypedTermOrder) p (RMove (at_cell c)) (obtain (RVal (VBool true)))
         (rows t) i there) (State ((c,Cell 0 kv) :: M) d) (wanted ns) (State ((c,left) :: M') f) r'
   | Thrown e => wanted ns = [] /\ State ((c,left) :: M') f = State ((c,Cell 0 kv) :: M) d /\ r' = Thrown e
   end) ->
  (forall rs, request_suffix P (wanted ns) rs -> charged E r' rs) ->
  forall v, inside c f u v ->
    reports (turning E v) (Invoke 136 [RLoc p; RVal kv; RVal (VBool true)]) (State M c)
      (request_suffix P (wanted ns)) (State M' f) r' /\
    NativeUnrRealize.reaches (turning E v) run_entry run_open
      (Some (NativeUnrTableStack.returned (State M' f) r'))
      (Invoke 136 [RLoc p; RVal kv; RVal (VBool true)]) (State M c).
Proof.
  intros E u t M c kv p g P d res ns left M' f r' Mp G Body End Paid v In.
  assert (Go : reports (turning E v) (Invoke 136 [RLoc p; RVal kv; RVal (VBool true)]) (State M c)
                 (request_suffix P (wanted ns)) (State M' f) r').
  { eapply (reports_turns E u _ _ (State M c) _ (State M' f)); [|exact In].
    eapply (reports_insert (turning E u) T_divisions C_TypedTermOrder (rows t) g (State M c) p
            "try_emplace" 136 _ _ kv _ _ _ P _ res _ (State ((c,left) :: M') f));
    [right; split; reflexivity|reflexivity|exact Mp|exact G| | |exact End].
    - exists left,M',f. split; reflexivity.
    - rewrite rows_cells. exact Body. }
  split; [exact Go|]. exact (reports_reaches _ _ _ _ _ _ _ Go Paid).
Qed.

(* Finish the precise insert_stop produced by the walk, including both
   returns around its key temporary. *)
Lemma finish_divisions : forall E A n B m op j cq gq t key M c p g x k K ms y base,
  table_in B cq gq t -> NativeCxxLogic.below m B ->
  map_at T_divisions (rows t) g (State M c) p -> own_object p -> root p <> c ->
  let kv := Keys.enc_key key in
  let ks := Auto (at_cell n) in
  let L := (c,Cell 0 kv) :: M in
  key_given T_divisions kv (RVal kv) (State M c) (RMove (at_cell c)) (at_cell c) (born kv (State M c)) ->
  insert_stop E T_divisions ((n, Cell 0 kv) :: A) (S n) B m op j ks (eq (Some kv)) cq gq t
    (HMove ks) (HVal (VBool true)) (fun a => TLeave (TReturn a)) (TAutomatic n :: TCaller k :: K) ms y ->
  picked_walk E ks t L p (at_cell c) g (S c) x ms y ->
  (forall pre ns res d, picked_stop ks (eq (Some kv)) t ms y pre ns res d ->
    search_leads E ks t L p (at_cell c) g (S c) pre res d) ->
  division_complete E A n cq gq t key M c p g x k K base.
Proof.
  intros E A n B m op j cq gq t [[w s] v] M c p g x k K ms y base Tb Bl Mp Own Apart kv ks L Given Stop Walk Select.
  destruct Stop as [ms i a D n2 Found _ _|ms e D n2 Failed _ _|ms i D n2 e Miss _ Sv _|
                    ms i D J1 n2 k1 K1 Miss Sv HJ _ _ Asc].
  - assert (Res : search_result ks (eq (Some kv)) t ms (Normal (i,true))) by (exists a; exact Found).
    destruct (Select ms [] _ (next D) (conj (eq_sym (app_nil_r _)) (conj Res (or_introl (conj eq_refl eq_refl)))))
      as (qs & last & Script & Le & Policy).
    destruct (Policy base) as (u & Out & Use). destruct (Use u (fun _ _ => eq_refl)) as [_ Find].
    set (r := Normal (HVal (emplaced (Some (at_cell a)) 0))).
    exists ms,[],(Normal (i,true)),(next D),qs,last,(HStore D (State A n2) (State B m) op j),r,
      t,M,g,(next D),(Normal (put_answer (stamped g p) i false)),u.
    split; [exact Res|]. split; [exact Script|].
    split; [intros plan Same; exact (proj1 (Use plan Same))|]. split.
    + change (noting []) with (@nil mark). rewrite app_nil_r.
      exact (pop_walk _ _ _ _ _ _ _ _ _ _ D A n _ _ _ (Cell 0 kv) n2 k K r Walk).
    + split; [reflexivity|]. split; [exact Tb|]. split; [exact (map_clock _ _ _ _ _ _ Mp)|].
      split; [exact (proj1 (put_handed _ _ _ _ (descent_here _ _ _ _ _ _ Found)))|].
      split; [repeat split; reflexivity|]. split; [exact Le|]. split; [exact Out|].
      split; [intros z Z; cbn [client next] in Z; lia|].
      split; [intros op' i' ds; reflexivity|].
      eapply (division_report E u t M c kv p g _ (next D) (Normal (i,true)) [] (Cell 0 kv));
        [exact Mp|exact Given|exact Find| |intros rs _ a' Bad; discriminate].
      apply library_put_there. destruct Mp as (z & At & Rest). exists z. split; [|exact Rest].
      cbn [memory]. rewrite NativeCxxHeapLogic.lookup_cons_ne by exact Apart. exact At.
  - assert (Res : search_result ks (eq (Some kv)) t ms (Thrown e)) by exact Failed.
    destruct (Select ms [] _ (next D) (conj (eq_sym (app_nil_r _)) (conj Res (or_introl (conj eq_refl eq_refl)))))
      as (qs & last & Script & Le & Policy).
    destruct (Policy base) as (u & Out & Use). destruct (Use u (fun _ _ => eq_refl)) as [_ Find].
    exists ms,[],(Thrown e),(next D),qs,last,(HStore D (State A n2) (State B m) op j),(Thrown e),
      t,M,g,(next D),(Thrown e),u.
    split; [exact Res|]. split; [exact Script|].
    split; [intros plan Same; exact (proj1 (Use plan Same))|]. split.
    + change (noting []) with (@nil mark). rewrite app_nil_r.
      exact (pop_walk _ _ _ _ _ _ _ _ _ _ D A n _ _ _ (Cell 0 kv) n2 k K (Thrown e) Walk).
    + split; [reflexivity|]. split; [exact Tb|]. split; [exact (map_clock _ _ _ _ _ _ Mp)|].
      split; [reflexivity|]. split; [repeat split; reflexivity|]. split; [exact Le|]. split; [exact Out|].
      split; [intros z Z; cbn [client next] in Z; lia|].
      split; [intros op' i' ds; reflexivity|].
      eapply (division_report E u t M c kv p g _ (next D) (Thrown e) [] (Cell 0 kv));
        [exact Mp|exact Given|exact Find|repeat split; reflexivity|].
      intros rs Cost. exact (charged_refusal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Failed Script Cost).
  - assert (Res : search_result ks (eq (Some kv)) t ms (Normal (i,false))) by exact Miss.
    set (ns := [Acquired (next D) (row_need T_divisions) (Some e)]).
    destruct (Select ms ns _ (next D) (conj eq_refl (conj Res (or_intror
      (ex_intro _ (row_need T_divisions) (ex_intro _ (Some e) eq_refl)))))) as (qs & last & Script & Le & Policy).
    destruct (Policy base) as (u & Out & Use). destruct (Use u (fun _ _ => eq_refl)) as [_ Find].
    exists ms,ns,(Normal (i,false)),(next D),qs,last,(HStore (tick D) (State A n2) (State B m) op j),(Thrown e),
      t,M,g,(S (next D)),(Thrown e),u.
    split; [exact Res|]. split; [exact Script|].
    split; [intros plan Same; exact (proj1 (Use plan Same))|]. split.
    + exact (pop_walk _ _ _ _ _ _ _ _ _ _ (tick D) A n _ _ _ (Cell 0 kv) n2 k K (Thrown e) Walk).
    + split; [reflexivity|]. split; [exact Tb|]. split; [exact (map_clock _ _ _ _ _ _ Mp)|].
      split; [reflexivity|]. split; [unfold division_change; rewrite Sv; repeat split; reflexivity|].
      split; [exact Le|]. split; [intros j' L'; apply Out; lia|].
      split; [intros z Z; apply Out; lia|]. split; [intros op' i' ds; reflexivity|].
      eapply (division_report E u t M c kv p g _ (next D) (Normal (i,false)) ns (Cell 0 kv));
        [exact Mp|exact Given|exact Find| |].
      * exact (library_put_refused (turning E u) run_entry run_open T_divisions (key_order C_TypedTermOrder)
               p (RMove (at_cell c)) (obtain (RVal (VBool true))) (rows t) i (State L (next D)) e Sv).
      * intros rs (first & _ & ->) exception Eq Storage. injection Eq as <-.
        exists (next D),0,(row_need T_divisions). split; [apply in_or_app; right; now left|exact Sv].
  - assert (Res : search_result ks (eq (Some kv)) t ms (Normal (i,false))) by exact Miss.
    set (ns := [Acquired (next D) (row_need T_divisions) None]).
    destruct (Select ms ns _ (next D) (conj eq_refl (conj Res (or_intror
      (ex_intro _ (row_need T_divisions) (ex_intro _ None eq_refl)))))) as (qs & last & Script & Le & Policy).
    set (before := S (next D)). set (after := before + digits (List.length (cells t))).
    set (left := (c,Cell 0 (moved_from kv))). set (row := division_row (w,s,v)).
    set (answer := Normal (put_answer (stamped (S g) p) i true)).
    destruct (quiet_digits E (List.length (cells t)) (left :: M) before base) as (quiet & Oq & Quiet).
    destruct (Policy quiet) as (u & Out & Use). destruct (Use u (fun _ _ => eq_refl)) as [_ Find].
    assert (St : settles (turning E u) (List.length (cells t)) (State (left :: M) before) (State (left :: M) after)).
    { apply Quiet. intros z R. apply Out. unfold before in R. lia. }
    destruct (divisions_put_agrees E (turning E u) run_entry run_open B m cq gq t [] (S n) i
                (fun a => TLeave (TReturn a)) (TAutomatic n :: TCaller k :: K) J1 n n2 k1 K1 (tick D) A op j 0
                w s v (key_order C_TypedTermOrder) g c 0 M before p (State (left :: M) after)
                Asc Tb Bl (descent_rank _ _ _ _ _ _ Miss eq_refl) HJ (map_clock _ _ _ _ _ before Mp) Own Apart St)
      as (M' & As & Lib & Txt).
    set (stop := TRunning (row_of false T_divisions (HMove ks) [HVal (VBool true)] k1) K1
          (HStore (tick D) (State (J1 ++ (n,Cell 0 kv) :: A) n2) (State B m) op j)).
    set (stored := fun Bs r => exists t' b, table_in (memory Bs) cq gq t' /\
         cells t' = insert_at i b (cells t) /\ rows t' = insert_at i row (rows t) /\
         ends_alike t' (stamped (S g) p) r answer).
    assert (Run : opens E kernel_special T_divisions stop
      (fun marks y => exists h r, y = lands k K h r /\ memory (autos h) = A /\
         marks = [] /\ client h = tick D /\ stored (blocks h) r)).
    { apply (leave_insert_temporary E T_divisions stop n A k K
             (fun marks D' Bs r => marks = [] /\ D' = tick D /\ stored Bs r)).
      eapply opens_mono; [exact Txt|].
      intros marks y (h & r & -> & -> & Client & Mem & End). destruct r as [value|e]; [|contradiction].
      destruct End as (t' & b & Table & Cells & Sh & _ & _ & _ & Iter).
      exists h,(Normal value),(Cell 0 (moved_from kv)). split; [reflexivity|]. split; [exact Mem|].
      split; [reflexivity|]. split; [exact Client|]. exists t',b. split; [exact Table|]. split; [exact Cells|].
      split; [symmetry; exact (proj1 (shown_plain _ _ _) Sh)|exact Iter]. }
    assert (Short : opens E kernel_special T_divisions stop
      (fun marks y => marks = [] /\ exists h r, y = lands k K h r /\ memory (autos h) = A /\
         client h = tick D /\ stored (blocks h) r)).
    { eapply opens_mono; [exact Run|]. intros marks y (h & r & Land & Au & Empty & Rest).
      split; [exact Empty|]. exists h,r. exact (conj Land (conj Au Rest)). }
    destruct (quiet_finish E T_divisions stop _ ltac:(discriminate) Short) as
      (es & y & Steps & Def & h & r & -> & Auto & Client & t' & b & Table & Cells & Rows & End).
    exists ms,ns,(Normal (i,false)),(next D),qs,last,h,r,t',M',(S g),after,answer,u.
    split; [exact Res|]. split; [exact Script|].
    split; [intros plan Same; exact (proj1 (Use plan Same))|]. split.
    + exact (finish_walk _ _ _ _ _ _ _ _ _ _ _ Walk _ _ Steps Def).
    + split; [exact Auto|]. split; [exact Table|]. split.
      * rewrite Rows. destruct (map_written _ _ _ _ _ Mp Own (insert_at i row (rows t))) as (N & Update & New).
        assert (Same : Some M' = Some N).
        { transitivity (assign true M p (map_value T_divisions (insert_at i row (rows t))));
            [symmetry; exact As|exact Update]. }
        injection Same as <-. apply New.
      * split; [exact End|]. split.
        -- unfold division_change. rewrite Sv, Client. split; [reflexivity|]. split; [reflexivity|].
           split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exists b; exact Cells|].
           split; [exact Rows|]. rewrite Rows. exact As.
        -- split; [exact Le|]. split.
           ++ intros z Outside. unfold after,before in Outside. unfold before in Oq. rewrite Out,Oq by lia. reflexivity.
           ++ split.
              ** rewrite Client. intros z R. cbn [next tick] in R. unfold before in Oq. rewrite Out,Oq by lia. reflexivity.
              ** split; [intros op' i' ds; reflexivity|].
                 eapply (division_report E u t M c kv p g _ (next D) (Normal (i,false)) ns (snd left));
                   [exact Mp|exact Given|exact Find| |intros rs _ a' Bad; discriminate].
                 exact (library_put_granted (turning E u) run_entry run_open T_divisions (key_order C_TypedTermOrder)
                          p (RMove (at_cell c)) (obtain (RVal (VBool true))) (rows t) i (State L (next D)) []
                          (State (left :: M') after) answer Sv Lib).
Qed.

(* Entry through return to the two caller stacks. The selected turns
   and physical endpoints work for every evaluation order. *)
Theorem divisions_run : forall E C A n B m op j cq gq t dt key M c p g k K,
  table_in B cq gq t -> NativeCxxLogic.below m B -> (depth t < 2 ^ 28)%Z ->
  rows t = map division_row dt -> every Keys.key_fits dt -> Keys.key_fits key ->
  NativeCxxLogic.below c M -> map_at T_divisions (rows t) g (State M c) p -> own_object p ->
  let kv := Keys.enc_key key in
  let x := TRunning (TCall false T_divisions 136 [HLoc (Slot (at_cell cq)); HVal kv; HVal (VBool true)] k) K
             (HStore (State C (S c)) (State A n) (State B m) op j) in
  forall base, division_complete E A n cq gq t key M c p g x k K base.
Proof.
  intros E C A n B m op j cq gq t dt key M c p g k K Table Bl Depth Rows Fit Key Low Mp Own kv x base.
  destruct (divisions_source E C A n B m op j cq gq t dt key M c p g k K Table Depth Rows Fit Key Low Mp)
    as (Given & ms & y & Stop & Walk & pre & ns & res & d & Split & Result & Final & Replay).
  assert (Apart : root p <> c) by
    (pose proof (NativeCxxLogic.fetch_root _ _ _ _ (map_fetch _ _ _ _ _ Mp) Low); lia).
  exact (finish_divisions E A n B m op j cq gq t key M c p g x k K ms y base Table Bl Mp Own Apart Given Stop Walk
           (same_search_stop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (conj Split (conj Result Final)) Replay)).
Qed.

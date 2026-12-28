(* The comparison steps of a physical divisions_.try_emplace call.
   At TAsk the table yields to the captured comparator on its two
   current arguments. Its remaining picks resume the table. The
   marked library invocation follows on the selected platform with
   the same sequence of requests and the same remaining picks. *)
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
  NativeUnrTablePickedHost NativeUnrTableProjection.
From CppL Require NativeUnrRun NativeUnrMarks NativeCxxDirected NativeCxxOrderBridge NativeCxxHeapLogic NativeCxxLogic
  ResourceCall NativeUnrBufferReturn
  NativeUnrBufferHost NativeUnrBufferSource NativeUnrBufferJoin NativeUnrBufferEndpoint.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation turning := NativeCxxOrderBridge.turning.
Local Abbreviation run_entry := NativeUnrRun.kernel_enter.
Local Abbreviation run_open := NativeUnrRun.kernel_open.


Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation follows i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation scheduled i u := (follows i (table_reply i u)).
Local Abbreviation real i := (follows i (reply_at (actual i))).

Lemma scheduled_step : forall i u sigma x e y,
  step (turning (actual i) u) run_entry run_open (sigma 0) x = Some (e,y) ->
  forall es z, scheduled i u (rest_of x sigma,y) es z -> scheduled i u (sigma,x) (e :: es) z.
Proof.
  intros i u sigma x e y Step es z Rest. eapply NativeUnrAdaptive.Go; [|exact Rest].
  unfold stepping. rewrite pace_on. cbn [fst snd]. rewrite same_entered, same_opened, reply_table, Step. reflexivity.
Qed.

Lemma scheduled_next : forall i u sigma x e y,
  arranges x = false -> step (turning (actual i) u) run_entry run_open (sigma 0) x = Some (e,y) ->
  forall es z, scheduled i u (sigma,y) es z -> scheduled i u (sigma,x) (e :: es) z.
Proof.
  intros i u sigma x e y Quiet Step es z Rest. eapply scheduled_step; [exact Step|].
  unfold rest_of. rewrite Quiet. exact Rest.
Qed.

Lemma real_runs : forall i sigma x es tau y, real i (sigma,x) es (tau,y) ->
  runs (actual i) run_entry run_open x es y.
Proof.
  intros i sigma x es tau y Run. pose proof (course_runs _ _ _ _ _ _ _ Run) as R.
  rewrite same_entered,same_opened in R. exact R.
Qed.

(* Draw only the picks actually consumed by the comparator. The old
   picked_comparison identifies its endpoint even when two executions
   make different requests. *)
Lemma drawn_callback : forall i M c n p q g z d r h a b,
  NativeCxxLogic.below c M ->
  key_at_both h a M (fst (row_places g p q z)) -> key_at_both h b M (snd (row_places g p q z)) ->
  picked_comparison (actual i) M c n p q g z d r ->
  forall sigma, exists es tau,
    real i (sigma,callback (fst (row_places g p q z)) (snd (row_places g p q z)) (State M (c + code_width n)))
      es (tau,answer r (State M d)) /\ charged (actual i) r (requests es).
Proof.
  intros i M c n p q g z d r h a b Low (v & V & _ & L) (w & W & _ & R) (plan & _ & _ & Pick) sigma.
  destruct (comparator_runs (actual i) M (c + code_width n) _ _ v w
             (NativeCxxLogic.below_later _ _ _ Low (Nat.le_add_r _ _)) L R V W) as (d' & r' & _ & _ & Run).
  destruct (Pick (fun _ => 0) 0) as (seen & Draw & _).
  destruct (leads_ends _ _ _ _ _ _ Run _ _ (drawn_runs _ _ _ _ _ _ _ _ Draw)) as [Eq _].
  assert (Same : d = d' /\ r = r').
  { destruct r as [[]|e],r' as [[]|e']; try discriminate Eq; injection Eq; intros; subst; split; reflexivity. }
  destruct Same as [<- <-].
  exact (leads_course i (reply_at (actual i)) _ _ _ Run sigma).
Qed.

Definition question_body i u M n p q c z d r sigma body tau :=
  named (turning (actual i) u) n (State M c) = Some z /\
  forall k K, scheduled i u
    (sigma,Running (row_call p q z k) K (State M (c + code_width n)))
    (Action Access :: Action Control :: body) (tau, ends k K (State M d) r).

Lemma scheduled_body : forall i u M n p q g c z d r sigma body tau T rows,
  map_at T rows g (State M c) p ->
  taken_comparison (actual i) u M n p q g c z d r ->
  real i (sigma,callback (fst (row_places g p q z)) (snd (row_places g p q z)) (State M (c + code_width n)))
    body (tau,answer r (State M d)) ->
  question_body i u M n p q c z d r sigma body tau.
Proof.
  intros i u M n p q g c z d r sigma body tau T rows Mp (Name & Window & _) Draw.
  assert (Safe : ~ lost (tau,answer r (State M d))) by (intros [Bad|Bad]; destruct r; discriminate).
  assert (Back : scheduled i u
    (sigma,callback (fst (row_places g p q z)) (snd (row_places g p q z)) (State M (c + code_width n)))
    body (tau,answer r (State M d))).
  { apply (proj2 (proj2 (course_interval _ _ _ _ _ Draw Safe))). intros j L.
    unfold table_reply, reply_at. cbn [NativeCxxOrderBridge.turning turn].
    rewrite Window; [reflexivity|destruct r; exact L]. }
  split; [exact Name|]. intros k K.
  pose proof (proj1 (suspend_course _ _ _ _ _ Back Safe (on_reply k) K)) as Whole.
  unfold under_caller in Whole. cbn [fst snd] in Whole. rewrite deliver_reply in Whole.
  eapply scheduled_next; [reflexivity|exact (preparing_call _ T rows g _ p q z k K _
      (map_clock _ _ _ _ _ (c + code_width n) Mp))|].
  eapply scheduled_next; [reflexivity|reflexivity|exact Whole].
Qed.

(* Strengthen the event projection on the given physical walk. Only
   a suspended TAsk enters the source machine. All other steps leave
   the stream alone, including the final return or unwind. *)
Inductive followed (i : invocation) {ks t M p q g} : forall {c x ms y},
  picked_walk (actual i) ks t M p q g c x ms y -> (nat -> nat) -> list event -> (nat -> nat) -> Prop :=
| FollowEnd : forall c x es ns y Steps Def sigma,
    followed i (WalkEnd _ ks t M p q g c x es ns y Steps Def) sigma es sigma
| FollowAsk : forall c x es h a b k K z d r tail y Steps Def Cl Rank L R Le Typed Pick More sigma body mid rest tau,
    real i (sigma,callback (fst (row_places g p q z)) (snd (row_places g p q z))
          (State M (c + code_width (List.length (cells t))))) body (mid,answer r (State M d)) ->
    charged (actual i) r (requests body) ->
    followed i More mid rest tau ->
    followed i (WalkAsk _ ks t M p q g c x es h a b k K z d r tail y Steps Def Cl Rank L R Le Typed Pick More)
      sigma (es ++ body ++ rest) tau.

Lemma followed_emitted : forall i ks t M p q g c x ms y
  (Walk : picked_walk (actual i) ks t M p q g c x ms y) sigma es tau,
  followed i Walk sigma es tau -> emitted Walk es.
Proof.
  intros i ks t M p q g c x ms y Walk sigma es tau F.
  induction F as [c x es ns y Steps Def sigma|c x es h a b k K z d r tail y Steps Def Cl Rank L R Le Typed
                  Pick More sigma body mid rest tau C Cost Later IH].
  - constructor.
  - econstructor; [exact (real_runs _ _ _ _ _ _ C)|exact IH].
Qed.

(* The continuation of a search between consecutive consultations.
   Mid is the stream actually left at return, including the case in
   which the last comparison raises. *)
Inductive dialogue i u M n p q :
  nat -> list (row_question * bool) -> option (row_question * exception_kind) -> nat ->
  (nat -> nat) -> list request -> (nat -> nat) -> Prop :=
| NoMore : forall c d sigma, settles (turning (actual i) u) n (State M c) (State M d) ->
    dialogue i u M n p q c [] None d sigma [] sigma
| LastFailed : forall c z d e sigma body tau,
    question_body i u M n p q c z d (Thrown e) sigma body tau ->
    dialogue i u M n p q c [] (Some (z,e)) d sigma (requests body) tau
| NextQuestion : forall c z a d qs last f sigma body mid rest tau,
    question_body i u M n p q c z d (Normal a) sigma body mid ->
    dialogue i u M n p q d qs last f mid rest tau ->
    dialogue i u M n p q c ((z,a) :: qs) last f sigma (requests body ++ rest) tau.

Lemma answered_at : forall E u M n p q g c z d r h a b f,
  NativeCxxLogic.below c M ->
  key_at_both h a M (fst (row_places g p q z)) -> key_at_both h b M (snd (row_places g p q z)) ->
  picked_comparison E M c n p q g z d r -> taken_comparison E u M n p q g c z f r -> d = f.
Proof.
  intros E u M n p q g c z d r h a b f Low L R Pick (_ & _ & Run).
  destruct (Run (fun _ => 0) 0) as (es & Seen & _).
  exact (returned_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Low L R Pick (drawn_runs _ _ _ _ _ _ _ _ Seen)).
Qed.

Lemma followed_end : forall i ks t M p q g c x ms y
  (Walk : picked_walk (actual i) ks t M p q g c x ms y) ns, ms = noting ns ->
  forall sigma, exists es, followed i Walk sigma es sigma /\ requests es = wanted ns.
Proof.
  intros i ks t M p q g c x ms y Walk ns Eq sigma.
  destruct Walk as [c x es notes y Steps Def|c x es h a b k K z f reply tail y Steps Def Cl Rank L R Le Typed Pick More].
  - apply (f_equal notes_of) in Eq. rewrite !notes_of_noting in Eq. subst notes.
    exists es. split; [constructor|exact (truns_questions _ _ _ _ _ _ Steps)].
  - destruct reply,ns; discriminate.
Qed.


Theorem drawn_dialogue : forall i u ks t M p q g T rows c x ms y
  (Walk : picked_walk (actual i) ks t M p q g c x ms y),
  off_storage ks -> NoDup (cells t) -> NativeCxxLogic.below c M -> map_at T rows g (State M c) p ->
  forall pre ns qs last d, ms = pre ++ noting ns -> script ks (cells t) pre qs last ->
  taken_script (actual i) u M (List.length (cells t)) p q g c qs last d ->
  forall sigma, exists es rs tau, followed i Walk sigma es tau /\ requests es = rs ++ wanted ns /\
    dialogue i u M (List.length (cells t)) p q c qs last d sigma rs tau.
Proof.
  intros i u ks t M p q g T rows c x ms y Walk Apart Unique.
  induction Walk as [c x es notes y Steps Def|c x es h a b k K z f r tail y Steps Def Cl Rank L R Le Typed Pick More IH]
    using NativeUnrTablePickedHost.picked_walk_dep;
    intros Low Mp pre ns qs last d Eq Script Taken sigma.
  - destruct qs as [|[q' bit] qs].
    + destruct last as [[q' e]|].
      * destruct Script as (xs & l & v & -> & Ans & _). inversion Ans; subst. destruct notes; discriminate.
      * inversion Script; subst. apply (f_equal notes_of) in Eq.
        cbn [app] in Eq. rewrite !notes_of_noting in Eq. subst notes.
        exists es,[],sigma. split; [constructor|]. split; [exact (truns_questions _ _ _ _ _ _ Steps)|].
        inversion Taken; subst. constructor. assumption.
    + destruct (script_step _ _ _ _ _ _ _ Script) as (l & v & s & w & rest & -> & _). destruct notes; discriminate.
  - destruct (drawn_callback _ _ _ _ _ _ _ _ _ _ _ _ _ Low L R Pick sigma) as (body & mid & Real & Paid).
    destruct qs as [|[q' bit] qs].
    + destruct last as [[q' e]|].
      * destruct Script as (xs & l & v & -> & Ans & Pos). inversion Ans; subst.
        destruct r as [bit|ex]; [discriminate|]. injection Eq as -> -> -> ->.
        rewrite <- (one_rank _ _ _ _ _ _ Apart Unique Rank Pos) in Taken |- *.
        inversion Taken as [|? ? ? ? Done|]; subst.
        pose proof (answered_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Low L R Pick Done) as <-.
        destruct (followed_end _ _ _ _ _ _ _ _ _ _ _ More ns eq_refl mid) as (rest & Run & Cost).
        exists (es ++ body ++ rest),(requests body),mid. split; [econstructor; eassumption|]. split.
        -- unfold requests in *. rewrite !flat_map_app, (truns_questions _ _ _ _ _ _ Steps), Cost. reflexivity.
        -- constructor. exact (scheduled_body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mp Done Real).
      * inversion Script; subst. destruct r,ns; discriminate.
    + destruct (script_step _ _ _ _ _ _ _ Script) as (l & v & s & w & rest & -> & Pos & Tail).
      destruct r as [bit'|ex]; [|discriminate]. injection Eq as -> -> _ _ -> ->.
      rewrite <- (one_rank _ _ _ _ _ _ Apart Unique Rank Pos) in Taken |- *.
      inversion Taken as [| |? ? ? ? ? ? ? First Next]; subst.
      pose proof (answered_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Low L R Pick First) as <-.
      assert (Low' : NativeCxxLogic.below f M) by (eapply NativeCxxLogic.below_later; [exact Low|lia]).
      destruct (IH Low' (map_clock _ _ _ _ _ f Mp) rest ns qs last d eq_refl Tail Next mid)
        as (after & rs & tau & Follow & Cost & Calls).
      exists (es ++ body ++ after),(requests body ++ rs),tau. split; [econstructor; eassumption|]. split.
      * unfold requests in *. rewrite !flat_map_app, (truns_questions _ _ _ _ _ _ Steps), Cost.
        cbn [flat_map app]. apply app_assoc.
      * eapply NextQuestion; [exact (scheduled_body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mp First Real)|exact Calls].
Qed.

Definition carries i u sigma x rs z := exists fs, scheduled i u (sigma,x) fs z /\ requests fs = rs.

Lemma carries_here : forall i u sigma x, carries i u sigma x [] (sigma,x).
Proof. intros. exists []. split; [constructor|reflexivity]. Qed.

Lemma carries_step : forall i u sigma x e y rs z, arranges x = false ->
  step (turning (actual i) u) run_entry run_open (sigma 0) x = Some (e,y) ->
  question e = [] -> carries i u sigma y rs z -> carries i u sigma x rs z.
Proof.
  intros i u sigma x e y rs z No Step Quiet (fs & C & Cost). exists (e :: fs).
  split; [exact (scheduled_next _ _ _ _ _ _ No Step _ _ C)|].
  unfold requests. cbn [flat_map]. rewrite Quiet. exact Cost.
Qed.

Lemma carries_app : forall i u sigma x rs tau y ss z,
  carries i u sigma x rs (tau,y) -> carries i u tau y ss z -> carries i u sigma x (rs ++ ss) z.
Proof.
  intros i u sigma x rs tau y ss z (fs & C & <-) (gs & D & <-).
  exists (fs ++ gs). split; [eapply course_app; eassumption |apply flat_map_app].
Qed.

Lemma scheduled_number : forall i u sigma w said k K s rs z,
  carries i u sigma (Running (k (number (turning (actual i) u) (next s) w said)) K (later w s)) rs z ->
  carries i u sigma (Running (turn_number w said k) K s) rs z.
Proof.
  intros i u sigma w. induction w as [|w IH]; intros said k K s rs z Rest; [exact Rest|].
  cbn [number later turn_number] in *.
  eapply (carries_step _ _ _ _ Tick
    (Running (turn_number w (2 * said + Nat.modulo (u (next s)) 2) k) K (tick s)));
    [reflexivity|reflexivity|reflexivity|].
  apply IH. exact Rest.
Qed.

Lemma scheduled_question : forall i u M n p q c z d r sigma body tau,
  question_body i u M n p q c z d r sigma body tau ->
  forall fuel spare b k K, inconsistent b = false -> unanswered z b = true ->
  carries i u sigma (Running (directed n (row_call p q) (S fuel) spare b k) K (State M c))
    (requests body) (tau, ends (fun a => directed n (row_call p q) fuel spare (learn z a b) k) K (State M d) r).
Proof.
  intros i u M n p q c z d r sigma body tau (Name & Call) fuel spare b k K Cons Open.
  cbn [directed]. rewrite Cons. unfold sequel at 1,consult. apply scheduled_number.
  unfold named in Name. rewrite Name. cbv zeta. rewrite Open, later_is.
  exists (Action Access :: Action Control :: body). split; [apply Call|reflexivity].
Qed.

Lemma scheduled_quiet : forall i u n s s' ask fuel spare b k K sigma,
  n <> 0 -> settles (turning (actual i) u) n s s' -> inconsistent b = false -> pinned b = true ->
  carries i u sigma (Running (directed n ask (S fuel) spare b k) K s) [] (sigma,Running (k b) K s').
Proof.
  intros i u n s s' ask fuel spare b k K sigma Nonempty Quiet Cons Pin.
  unfold settles in Quiet. rewrite (proj2 (Nat.eqb_neq _ _) Nonempty) in Quiet.
  destruct Quiet as [Nil ->]. cbn [directed]. rewrite Cons. unfold sequel at 1,consult.
  apply scheduled_number. unfold named in Nil. rewrite Nil. cbv zeta. rewrite Pin. apply carries_here.
Qed.

Lemma scheduled_directed : forall i u M n p q c qs last d sigma rs tau,
  n <> 0 -> dialogue i u M n p q c qs last d sigma rs tau ->
  forall fuel spare b b', walks b qs b' -> finish_at b' last -> inconsistent b' = false -> List.length qs < fuel ->
  forall k K, carries i u sigma (Running (directed n (row_call p q) fuel spare b k) K (State M c))
    rs (tau,ends k K (State M d) (end_at b' last)).
Proof.
  intros i u M n p q c qs last d sigma rs tau SomeRows Talk.
  induction Talk as [c d sigma Quiet|c z d e sigma body tau Call|c z a d qs last f sigma body mid rest tau Call _ IH];
    intros fuel spare b b' W Pin Cons Lt k K; cbn [walks List.length] in W,Lt;
    (destruct fuel as [|fuel]; [lia|]).
  - subst b'. exact (scheduled_quiet _ _ _ _ _ _ _ _ _ _ _ _ SomeRows Quiet Cons Pin).
  - subst b'. exact (scheduled_question _ _ _ _ _ _ _ _ _ _ _ _ _ Call fuel spare b k K Cons Pin).
  - destruct W as (Good & Open & W).
    eapply carries_app; [exact (scheduled_question _ _ _ _ _ _ _ _ _ _ _ _ _ Call fuel spare b k K Good Open)|].
    exact (IH fuel spare _ _ W Pin Cons ltac:(lia) k K).
Qed.

Theorem scheduled_find : forall i u M n p q c qs last d sigma rs tau b,
  dialogue i u M n p q c qs last d sigma rs tau ->
  walks (NativeCxxDirected.span 0 n) qs b -> finish_at b last -> inconsistent b = false ->
  forall k K, carries i u sigma
    (Running (find_row (key_order C_TypedTermOrder) p (RLoc q) n k) K (State M c))
    rs (tau,ends k K (State M d) (end_at (seated b) last)).
Proof.
  intros i u M n p q c qs last d sigma rs tau b Talk W Pin Cons k K.
  pose proof (walks_length _ _ _ W) as Le. unfold NativeCxxDirected.span, bounds_gap in Le.
  cbn [before_min before_max upto_min upto_max] in Le.
  unfold find_row, sequel, sought. destruct (Nat.eqb_spec n 0) as [Empty|Nonempty].
  - subst n. destruct qs; [|cbn [List.length] in Le; lia].
    cbn [walks] in W. subst b. destruct last as [[[j|j] e]|]; try discriminate Pin.
    inversion Talk as [c0 d0 sigma0 Quiet| |]; subst. cbn [settles] in Quiet.
    injection Quiet as ->. apply carries_here.
  - pose proof (scheduled_directed _ _ _ _ _ _ _ _ _ _ _ _ _ Nonempty Talk
                  (2 * n + slack n + 1) (slack n) _ _ W Pin Cons ltac:(lia)
                  (fun b => k (seated b)) K) as Go.
    destruct last as [[z e]|]; exact Go.
Qed.

(* The marked library call contains no other Arrange. In particular,
   consulting a digit, obtaining the moved key and unwinding the key
   temporary all leave the stream exactly where the search left it. *)
Local Abbreviation keep_result := (fun a => Leave (Return a)).
Local Abbreviation at_exit M f r := (Stopped (NativeUnrTableStack.returned (State M f) r)).
Local Abbreviation row_needs T := ([Row (i_key T) (i_value T)]).
Local Abbreviation less := (key_order C_TypedTermOrder).

Lemma scheduled_pop : forall i u sigma c left M f r,
  carries i u sigma (ends keep_result [Automatic c] (State ((c,left) :: M) f) r)
    [] (sigma,at_exit M f r).
Proof.
  intros i u sigma c left M f [a|e].
  - eapply (carries_step _ _ _ _ (EndCell c) (Running (Return a) [] (State M f)));
      [reflexivity|cbn [ends step NativeUnrMachine.perform release memory next]; rewrite Nat.eqb_refl; reflexivity|reflexivity|].
    eapply carries_step; [reflexivity|reflexivity|reflexivity|apply carries_here].
  - eapply (carries_step _ _ _ _ (EndCell c) (Unwound e [] (State M f)));
      [reflexivity|cbn [ends step NativeUnrMachine.unwind release memory next]; rewrite Nat.eqb_refl; reflexivity|reflexivity|].
    eapply carries_step; [reflexivity|reflexivity|reflexivity|apply carries_here].
Qed.

Lemma scheduled_put_answer : forall i u sigma s T rows g p j b rs z,
  map_at T rows g s p -> own_object p ->
  forall K,
  carries i u sigma (Running (keep_result (put_answer (stamped g p) j b)) K s) rs z ->
  carries i u sigma (Running (NativeUnrLibrary.iterator p j
        (fun it => keep_result (RVal (VPair it (VBool b))))) K s) rs z.
Proof.
  intros i u sigma s T rows g p j b rs z Mp [Plain _] K Rest.
  destruct (map_current _ _ _ _ _ Mp) as (cl & Look & Cur & Gen).
  eapply (carries_step _ _ _ _ (Action Access)); [reflexivity| |reflexivity|exact Rest].
  cbn [NativeUnrLibrary.iterator anchor sequel done step NativeUnrMachine.perform].
  rewrite Look,Cur,Plain,Gen. reflexivity.
Qed.

Lemma scheduled_again : forall i u sigma n ask j M b f k K,
  settles (turning (actual i) u) n (State M b) (State M f) ->
  carries i u sigma (Running (again n ask (Bounds j j j j) k) K (State M b))
     [] (sigma,Running (k (Bounds j j j j)) K (State M f)).
Proof.
  intros i u sigma n ask j M b f k K Rest. unfold again.
  destruct (Nat.eqb_spec n 0) as [->|N].
  - cbn [settles] in Rest. injection Rest as ->. apply carries_here.
  - eapply scheduled_quiet; [exact N|exact Rest|apply consistent_span; constructor|].
    exact (proj1 (NativeCxxDirected.walk_ends j j)).
Qed.

Definition moved_key key (c : nat) M := (c,Cell 0 (moved_from (Keys.enc_key key))) :: M.
Definition held_key key (c : nat) M := (c,Cell 0 (Keys.enc_key key)) :: M.

Lemma scheduled_key : forall i u sigma key c M d k K rs z,
  carries i u sigma (Running (k (division_row key)) K (State (moved_key key c M) d)) rs z ->
  carries i u sigma (Running (library_row T_divisions (RMove (at_cell c)) (obtain (RVal (VBool true))) k) K
                           (State (held_key key c M) d)) rs z.
Proof.
  intros i u sigma [[w s] t] c M d k K rs z Rest.
  set (v := enc_typed w s t).
  eapply (carries_step _ _ _ _ (Action Access) (Running (Write false (at_cell c) (moved_from v)
           (k (v,VBool true))) K (State ((c,Cell 0 v) :: M) d))); [reflexivity| |reflexivity|].
  - cbn [library_row obtain sequel step NativeUnrMachine.perform load held_key memory fetch at_cell root lookup].
    assert (Fe : fetch (held_key (w,s,t) c M) (at_cell c) = Some v).
    { unfold held_key,fetch. cbn [at_cell root lookup]. rewrite Nat.eqb_refl. reflexivity. }
    rewrite Fe. reflexivity.
  - eapply (carries_step _ _ _ _ (ChangeCell false (at_cell c) (moved_from v))
        (Running (k (v,VBool true)) K (State ((c,Cell 0 (moved_from v)) :: M) d)));
      [reflexivity| |reflexivity|exact Rest].
    cbn [step NativeUnrMachine.perform memory]. rewrite NativeCxxHeapLogic.assign_cell_here. reflexivity.
Qed.

Local Open Scope prog_scope.
Definition finish_put t p c (r : nat * bool) :=
  (if snd r then it <- NativeUnrLibrary.iterator p (fst r) ; done (RVal (VPair it (VBool false)))
   else acquire (row_needs T_divisions) ;;
    x <- obtain (RMove (at_cell c)) ;
    x <- given Construct (coerce kernel_layout conversion_depth (i_key T_divisions) x) ;
    v <- obtain (RVal (VBool true)) ;
    v <- given Construct (coerce kernel_layout conversion_depth (i_value T_divisions) v) ;
    _ <- again (List.length (rows t)) (ask_row less p (RVal x)) (Bounds (fst r) (fst r) (fst r) (fst r)) ;
    store true p (map_value T_divisions (insert_at (fst r) (x,v) (rows t))) ;;
    it <- NativeUnrLibrary.iterator p (fst r) ; done (RVal (VPair it (VBool true)))) keep_result.

Lemma finish_put_is : forall t p c r, finish_put t p c r =
  library_put T_divisions less p (RMove (at_cell c)) (obtain (RVal (VBool true)))
    (rows t) (fst r) (snd r) keep_result.
Proof. intros. rewrite library_put_is. reflexivity. Qed.

Definition last_consult i u t key c M (ns : list note) b f :=
  match ns with
  | [Acquired _ _ None] =>
      settles (turning (actual i) u) (List.length (cells t))
        (State (moved_key key c M) b) (State (moved_key key c M) f)
  | _ => True
  end.

Lemma scheduled_acquire : forall i u sigma M d ds k K z,
  carries i u sigma
    (match serve (actual i) d 0 ds with
     | None => Running k K (State M (S d)) | Some e => Unwound e K (State M (S d)) end) [] z ->
  carries i u sigma (Running (Acquire ds k) K (State M d)) [(d,0,ds)] z.
Proof.
  intros i u sigma M d ds k K z (fs & C & Cost). exists (RequestAt d 0 ds :: fs).
  split; [eapply scheduled_next; [reflexivity| |exact C]|].
  - destruct (serve (actual i) d 0 ds) eqn:Serve; cbn [step NativeUnrMachine.perform next];
      change (serve (turning (actual i) u) d 0 ds) with (serve (actual i) d 0 ds); rewrite Serve; reflexivity.
  - change ((d,0,ds) :: requests fs = [(d,0,ds)]). rewrite Cost. reflexivity.
Qed.

Lemma fresh_map : forall T rows g M n p c left d, root p <> c ->
  map_at T rows g (State M n) p -> map_at T rows g (State ((c,left) :: M) d) p.
Proof.
  intros T rows g M n p c left d Apart (v & Look & Rest).
  exists v. split; [|exact Rest]. cbn [memory]. rewrite NativeCxxHeapLogic.lookup_cons_ne by exact Apart. exact Look.
Qed.

Lemma scheduled_grant : forall i u sigma key c M t p j b f g M',
  root p <> c -> own_object p ->
  settles (turning (actual i) u) (List.length (cells t))
    (State (moved_key key c M) b) (State (moved_key key c M) f) ->
  assign true M p (map_value T_divisions (insert_at j (division_row key) (rows t))) = Some M' ->
  map_at T_divisions (insert_at j (division_row key) (rows t)) (S g) (State M' f) p ->
  carries i u sigma
    (Running (library_rest T_divisions less p (rows t) j (division_row key) keep_result)
      [Automatic c] (State (moved_key key c M) b))
    [] (sigma,at_exit M' f (Normal (put_answer (stamped (S g) p) j true))).
Proof.
  intros i u sigma key c M t p j b f g M' Apart Own Quiet SetMap Mp.
  unfold library_rest,sequel at 1. rewrite rows_cells.
  replace (@nil request) with (@nil request ++ []) by reflexivity.
  eapply carries_app; [eapply scheduled_again; exact Quiet|].
  set (row := map_value T_divisions (insert_at j (division_row key) (rows t))).
  eapply (carries_step _ _ _ _ (ChangeCell true p row)
    (Running (NativeUnrLibrary.iterator p j (fun it => keep_result (RVal (VPair it (VBool true)))))
       [Automatic c] (State (moved_key key c M') f))); [reflexivity| |reflexivity|].
  - cbn [store sequel step NativeUnrMachine.perform memory]. unfold moved_key.
    rewrite assign_beside by exact Apart. fold row in SetMap |- *. rewrite SetMap. reflexivity.
  - eapply scheduled_put_answer; [eapply fresh_map; [exact Apart|exact Mp]|exact Own|].
    exact (scheduled_pop i u sigma c _ M' f (Normal (put_answer (stamped (S g) p) j true))).
Qed.

Lemma scheduled_finish : forall i u sigma t key c p M g res d ns t' M' g' b f r,
  root p <> c -> own_object p -> map_at T_divisions (rows t) g (State M c) p ->
  map_at T_divisions (rows t') g' (State M' f) p ->
  division_change (actual i) t (division_row key) p M g res d ns t' M' g' b f r ->
  last_consult i u t key c M ns b f ->
  carries i u sigma (ends (finish_put t p c) [Automatic c] (State (held_key key c M) d) res)
    (wanted ns) (sigma,at_exit M' f r).
Proof.
  intros i u sigma t key c p M g [[j [|]]|e] d ns t' M' g' b f r Apart Own Mp End Change Quiet;
    cbn [division_change] in Change.
  - destruct Change as (-> & _ & -> & -> & _ & -> & _).
    cbn [ends]. rewrite finish_put_is. cbn [snd fst library_put sequel].
    eapply scheduled_put_answer; [eapply fresh_map; [exact Apart|exact Mp]|exact Own|].
    exact (scheduled_pop i u sigma c _ M d (Normal (put_answer (stamped g p) j false))).
  - destruct (serve (actual i) d 0 _) as [e|] eqn:Serve.
    + destruct Change as (-> & _ & -> & -> & _ & -> & _).
      cbn [ends]. rewrite finish_put_is. cbn [snd fst library_put sequel acquire wanted].
      apply scheduled_acquire. rewrite Serve. exact (scheduled_pop i u sigma c _ M (S d) (Thrown e)).
    + destruct Change as (-> & -> & _ & -> & -> & _ & Rows & Assign).
      cbn [ends]. rewrite finish_put_is. cbn [snd fst library_put sequel acquire wanted].
      apply scheduled_acquire. rewrite Serve. apply scheduled_key.
      rewrite Rows in End,Assign. exact (scheduled_grant i u sigma key c M t p j _ _ g M' Apart Own Quiet Assign End).
  - destruct Change as (-> & _ & -> & -> & _ & -> & _).
    exact (scheduled_pop i u sigma c _ M d (Thrown e)).
Qed.

Lemma scheduled_map : forall i u sigma s T rows g p k K rs z,
  map_at T rows g s p ->
  carries i u sigma (Running (k (i_order T,i_key T,i_value T,rows)) K s) rs z ->
  carries i u sigma (Running (as_map p k) K s) rs z.
Proof.
  intros i u sigma s T rows g p k K rs z Map Next.
  eapply (carries_step _ _ _ _ (Action Access)); [reflexivity| |reflexivity|exact Next].
  cbn [as_map load sequel step NativeUnrMachine.perform]. rewrite (map_fetch _ _ _ _ _ Map). reflexivity.
Qed.

Definition division_args p key := [RLoc p; RVal (Keys.enc_key key); RVal (VBool true)].
Definition asking_rows t p c :=
  find_row less p (RLoc (at_cell c)) (List.length (cells t)) (finish_put t p c).

Lemma scheduled_start : forall i u sigma t key c p M g rs z,
  map_at T_divisions (rows t) g (State M c) p ->
  carries i u sigma (Running (asking_rows t p c) [Automatic c] (State (held_key key c M) (S c))) rs z ->
  carries i u sigma (Running (run_entry 136 (division_args p key)) [] (State M c)) rs z.
Proof.
  intros i u sigma t [[w s] v] c p M g rs z Mp Next.
  set (kv := Keys.enc_key (w,s,v)) in *.
  pose proof (insert_entry "try_emplace" 136 (RVal kv) (RVal (VBool true))
              (or_intror (conj eq_refl eq_refl))) as Entry.
  rewrite (NativeUnrRun.kernel_tabled _ _ _ (Marks.table_entry_found _ _ _ _ Entry)).
  unfold division_args. fold kv. unfold Text.table_program. rewrite Entry, Pos.eqb_refl.
  change (carries i u sigma
     (Running (Text.map_method kernel_layout (NativeCxxSemantics.functors kernel_tables)
                "try_emplace" (RLoc p) [RVal kv; RVal (VBool true)] Return) [] (State M c)) rs z).
  unfold Text.map_method. cbn [located]. unfold Text.by_order,sequel at 1.
  eapply scheduled_map; [exact Mp|].
  change (carries i u sigma
    (Running (compared_emplace kernel_layout less p (RVal kv) (obtain (RVal (VBool true))) Return)
        [] (State M c)) rs z).
  unfold compared_emplace,sequel at 1. eapply scheduled_map; [exact Mp|]. cbv beta iota.
  unfold asking_rows in Next. rewrite <- rows_cells in Next.
  eapply (carries_step _ _ _ _ (BeginCell kv)); [reflexivity| |reflexivity|exact Next].
  reflexivity.
Qed.

(* A physical script fixes the questions as well as the booleans. *)
Lemma no_other_questions : forall ks cs pre last, script ks cs pre [] last ->
  forall qs other, script ks cs pre qs other -> qs = [].
Proof.
  intros ks cs pre [[z e]|] S [|[q b] qs] other T; try reflexivity;
    destruct (script_step _ _ _ _ _ _ _ T) as (a & c & v & w & rest & -> & _).
  - destruct S as (xs & l & v' & Eq & Ans & _). inversion Ans; subst. discriminate.
  - inversion S.
Qed.

Lemma one_script : forall ks t pre qs last, off_storage ks -> NoDup (cells t) ->
  script ks (cells t) pre qs last -> forall more other, script ks (cells t) pre more other -> qs = more /\ last = other.
Proof.
  intros ks t pre qs last Apart Unique. revert pre.
  induction qs as [|[z bit] qs IH]; intros pre S more other T.
  - pose proof (no_other_questions _ _ _ _ S _ _ T) as ->. split; [reflexivity|].
    destruct last as [[a e]|],other as [[b u]|]; [| | |reflexivity].
    + destruct S as (xs & l & v & Eq & Ans & R), T as (ys & l' & v' & Eq' & Ans' & R').
      inversion Ans; inversion Ans'; subst. injection Eq' as <- <- <-.
      rewrite (one_rank _ _ _ _ _ _ Apart Unique R R'). reflexivity.
    + destruct S as (xs & l & v & Eq & Ans & R). inversion Ans; subst. inversion T.
    + destruct T as (xs & l & v & Eq & Ans & R). inversion Ans; subst. inversion S.
  - destruct more as [|[q a] more].
    + discriminate (no_other_questions _ _ _ _ T _ _ S).
    + destruct (script_step _ _ _ _ _ _ _ S) as (l & v & x & y & rest & -> & R & Tail).
      destruct (script_step _ _ _ _ _ _ _ T) as (l' & v' & x' & y' & rest' & Eq & R' & Tail').
      injection Eq as <- <- _ _ <- <-. rewrite (one_rank _ _ _ _ _ _ Apart Unique R R').
      destruct (IH _ Tail _ _ Tail') as [-> ->]. split; reflexivity.
Qed.

(* Choose the quiet final consultation on its own interval. No turn
   of the search, nor any earlier or later choice, is changed. *)
Lemma last_policy : forall i t key c M ns b f, f = b + final_digits t ns ->
  forall u, exists v, outside b f u v /\ last_consult i v t key c M ns b f.
Proof.
  intros i t key c M ns b f -> u.
  destruct ns as [|[l x|l x|l x y|p|j a ds denial|j ds [e|]] [|extra rest]];
    try solve [exists u; split; [intros z _; reflexivity|exact I]].
  destruct (quiet_digits (actual i) (List.length (cells t)) (moved_key key c M) b u) as (v & Out & Quiet).
  exists v. exact (conj Out (Quiet v (fun _ _ => eq_refl))).
Qed.

Theorem scheduled_call : forall i u t key n c M p g x pre ns y
  (Walk : picked_walk (actual i) (Auto (at_cell n)) t (held_key key c M) p (at_cell c) g (S c)
            x (pre ++ noting ns) y) qs last res d t' M' g' b f r,
  NoDup (cells t) -> NativeCxxLogic.below c M ->
  map_at T_divisions (rows t) g (State M c) p -> own_object p ->
  search_result (Auto (at_cell n)) (eq (Some (Keys.enc_key key))) t pre res ->
  script (Auto (at_cell n)) (cells t) pre qs last ->
  taken_script (actual i) u (held_key key c M) (List.length (cells t)) p (at_cell c) g (S c) qs last d ->
  division_change (actual i) t (division_row key) p M g res d ns t' M' g' b f r ->
  last_consult i u t key c M ns b f -> map_at T_divisions (rows t') g' (State M' f) p ->
  forall sigma, exists es fs tau, followed i Walk sigma es tau /\ requests es = requests fs /\
    scheduled i u (sigma,Running (run_entry 136 (division_args p key)) [] (State M c)) fs (tau,at_exit M' f r).
Proof.
  intros i u t key n c M p g x pre ns y Walk qs last res d t' M' g' b f r
         Unique Low Mp Own Result Script Taken Change Quiet Map sigma.
  assert (Apart : root p <> c) by
    (pose proof (NativeCxxLogic.fetch_root _ _ _ _ (map_fetch _ _ _ _ _ Mp) Low); lia).
  assert (Temp : NativeCxxLogic.below (S c) (held_key key c M)).
  { apply NativeCxxLogic.below_cons.
    - exact (NativeCxxLogic.below_later _ (S c) _ Low (Nat.le_succ_diag_r _)).
    - exact (Nat.lt_succ_diag_r _). }
  pose proof (fresh_map _ _ _ _ _ _ _ (Cell 0 (Keys.enc_key key)) (S c) Apart Mp) as Src.
  destruct (result_script _ _ _ _ _ Result) as (questions & other & bounds & S & W & Pin & Cons & End).
  destruct (one_script (Auto (at_cell n)) t _ _ _ I Unique Script _ _ S) as [<- <-].
  destruct (drawn_dialogue i u _ _ _ _ _ _ _ _ _ _ _ _ Walk I Unique Temp Src pre ns qs last d
             eq_refl Script Taken sigma) as (es & rs & tau & Follow & Cost & Talk).
  pose proof (scheduled_find _ _ _ _ _ _ _ _ _ _ _ _ _ _ Talk W Pin Cons
                (finish_put t p c) [Automatic c]) as Search.
  rewrite End in Search.
  pose proof (scheduled_finish i u tau t key c p M g res d ns t' M' g' b f r Apart Own Mp Map Change Quiet) as Finish.
  destruct (scheduled_start _ _ _ _ _ _ _ _ _ _ _ Mp (carries_app _ _ _ _ _ _ _ _ _ Search Finish))
    as (fs & Call & Cost').
  exists es,fs,tau. split; [exact Follow|]. split; [rewrite Cost'; exact Cost|exact Call].
Qed.

(* Transfer the same course onto the real caller's stack. The first
   step is the marked Invoke and consumes no pick. *)
Lemma scheduled_invocation : forall i u sigma j args s fs tau t r,
  scheduled i u (sigma,Running (run_entry j args) [] s) fs (tau,Stopped (NativeUnrTableStack.returned t r)) ->
  forall k K,
  let start := (sigma,Running (Invoke j args k) K s) in
  through_call i start (table_reply i u) (Action Control :: fs) (tau,ends k K t r) /\
  forall own G, NativeUnrBufferJoin.led i G start -> NativeUnrBufferEndpoint.accounts own G ->
    exists H, NativeUnrBufferJoin.led i H (tau,ends k K t r) /\ NativeUnrBufferEndpoint.accounts own H.
Proof.
  intros i u sigma j args s fs tau t r Course k K start.
  assert (Safe : ~ lost (tau,Stopped (NativeUnrTableStack.returned t r))).
  { intros [Bad|Bad]; destruct r; discriminate. }
  destruct (suspend_course _ _ _ _ _ Course Safe k K) as [Steps More].
  unfold under_caller in Steps,More. cbn [fst snd] in Steps,More. rewrite suspended_end in Steps,More.
  assert (First : on drawing reply event count (stepping i) (table_reply i u) start =
            Some (Action Control,(sigma,Running (run_entry j args) (Caller k :: K) s))).
  { unfold stepping. rewrite pace_on,same_entered,same_opened. reflexivity. }
  split.
  - eapply keep_course; [eapply NativeUnrAdaptive.Go; [exact First|exact Steps]|].
    intros [Bad|Bad]; destruct r; discriminate.
  - intros own G Lead Prior.
    pose proof (NativeUnrBufferJoin.LedNext _ _ _ (table_reply i u (count start)) _ _ Lead First) as Entered.
    assert (Cover : covered own (NativeUnrBufferJoin.ghosted G (snd start)) 1).
    { apply (covered_after _ _ 0); [unfold NativeUnrBufferJoin.ghosted, start; cbn [snd];
        rewrite invoke_grants; apply incl_refl|exact Prior]. }
    destruct (More own _ Entered Cover) as (H & After & Free). exists H. exact (conj After Free).
Qed.

(* The driver derives the question from the addresses presented by
   TAsk. The caller's materialized key is local to this call. The node
   rank is relative to the tree at entry, before the row can be put. *)
Record context := Context {
  temporary : nat;
  original_tree : tree;
  source_memory : NativeCxxLogic.heap;
  table_place : place;
  key_place : place;
  table_generation : nat
}.

Definition context_at (s : site) (w : waiting) :=
  let m := saved_call w in
  let entry := NativeUnrBufferHost.p_store m in
  let c := next (client entry) in
  let M := memory (view NativeUnrBufferSource.kernel_anatomy (NativeUnrBufferHost.p_held m) entry) in
  match read_table (memory (node_store s)) (slot s), NativeUnrBufferHost.p_args m with
  | Some t, [RLoc p; RVal key; RVal (VInt KBool 1)] =>
    Some (Context (next (local_store s)) t ((c,Cell 0 key) :: M) p (at_cell c) (old_generation w))
  | Some t, [RLoc p] => Some (Context (root p) t M p p (old_generation w))
  | Some t, [RVal (VIter p _)] => Some (Context (root p) t M p p (old_generation w))
  | Some t, [RLoc p; RLoc q] => Some (Context (root q) t M p q (old_generation w))
  | Some t, [RLoc p; RLoc q; _]
  | Some t, [RLoc p; RLoc q; _; _] => Some (Context (root q) t M p q (old_generation w))
  | Some t, [RLoc p; RMove (Place q None []); RLoc (Place _ None [])] =>
    Some (Context q t M p (at_cell q) (old_generation w))
  | _, _ => None
  end.

Definition query_at n cs (a b : spot) :=
  match a,b with
  | Slot (Place node None [PField row; PField field]), Auto (Place v None []) =>
    if Pos.eqb row s_row && Pos.eqb field s_first && Nat.eqb n v then
      option_map RowFirst (ResourceCall.index_of node cs)
    else None
  | Auto (Place v None []), Slot (Place node None [PField row; PField field]) =>
    if Pos.eqb row s_row && Pos.eqb field s_first && Nat.eqb n v then
      option_map KeyFirst (ResourceCall.index_of node cs)
    else None
  | _, _ => None
  end.

Lemma query_exact : forall n cs a b z, NoDup cs ->
  poses (Auto (at_cell n)) cs a b z -> query_at n cs a b = Some z.
Proof.
  intros n cs a b [j|j] Unique [-> [node [Rank ->]]];
    cbn [query_at key_spot member at_cell root version NativeCxxValue.path app];
    rewrite Nat.eqb_refl, (ResourceCall.index_of_nth _ _ _ Unique Rank); reflexivity.
Qed.

(* Table states keep the clock of the last comparator return, or the
   clock after the key declaration at entry. The physical clock may
   already include the next consultation. A step into a comparator
   is its first real step and its last step resumes the table. *)
Inductive cursor : Type :=
| InTable (c : nat) (sigma : nat -> nat) (x : tconfig)
| InComparator (h : hstore) (k : bool -> tcommand) (K : list tframe) (d : drawing).

Definition after_callback n h k K (d : drawing) :=
  match snd d with
  | Stopped (Returned s (RVal (VInt KBool 0))) =>
    InTable (next s) (fst d) (resumed_at h k K (next s + digits n) (Normal false))
  | Stopped (Returned s (RVal (VInt KBool 1))) =>
    InTable (next s) (fst d) (resumed_at h k K (next s + digits n) (Normal true))
  | Stopped (Raised s e) => InTable (next s) (fst d) (resumed_at h k K (next s) (Thrown e))
  | _ => InComparator h k K d
  end.

Definition relay E n h k K (d : drawing) :=
  match step E run_entry run_open (fst d 0) (snd d) with
  | Some (e,x) => Some (e,after_callback n h k K (rest_of (snd d) (fst d),x))
  | None => None
  end.

Definition ask_at E (ctx : context) c sigma x :=
  match x with
  | TRunning (TAsk o (HLoc a) (HLoc b) k) K h =>
    if Pos.eqb o C_TypedTermOrder then
      let cs := cells (original_tree ctx) in
      match query_at (temporary ctx) cs a b with
      | Some z =>
        let places := row_places (table_generation ctx) (table_place ctx) (key_place ctx) z in
        let s := State (source_memory ctx) (c + code_width (List.length cs)) in
        relay E (List.length cs) h k K (sigma,callback (fst places) (snd places) s)
      | None => None
      end
    else None
  | _ => None
  end.

Definition table_step E (ctx : context) (st : cursor) : option (event * cursor) :=
  match st with
  | InTable c sigma x =>
    match tstep E kernel_special x with
    | Some (e,y) => Some (e,InTable c sigma y)
    | None => ask_at E ctx c sigma x
    end
  | InComparator h k K d => relay E (List.length (cells (original_tree ctx))) h k K d
  end.

Definition receive E w st :=
  match st with
  | InTable _ tau x => receive_site E tau w x
  | InComparator _ _ _ _ => None
  end.

Local Abbreviation runs_table E ctx := (walk cursor event (table_step E ctx)).
Local Abbreviation width ctx := (List.length (cells (original_tree ctx))).

Lemma runs_join : forall E ctx x fs y gs z, runs_table E ctx x fs y -> runs_table E ctx y gs z ->
  runs_table E ctx x (fs ++ gs) z.
Proof.
  intros E ctx x fs y gs z First. induction First as [x|x e y fs w One _ IH]; intro Last.
  - exact Last.
  - eapply Move; [exact One|exact (IH Last)].
Qed.

Lemma runs_table_text : forall E x es ns y, truns E kernel_special x es ns y ->
  forall ctx c sigma, runs_table E ctx (InTable c sigma x) es (InTable c sigma y).
Proof.
  intros E x es ns y Run. induction Run as [x|x e y es ns z Step _ IH]; intros ctx c sigma.
  - constructor.
  - eapply Move; [cbn [table_step]; rewrite Step; reflexivity|apply IH].
Qed.

Lemma runs_comparator : forall i d es z, real i d es z -> forall ctx h k K,
  runs_table (actual i) ctx (after_callback (width ctx) h k K d) es (after_callback (width ctx) h k K z).
Proof.
  intros i d es z Run. induction Run as [d|[sigma x] e w es z One _ IH]; intros ctx h k K.
  - constructor.
  - unfold stepping in One. rewrite pace_on in One. cbn [fst snd] in One.
    rewrite same_entered, same_opened in One.
    replace (replying (environment i) (reply_at (actual i))) with (actual i) in One by reflexivity.
    destruct (step _ _ _ _ x) as [[a y]|] eqn:Step; [|discriminate One].
    injection One as -> <-.
    assert (Active : after_callback (width ctx) h k K (sigma,x) = InComparator h k K (sigma,x)).
    { destruct x; [reflexivity|reflexivity|discriminate Step]. }
    rewrite Active. eapply Move; [|exact (IH ctx h k K)].
    cbv beta iota delta [table_step relay fst snd]. rewrite Step. reflexivity.
Qed.

Lemma runs_question : forall i n t M p q g c h a b k K z d r sigma body tau,
  NoDup (cells t) -> poses (Auto (at_cell n)) (cells t) a b z ->
  real i (sigma,callback (fst (row_places g p q z)) (snd (row_places g p q z))
          (State M (c + code_width (List.length (cells t))))) body (tau,answer r (State M d)) ->
  runs_table (actual i) (Context n t M p q g)
    (InTable c sigma (TRunning (TAsk C_TypedTermOrder (HLoc a) (HLoc b) k) K h)) body
    (InTable d tau (resumed_at h k K (after_comparison t d r) r)).
Proof.
  intros i n t M p q g c h a b k K z d r sigma body tau Unique Pos Run.
  pose proof (runs_comparator _ _ _ _ Run (Context n t M p q g) h k K) as Moves.
  assert (End : after_callback (List.length (cells t)) h k K (tau,answer r (State M d)) =
                InTable d tau (resumed_at h k K (after_comparison t d r) r)).
  { destruct r as [[]|]; reflexivity. }
  cbn [original_tree] in Moves. rewrite End in Moves.
  set (entry := callback (fst (row_places g p q z)) (snd (row_places g p q z))
                           (State M (c + code_width (List.length (cells t))))) in *.
  change (after_callback (List.length (cells t)) h k K (sigma,entry)) with (InComparator h k K (sigma,entry)) in Moves.
  inversion Moves as [|x e y fs w First Last]; subst.
  eapply Move; [|exact Last].
  cbn [table_step tstep tperform ask_at temporary original_tree table_generation table_place key_place source_memory].
  rewrite (query_exact _ _ _ _ _ Unique Pos). exact First.
Qed.

Theorem followed_driver : forall i n t M p q g c x ms y
  (Walk : picked_walk (actual i) (Auto (at_cell n)) t M p q g c x ms y) sigma es tau,
  NoDup (cells t) -> followed i Walk sigma es tau ->
  exists last, runs_table (actual i) (Context n t M p q g) (InTable c sigma x) es (InTable last tau y).
Proof.
  intros i n t M p q g c x ms y Walk sigma es tau Unique F.
  induction F as [c x es ns y Steps Def sigma|c x es h a b k K z d r tail y Steps Def Cl Rank L R Le Typed
                  Pick More sigma body mid rest tau C Cost Later IH].
  - exists c. exact (runs_table_text _ _ _ _ _ Steps _ _ _).
  - destruct IH as (last & End). exists last.
    eapply runs_join; [exact (runs_table_text _ _ _ _ _ Steps _ _ _)|].
    eapply runs_join; [exact (runs_question _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Unique Rank C)|exact End].
Qed.

(* The boundary events are not inserted twice. Entering the site takes
   launch_site, and the final text step hands its residual stream to
   receive_site before returning to the FrameBuffer host. *)
Inductive segment : Type :=
| AtSite (s : site) (y : NativeUnrBufferEndpoint.point)
| AtText (E : platform) (w : waiting) (ctx : context) (st : cursor)
| AtClient (s : site) (y : NativeUnrBufferEndpoint.point).

Definition deliver E w ctx st :=
  match receive E w st with
  | Some (s,y) => AtClient s y
  | None => AtText E w ctx st
  end.

Definition segment_step x : option (event * segment) :=
  match x with
  | AtSite s y =>
    match launch_site s y with
    | Some (e,w,z) =>
      match context_at s w, table_clock z with
      | Some ctx, Some c => Some (e,AtText (fst y) w ctx (InTable c (fst (snd y)) z))
      | _, _ => None
      end
    | None => None
    end
  | AtText E w ctx st =>
    match table_step E ctx st with
    | Some (e,z) => Some (e,deliver E w ctx z)
    | None => None
    end
  | AtClient _ _ => None
  end.

Local Abbreviation segment_run := (walk segment event segment_step).

Lemma segment_body : forall E ctx x es z, runs_table E ctx x es z ->
  forall w, segment_run (deliver E w ctx x) es (deliver E w ctx z).
Proof.
  intros E ctx x es z Run. induction Run as [x|x e y fs z Step _ IH]; intro w; [constructor|].
  assert (Active : receive E w x = None).
  { destruct x as [c sigma [cmd K h|ex K h|o]|]; try reflexivity. discriminate Step. }
  eapply Move; [|exact (IH w)]. unfold deliver at 1. rewrite Active.
  cbn [segment_step]. rewrite Step. reflexivity.
Qed.

Lemma after_launch : forall s y e w ctx code stack initial es last tau h r,
  launch_site s y = Some (e,w,TRunning code stack initial) -> context_at s w = Some ctx ->
  runs_table (fst y) ctx (InTable (next (client initial)) (fst (snd y)) (TRunning code stack initial))
    es (InTable last tau (lands TReturn [] h r)) ->
  forall s' y', receive_site (fst y) tau w (exit_state h r) = Some (s',y') ->
  segment_run (AtSite s y) (e :: es ++ [exit_event r]) (AtClient s' y').
Proof.
  intros * Start ContextAt Run s' y' Leave.
  assert (End : runs_table (fst y) ctx (InTable last tau (lands TReturn [] h r))
      [exit_event r] (InTable last tau (exit_state h r))).
  { eapply Move; [cbn [table_step]; rewrite exit_step; reflexivity|constructor]. }
  pose proof (runs_join _ _ _ _ _ _ _ Run End) as Entire.
  pose proof (segment_body _ _ _ _ _ Entire w) as Rest.
  assert (Done : deliver (fst y) w ctx (InTable last tau (exit_state h r)) = AtClient s' y').
  { unfold deliver,receive. rewrite Leave. reflexivity. }
  rewrite Done in Rest.
  eapply Move; [|exact Rest].
  cbn [segment_step]. rewrite Start, ContextAt. reflexivity.
Qed.

Lemma member_complete : forall s y w ctx T id args initial es last tau h r,
  dispatch_site s y = Some (w,TRunning (TCall false T id args TReturn) [] initial) -> context_at s w = Some ctx ->
  runs_table (fst y) ctx (InTable (next (client initial)) (fst (snd y)) (TRunning (TCall false T id args TReturn) [] initial))
    es (InTable last tau (lands TReturn [] h r)) ->
  forall s' y', receive_site (fst y) tau w (exit_state h r) = Some (s',y') ->
  segment_run (AtSite s y) (es ++ [exit_event r]) (AtClient s' y').
Proof.
  intros s y w ctx T id args initial es last tau h r Send ContextAt Run s' y' Leave.
  destruct es as [|e fs]; [destruct r; inversion Run|].
  inversion Run as [|x e0 z fs0 t First Tail]; subst.
  change (Some (Action Control,InTable (next (client initial)) (fst (snd y)) (TRunning (kernel_special false T id args) [TCaller TReturn] initial)) =
          Some (e,z)) in First.
  injection First as <- <-.
  eapply after_launch.
  - unfold launch_site. rewrite Send. reflexivity.
  - exact ContextAt.
  - exact Tail.
  - exact Leave.
Qed.

Lemma segment_complete : forall s y w ctx args initial es last tau h r,
  dispatch_site s y = Some (w,entering_table args initial) -> context_at s w = Some ctx ->
  runs_table (fst y) ctx (InTable (S (root (key_place ctx))) (fst (snd y)) (entering_table args initial))
    es (InTable last tau (lands TReturn [] h r)) ->
  forall s' y', receive_site (fst y) tau w (exit_state h r) = Some (s',y') ->
  segment_run (AtSite s y) (es ++ [exit_event r]) (AtClient s' y').
Proof.
  intros s y w ctx args initial es last tau h r Send Setup Run.
  assert (Clock : next (client initial) = S (root (key_place ctx))).
  { unfold dispatch_site,query_site,iterator_site,term_site,insert_site in Send.
    repeat lazymatch type of Send with
    | (match ?z with _ => _ end) = Some _ => destruct z eqn:?; try discriminate Send
    end.
    unfold send in Send. injection Send as <- _ <-.
    unfold context_at in Setup.
    cbn [saved_call NativeUnrBufferHost.p_args NativeUnrBufferHost.p_store VBool Z.b2z] in Setup.
    destruct (read_table _ _); [injection Setup as <-; reflexivity|discriminate]. }
  eapply member_complete; [exact Send|exact Setup|rewrite Clock; exact Run].
Qed.

Lemma context_key : forall p cq A B m op j gq t g key k K own entry M c,
  table_in B cq gq t ->
  view NativeUnrBufferSource.kernel_anatomy own entry = State M c ->
  context_at (Site p cq A (State B m) op j) (waiting_key p cq g t A key k K own entry) =
    Some (Context (root key) t M p key g).
Proof.
  intros * Table View. unfold context_at,waiting_key.
  cbn [node_store slot memory saved_call NativeUnrBufferHost.p_store NativeUnrBufferHost.p_args
       NativeUnrBufferHost.p_held at_cell].
  rewrite (read_table_exact _ _ _ _ Table), View. reflexivity.
Qed.

Lemma context_lookup : forall p cq A B m op j gq t g key k K own entry M c,
  table_in B cq gq t ->
  view NativeUnrBufferSource.kernel_anatomy own entry = State M c ->
  context_at (Site p cq A (State B m) op j) (waiting_lookup p cq g t A key k K own entry) =
    Some (Context key t M p (at_cell key) g).
Proof. intros. exact (context_key _ _ _ _ _ _ _ _ _ _ (at_cell key) _ _ _ _ _ _ H H0). Qed.

Lemma find_segment : forall i T rs p cq A B m op j g gq t key k K own entry M c sigma tau es last h r r',
  i_order T = Some C_TypedTermOrder -> i_key T = RClass C_TypedTerm ->
  List.length rs = List.length (cells t) -> map_at T rs g (State M c) p ->
  table_in B cq gq t -> view NativeUnrBufferSource.kernel_anatomy own entry = State M c ->
  blocks h = State B m -> ends_alike t (stamped g p) r r' ->
  (forall v, r' = Normal v -> exists n, v = RVal (VIter (stamped g p) n)) ->
  runs_table (actual i) (Context key t M p (at_cell key) g)
    (InTable c sigma (TRunning (TCall false T 135 [HLoc (Slot (at_cell cq)); HLoc (Auto (at_cell key))] TReturn)
      [] (HStore (State [] c) (State M c) (State B m) op j))) es
    (InTable last tau (lands TReturn [] h r)) ->
  segment_run (AtSite (Site p cq A (State B m) op j)
    (actual i,(sigma,NativeUnrBufferHost.PRunning (Invoke 135 [RLoc p;RLoc (at_cell key)] k) K own entry)))
    (es ++ [exit_event r]) (AtClient (Site p cq A (blocks h) (operation h) (asked h))
      (response_point (actual i) tau own (at_clock entry (next (client h))) k K r' 0)).
Proof.
  intros * Order Key Count Map Table View Blocks Alike Iter Run.
  eapply member_complete.
  - exact (dispatch_lookup (actual i) sigma T rs p cq A (State B m) op j g key k K own entry M c t
             Order Key Count Map View).
  - eapply context_lookup; [exact Table|exact View].
  - exact Run.
  - eapply receive_lookup; [rewrite Blocks; exact Table|exact Alike|exact Iter].
Qed.

Lemma context_exact : forall p cq A n B m op j gq t g key k K own entry M c,
  table_in B cq gq t ->
  view NativeUnrBufferSource.kernel_anatomy own entry = State M c ->
  context_at (Site p cq (State A n) (State B m) op j) (waiting_for p cq g t (Keys.enc_key key) k K own entry) =
    Some (Context n t (held_key key c M) p (at_cell c) g).
Proof.
  intros p cq A n B m op j gq t g key k K own entry M c Tb View.
  assert (Clock : next (client entry) = c) by exact (f_equal next View).
  unfold context_at,waiting_for.
  cbn [node_store slot memory saved_call NativeUnrBufferHost.p_store NativeUnrBufferHost.p_args
       NativeUnrBufferHost.p_held VBool Z.b2z].
  rewrite (read_table_exact _ _ _ _ Tb), View, Clock. reflexivity.
Qed.

(* The policy is fixed before the caller chooses an evaluation order.
   The executable segment has no input for the remaining picks. They
   are computed by its comparator steps and survive both kinds of exit. *)
Theorem divisions_picks : forall i A n B m op j cq gq t dt key M c p g,
  table_in B cq gq t -> NativeCxxLogic.below m B -> (depth t < 2 ^ 28)%Z ->
  rows t = map division_row dt -> every Keys.key_fits dt -> Keys.key_fits key ->
  NativeCxxLogic.below c M -> map_at T_divisions (rows t) g (State M c) p -> own_object p ->
  let E := actual i in
  let v := Keys.enc_key key in
  let s := Site p cq (State A n) (State B m) op j in
  let ks := Auto (at_cell n) in
  let x := entering_table [HLoc (Slot (at_cell cq)); HVal v; HVal (VBool true)]
             (HStore (State [] (S c)) (State A n) (State B m) op j) in
  forall base,
  exists pre ns res d h r t' dt' M' g' f r' u
    (Walk : picked_walk E ks t (held_key key c M) p (at_cell c) g (S c) x (pre ++ noting ns) (lands TReturn [] h r)),
    let b := next (client h) in
    let s' := stored_at p cq h in
    search_result ks (eq (Some v)) t pre res /\
    division_change E t (division_row key) p M g res d ns t' M' g' b f r' /\
    outside (S c) f base u /\ inside d b base u /\
    alike E (replying (environment i) (table_reply i u)) /\
    memory (autos h) = A /\ private h /\
    (NoDup (map fst B) -> NativeUnrTableNames.numbered h) /\
    read_table (memory (blocks h)) cq = Some t' /\
    map_at T_divisions (rows t') g' (State M' f) p /\ ends_alike t' (stamped g' p) r r' /\
    forall sigma k K own entry,
      let start := (sigma,Running (Invoke 136 (division_args p key) k) K (State M c)) in
      let y := invoked E sigma p v k K own entry in
      NativeUnrBufferEndpoint.client_at i y start ->
      exists fs tau es saved,
        let target := (tau, ends k K (State M' f) r') in
        let actual_events := es ++ exit_event r :: List.repeat Tick (f - b) in
        let back := response_point E tau own (at_clock saved b) k K r' (f - b) in
        let final := response_point E tau own (at_clock saved f) k K r' 0 in
        fs <> [] /\ through_call i start (table_reply i u) fs target /\
        followed i Walk sigma es tau /\
        segment_run (AtSite s y) (es ++ [exit_event r]) (AtClient s' back) /\
        walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP
          back (List.repeat Tick (f - b)) final /\
        Forall defined actual_events /\ requests actual_events = requests fs /\
        (forall a j ds, In (RequestAt a j ds) fs -> c <= a < f) /\
        (forall F e, caused F fs e -> caused F actual_events e) /\
        NativeUnrBufferEndpoint.clock final = f /\ NativeUnrBufferEndpoint.client_at i final target /\
        writeback own p t' ns entry = Some saved /\ linked s' (at_clock saved f) gq t' dt' g'.
Proof.
  intros i A n B m op j cq gq t dt key M c p g Tb Bl Depth Rows Fit Key Low Mp Own E v s ks x base.
  destruct (divisions_run E [] A n B m op j cq gq t dt key M c p g TReturn []
             Tb Bl Depth Rows Fit Key Low Mp Own base)
    as (pre & ns & res & d & qs & last & h & r & t' & M' & g' & f & r' & old &
        Res & Script & Pick & Walk & Auto & Table & Map & Hand & Change & Le & Out & In & _).
  destruct (final_charge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change) as (Order & Time & _).
  destruct (last_policy i t key c M ns _ _ Time old) as (u & Keep & Quiet).
  assert (Picked : inside (S c) d old u) by (intros a L; apply Keep; lia).
  pose proof (Pick u Picked) as Taken.
  destruct (projected_keys _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change dt Rows Fit Key)
    as (dt' & Rows' & Fit').
  destruct (private_walk _ _ _ _ _ _ _ _ _ _ _ Walk (conj eq_refl Bl)) as [Safe Count].
  assert (Closed : private h) by (destruct r; exact Safe).
  pose proof (proj2 (proj1 (NoDup_cons_iff _ _) (proj1 (proj2 (proj2 Tb))))) as Unique.
  exists pre,ns,res,d,h,r,t',dt',M',g',f,r',u,Walk.
  split; [exact Res|]. split; [exact Change|].
  split; [intros a L; rewrite Keep by lia; exact (Out a L)|].
  split; [intros a L; rewrite Keep by lia; exact (In a L)|].
  split; [rewrite reply_table; intros a b ds; reflexivity|].
  split; [exact Auto|]. split; [exact Closed|].
  split; [intros Nodup; specialize (Count (conj Nodup Bl)); destruct r; exact Count|].
  split; [exact (read_table_exact _ _ _ _ Table)|]. split; [exact Map|]. split; [exact Hand|].
  intros sigma k K own entry start y Seen.
  destruct (entering _ _ _ _ _ _ _ _ _ _ Seen) as (Tidy & View & Tags & _).
  pose proof (separate_map _ _ _ _ _ _ _ Tags Mp Own) as Free.
  destruct (scheduled_call i u t key n c M p g x pre ns _ Walk qs last res d t' M' g' _ f r'
             Unique Low Mp Own Res Script Taken Change Quiet Map sigma)
    as (es & fs & tau & Follow & Cost & Call).
  destruct (scheduled_invocation i u sigma 136 (division_args p key) (State M c) fs tau (State M' f) r' Call k K)
    as [Through Give].
  destruct (resume_call i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mp Own Change ltac:(lia)
               _ _ sigma tau k K Give own entry Seen) as (saved & Write & Moves & After & Last).
  exists (Action Control :: fs),tau,es,saved.
  split; [discriminate|]. split; [exact Through|]. split; [exact Follow|].
  split.
  - destruct (followed_driver _ _ _ _ _ _ _ _ _ _ _ Walk _ _ _ Unique Follow) as (clock & Run).
    pose proof (dispatch_exact E sigma p cq (State A n) (State B m) op j g t v k K own entry M c
                  Mp Own View Free) as Send.
    pose proof (context_exact p cq A n B m op j gq t g key k K own entry M c Tb View) as Setup.
    eapply (segment_complete _ _ _ _ _ _ es clock tau h r Send Setup Run).
    pose proof (read_end_exact _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change Table Hand
                 own entry saved Write v k K) as End.
    destruct r; cbn [receive_site exit_state]; unfold resume_site; rewrite End; reflexivity.
  - split; [exact Moves|]. split.
    + apply Forall_app. split.
      * exact (emitted_safe _ _ _ _ _ _ _ _ _ _ _ Walk _ (followed_emitted _ _ _ _ _ _ _ _ _ _ _ Walk _ _ _ Follow)).
      * constructor; [destruct r; exact I|].
        apply Forall_forall. intros ev At. apply repeat_spec in At. subst ev. exact I.
    + split; [rewrite exit_requests; exact Cost|]. split.
      * pose proof (course_runs (environment i) (NativeUnrHost.entered captured) (opened captured)
           (table_reply i u) _ _ _ (proj1 Through)) as Actual.
        assert (Live : ~ spoiled (ends k K (State M' f) r')) by (intros [Bad|Bad]; destruct r'; discriminate).
        pose proof (proj2 (proj2 (NativeUnrBufferReturn.requests_between _ _ _ _ Actual Live))) as Range.
        destruct r'; exact Range.
      * split; [apply causes_transfer; rewrite exit_requests; exact Cost|].
        split; [exact After|]. split; [exact Last|]. split; [exact Write|].
        pose proof (projected_view _ _ _ _ _ _ _ _ _ Last) as Final.
        exact (conj Table (conj (proj2 Closed) (conj Rows' (conj Fit' (conj
                 (projected_map _ _ _ _ _ _ _ Map Final Free) Own))))).
Qed.

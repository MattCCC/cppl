From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrTableBuilder NativeUnrTableBirth NativeUnrTableArguments NativeUnrTableDepth NativeUnrTableRegistration
  NativeUnrTableRegistrationInput NativeUnrTableRegistrationFlow NativeUnrTableRegistrationBound
  NativeUnrTableRegistrationClient NativeUnrTableRegistrationConstrain NativeUnrTableRegistrationTerms
  NativeUnrTableRegistrationHost NativeUnrTableRegistrationPhysical NativeUnrTableRegistrationNext
  NativeUnrTableClientPath
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableInsertCalls NativeUnrTableParked NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource NativeUnrTableDispatch
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableSource NativeUnrTableRank NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTablePathStep NativeUnrTablePathRecurse NativeUnrTablePathFind NativeUnrTablePathMove.
From CppL Require Import NativeUnrTableIterators NativeUnrTablePathEmplace NativeUnrTableValuesPhysical NativeUnrTableValuesSource NativeUnrTableRecorded.
From CppL Require NativeUnrTableVariableSearch.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation compare_key := (NativeUnrTableDispatch.key_order C_TypedTermOrder).
Local Abbreviation turning := NativeCxxOrderBridge.turning.
Local Abbreviation entry := NativeUnrRun.kernel_enter.
Local Abbreviation opening := NativeUnrRun.kernel_open.
Local Abbreviation row_need := ([Row (i_key T_values) (i_value T_values)]).
Local Abbreviation key_by n := (Auto (at_cell n)).
Local Abbreviation at_exit M f r := (Stopped (NativeUnrTableStack.returned (State M f) r)).

(* The successful case records the actual slot of the returned node,
   even when this invocation finds a key that is already present. *)
Definition values_update rs t M p g row rs' t' N g' f h r :=
  let same := rs' = rs /\ t' = t /\ N = M /\ g' = g /\ f = next (client h) in
  match r with
  | Normal a => exists j made, a = put_answer (stamped g' p) j made /\
      if made then rs' = insert_at j row rs /\ g' = S g /\
        assign true M p (map_value T_values rs') = Some N /\
        f = next (client h) + digits (List.length rs) /\
        exists b, cells t' = insert_at j b (cells t)
      else same
  | Thrown _ => same
  end.

Definition values_outcome c M A B p g cq gq t rs row N f r h physical :=
  memory (autos h) = A /\ c <= next (autos h) /\
  NativeCxxLogic.below (next (blocks h)) (memory (blocks h)) /\
  (forall donor ys, holds_terms B donor ys -> holds_terms (memory (blocks h)) donor ys) /\
  exists rs' t' g',
    table_in (memory (blocks h)) cq gq t' /\
    values_kept (memory (blocks h)) t' rs' /\
    map_at T_values rs' g' (State N f) p /\
    ends_alike t' (stamped g' p) physical r /\
    values_update rs t M p g row rs' t' N g' f h r.

Definition copy_cost E es fs := exists first copies,
  requests es = first ++ copies /\ requests fs = first ++ flat_map (one_by_one E) copies.

Definition values_capture i sigma c M p g t addr expr x
    (post : NativeCxxLogic.heap -> nat -> ending rv -> hstore -> ending hrv -> Prop) :=
  let key := at_cell addr in
  exists u fs tau N f r events clock h physical,
    source i (table_reply i u)
      (sigma,Running (entry 137 [RLoc p;RLoc key;RLoc expr]) [] (State M c)) fs
      (tau,at_exit N f r) /\
    walk cursor event (table_step (actual i) (Context addr t M p key g))
      (InTable c sigma x) events (InTable clock tau (lands TReturn [] h physical)) /\
    Forall defined events /\ NativeUnrTableStack.charged (actual i) r (requests fs) /\
    copy_cost (actual i) fs events /\
    u = finish_code (collected (actual i) (Context addr t M p key g)
        (InTable c sigma x) events (turn (actual i))) clock /\
    post N f r h physical.

Definition values_run i sigma c M A B p g cq gq t rs row addr expr x :=
  values_capture i sigma c M p g t addr expr x (values_outcome c M A B p g cq gq t rs row).

(* The returned iterator's rank and insertion flag are those of the
   actual comparison dialogue. A refused comparison, row or copy can
   only propagate an allocation failure. *)
Definition value_position t kv (r : ending rv) :=
  match r with
  | Thrown e => NativeCxxLogic.only_allocation e
  | Normal a => forall p j made, Normal a = Normal (put_answer p j made) ->
    exists ks ms, search_result ks (eq (Some kv)) t ms (Normal (j,negb made)) /\
      Forall typed_mark ms
  end.

Definition values_ranked i sigma c M A B p g cq gq t rs row addr expr x :=
  values_capture i sigma c M p g t addr expr x
    (fun N f r h physical => value_position t (fst row) r /\
      values_outcome c M A B p g cq gq t rs row N f r h physical).

(* Run both sides from the same clock through the exact comparator
   dialogue. The physical receiver can contain trees in the rows. *)
Lemma values_body_ranked : forall i sigma c M A p g cq gq t rs names B m op part addr idx w s v x te rows,
  let key := at_cell addr in let expr := at_cell idx in
  let ks := Auto key in let kv := enc_typed w s v in let ex := enc_expression rows x in
  let X := eq (Some kv) in
  let start := values_start [] A c B m op part cq key expr TReturn [] in
  table_in B cq gq t -> (depth t < 2 ^ 28)%Z -> values_kept B t rs ->
  map fst rs = map VKeys.enc_key names -> every VKeys.key_fits names -> VKeys.key_fits (w,s,v) ->
  NativeCxxLogic.below c M -> NativeCxxLogic.below m B ->
  fetch M key = Some kv -> fetch A key = Some kv ->
  fetch M expr = Some ex -> fetch A expr = Some (expression_at te x) -> holds_terms B te rows ->
  map_at T_values rs g (State M c) p -> own_object p ->
  values_ranked i sigma c M A B p g cq gq t rs (kv,ex) addr expr start.
Proof.
  intros i sigma c M A p g cq gq t rs names B m op part addr idx w s v x te rows
    key expr ks kv ex X start Table Depth Held Names Fit Good Low Bound Key Phys Expr Physical Terms Mp Own.
  pose proof (proj2 (proj1 (NoDup_cons_iff _ _) (proj1 (proj2 (proj2 Table))))) as Unique.
  pose proof (shown_length _ _ _ _ (proj1 Held)) as Size.
  assert (Join : forall ms ns h physical u qs last res d N f r common copies,
    picked_walk (actual i) ks t M p key g c start (ms ++ noting ns)
      (lands TReturn [TCaller TReturn] h physical) ->
    search_result ks X t ms res -> script ks (cells t) ms qs last ->
    taken_script (actual i) u M (List.length (cells t)) p key g c qs last d ->
    (forall j, d <= j -> u j = 0) ->
    reports (turning (actual i) u) (find_row compare_key p (RLoc key) (List.length (cells t)))
      (State M c) (search_trace (actual i) M (List.length (cells t)) p key g c qs last d)
      (State M d) res ->
    wanted ns = common ++ flat_map (one_by_one (actual i)) copies ->
    tail_report i u p key expr rs M d res (common ++ copies) N f r ->
    (forall j b, res = Normal (j,b) -> NativeUnrTableStack.charged (actual i) r (common ++ copies)) ->
    (forall tau, carries i u tau (ends (values_put p key expr rs) [] (State M d) res)
       (common ++ copies) (tau,at_exit N f r)) ->
    (forall q i made, r = Normal (put_answer q i made) -> res = Normal (i,negb made)) ->
    (forall e, r = Thrown e -> NativeCxxLogic.only_allocation e) ->
    values_outcome c M A B p g cq gq t rs (kv,ex) N f r h physical ->
    values_ranked i sigma c M A B p g cq gq t rs (kv,ex) addr expr start).
  { intros ms ns h physical u qs last res d N f r common copies Steps Result Script Taken Silence Find
      Price Tail Charge End Position Kind Outcome.
    pose proof (finish_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ Steps) as Full.
    destruct (values_scheduled i u t addr expr c M p g w s v rs start _ _ Full ms ns qs last
      res d _ N f r Unique Low Key Size Mp eq_refl Result Script Taken Find Tail Charge End sigma)
      as (events & fs & tau & clock & Walk & Follow & Safe & Paid & (first & Bill & Cost) & Source).
    destruct (collected_script i addr t M p key g c _ _ _ Full sigma events tau Unique Follow Low ms ns
      qs last d u eq_refl Script Taken (turn (actual i)) (fun _ _ => eq_refl))
      as (cut & Recorded & Range & _ & Replay).
    destruct (same_receipt _ _ _ _ _ _ _ _ Walk _ _ _ Recorded) as (_ & <- & _).
    set (plan := finish_code (collected (actual i) (Context addr t M p key g)
      (InTable c sigma start) events (turn (actual i))) clock).
    assert (Use : taken_script (actual i) plan M (List.length (cells t)) p key g c qs last d).
    { apply Replay. intros j _. reflexivity. }
    assert (Finish : forall pick, carries i plan pick (ends (values_put p key expr rs) [] (State M d) res)
       (common ++ copies) (pick,at_exit N f r)).
    { intros pick. destruct (End pick) as (rest & Run & Due). exists rest. split;[|exact Due].
      destruct (course_interval _ _ _ _ _ Run ltac:(intros [Bad|Bad];destruct r;discriminate)) as (_ & _ & Again).
      apply Again. intros j Span.
      assert (Lo : d <= j) by (destruct res;exact (proj1 Span)).
      assert (Reads : plan j = u j).
      { unfold plan,finish_code. rewrite (proj2 (Nat.ltb_ge j clock) ltac:(lia)). symmetry. apply Silence. exact Lo. }
      unfold table_reply,reply_at. cbn [turning turn]. now rewrite Reads. }
    destruct (values_events i plan t addr expr c M p g w s v rs start _ _ Full ms ns qs last
      res d _ N f r Unique Low Key Size Mp eq_refl Result Script Use Finish sigma)
      as (events' & fs' & tau' & clock' & Actual & _ & (paid & Price' & Bill') & Replayed).
    destruct (same_receipt _ _ _ _ _ _ _ _ Walk _ _ _ Actual) as (<- & <- & <-).
    rewrite Bill in Price'. apply app_inv_tail in Price'. subst paid.
    assert (Same : requests fs' = requests fs) by now rewrite Bill',Cost.
    exists plan,fs',tau,N,f,r,events,clock,h,physical.
    split; [exact Replayed|]. split; [exact Walk|]. split; [exact Safe|]. split; [now rewrite Same|].
    split; [exists (first ++ common),copies;now rewrite Bill, Price, Bill', !app_assoc|].
    split; [reflexivity|].
    split; [|exact Outcome]. destruct r as [answer|err];[|exact (Kind _ eq_refl)].
    intros q rank made Answer.
    exists ks,ms. split; [rewrite <- (Position _ _ _ Answer);exact Result|].
    pose proof (walk_marks _ _ _ _ _ _ _ _ _ _ _ Steps) as Typed.
    apply Forall_app in Typed. exact (proj1 Typed). }
  destruct (values_started (actual i) [] M A c B m op part cq gq t rs names w s v p addr expr g
    TReturn [] Table Depth Held Names Fit Good Low Key Phys Mp) as (ms & y & Stop & Walk & Leads).
  destruct Stop as [ms j b C n Found Le _|ms e C n Failed Le _|ms j C n e Miss Le Serve _|
    ms j C J n k1 K1 Miss Serve Fresh _ _ Up].
  - assert (Hit : search_result ks X t ms (Normal (j,true))) by (exists b; exact Found).
    destruct (Leads ms [] _ (next C) (conj (eq_sym (app_nil_r _))
      (conj Hit (or_introl (conj eq_refl eq_refl))))) as (qs & last & Script & _ & Pick).
    destruct (Pick (fun _ => 0)) as (u & Out & Use).
    destruct (Use u (fun _ _ => eq_refl)) as [Taken Find].
    refine (Join ms [] (HStore C (State A n) (State B m) op part)
      (Normal (NativeUnrTableInsertCalls.present b)) u qs last _ (next C) M (next C)
      (Normal (put_answer (stamped g p) j false)) [] [] _ Hit Script Taken (fun j L => Out j (or_intror L)) Find eq_refl _ _ _ _ _ _).
    + now rewrite app_nil_r.
    + exact (library_put_there _ _ _ T_values compare_key p (RLoc key) (obtain (RLoc expr))
        rs j g (State M (next C)) (map_clock _ _ _ _ _ _ Mp)).
    + intros ? ? ? ? Bad. discriminate.
    + intros tau. cbn [ends]. rewrite values_put_is.
      exact (answer_sent i u tau _ _ _ _ _ _ (map_clock _ _ _ _ _ _ Mp) Own).
    + intros q rank made Eq. destruct made;[discriminate Eq|]. injection Eq as _ <-. reflexivity.
    + intros err Eq. discriminate.
    + split; [reflexivity|]. split; [exact Le|]. split; [exact Bound|].
      split; [intros; assumption|].
      exists rs,t,g. split; [exact Table|]. split; [exact Held|].
      split; [exact (map_clock _ _ _ _ _ _ Mp)|].
      split; [exact (proj1 (put_handed _ _ _ _ (descent_here _ _ _ _ _ _ Found)))|].
      exists j,false. repeat split.
  - assert (Fail : search_result ks X t ms (Thrown e)) by exact Failed.
    destruct (Leads ms [] _ (next C) (conj (eq_sym (app_nil_r _))
      (conj Fail (or_introl (conj eq_refl eq_refl))))) as (qs & last & Script & _ & Pick).
    destruct (Pick (fun _ => 0)) as (u & Out & Use).
    destruct (Use u (fun _ _ => eq_refl)) as [Taken Find].
    refine (Join ms [] (HStore C (State A n) (State B m) op part) (Thrown e)
      u qs last _ (next C) M (next C) (Thrown e) [] [] _ Fail Script Taken (fun j L => Out j (or_intror L)) Find eq_refl _ _ _ _ _ _).
    + now rewrite app_nil_r.
    + repeat split.
    + intros ? ? Bad. discriminate.
    + intros tau. eapply carries_step; [reflexivity|reflexivity|reflexivity|apply carries_here].
    + intros q rank made Eq;discriminate Eq.
    + intros err Eq. injection Eq as <-.
      exact (NativeUnrTableVariableSearch.variable_refusal _ _ _ _ _ _ _ _ _ _ _ _ _ Walk Failed).
    + split; [reflexivity|]. split; [exact Le|]. split; [exact Bound|].
      split; [intros; assumption|].
      exists rs,t,g. split; [exact Table|]. split; [exact Held|].
      split; [exact (map_clock _ _ _ _ _ _ Mp)|]. repeat split.
  - assert (Missed : search_result ks X t ms (Normal (j,false))) by exact Miss.
    destruct (Leads ms [Acquired (next C) row_need (Some e)] _ (next C)
      (conj eq_refl (conj Missed (or_intror (ex_intro _ _ (ex_intro _ _ eq_refl))))))
      as (qs & last & Script & _ & Pick).
    destruct (Pick (fun _ => 0)) as (u & Out & Use).
    destruct (Use u (fun _ _ => eq_refl)) as [Taken Find].
    refine (Join ms [Acquired (next C) row_need (Some e)]
      (HStore (tick C) (State A n) (State B m) op part) (Thrown e) u qs last _
      (next C) M (S (next C)) (Thrown e) [(next C,0,row_need)] []
      Walk Missed Script Taken (fun j L => Out j (or_intror L)) Find eq_refl _ _ _ _ _ _).
    + exact (library_put_refused (turning (actual i) u) entry opening T_values compare_key p
        (RLoc key) (obtain (RLoc expr)) rs j (State M (next C)) e Serve).
    + intros ? ? ? exc Eq _. injection Eq as <-. exists (next C),0,row_need.
      split; [now left|exact Serve].
    + intros tau. cbn [ends]. rewrite values_put_is. cbn [snd fst library_put sequel acquire].
      apply acquire_more. rewrite Serve.
      eapply carries_step; [reflexivity|reflexivity|reflexivity|apply carries_here].
    + intros q rank made Eq;discriminate Eq.
    + intros err Eq. injection Eq as <-. exact (serve_kind _ _ _ _ _ Serve).
    + split; [reflexivity|]. split; [exact Le|]. split; [exact Bound|].
      split; [intros; assumption|].
      exists rs,t,g. split; [exact Table|]. split; [exact Held|].
      split; [exact (map_clock _ _ _ _ _ _ Mp)|]. repeat split.
  - assert (Missed : search_result ks X t ms (Normal (j,false))) by exact Miss.
    destruct (Leads ms [Acquired (next C) row_need None] _ (next C)
      (conj eq_refl (conj Missed (or_intror (ex_intro _ _ (ex_intro _ _ eq_refl))))))
      as (qs & last & Script & _ & Pick).
    set (begin := after ex (after kv (S (next C)))).
    set (f := begin + digits (List.length (cells t))).
    destruct (Pick (fun _ => 0)) as (u & Out & Use).
    destruct (Use u (fun _ _ => eq_refl)) as [Taken Find].
    assert (Quiet : settles (turning (actual i) u) (List.length (cells t)) (State M begin) (State M f)).
    { apply (finish_quiet (actual i) (turn (actual i))). intros z R.
      unfold finish_code. rewrite (proj2 (Nat.ltb_ge z begin) (proj1 R)). apply Out. right.
      clear - R. unfold begin,after in R. destruct (owns_storage ex), (owns_storage kv);lia. }
    destruct (values_granted (actual i) u B m cq gq t c j [TCaller TReturn] J n k1 K1 (tick C)
      A op part addr idx w s v te rows x rs g M p f Up Table Bound
      (NativeUnrTableRank.descent_within _ _ _ _ _ _ Miss) Held Fresh Low Phys Physical
      Terms Key Expr Mp Own Quiet)
      as (rq & N & d & r & events & ns & h & physical & Lib & Run & Safe & Au & Le & Bound' &
        Cost & Time & Keep & Result).
    rewrite <- Size in Quiet.
    destruct (replay_copy i u M (S (next C)) key expr p rs j g w s v rows x f rq N d r
      Key Expr (map_clock _ _ _ _ _ _ Mp) Own Quiet Lib) as (Paid & Kind & Index & Schedule).
    refine (Join ms (Acquired (next C) row_need None :: ns) h physical u qs last _
      (next C) N d r [(next C,0,row_need)] rq _ Missed Script Taken (fun z L => Out z (or_intror L)) Find _ _ _ _ _ Kind _).
    + pose proof (finish_notes _ _ _ _ _ _ _ _ _ _ _ Walk _ _ _ Run Safe) as Done.
      now rewrite <- app_assoc in Done.
    + exact (f_equal (cons (next C,0,row_need)) Cost).
    + exact (library_put_granted (turning (actual i) u) entry opening T_values compare_key p
        (RLoc key) (obtain (RLoc expr)) rs j (State M (next C)) rq (State N d) r Serve Lib).
    + intros ? ? ? exc Eq Storage.
      destruct (Paid exc Eq Storage) as (a & q & ds & In & Fail).
      exists a,q,ds. split; [now right|exact Fail].
    + intros tau. cbn [ends]. rewrite values_put_is. cbn [snd fst library_put sequel acquire].
      apply acquire_more. rewrite Serve. exact (Schedule tau).
    + intros q rank made Eq. pose proof (Index _ Eq) as Rank.
      destruct made;[|discriminate Rank]. injection Rank as _ ->. reflexivity.
    + split; [exact Au|]. split; [exact Le|]. split; [exact Bound'|]. split; [exact Keep|].
      destruct physical as [a|err], r as [b|err']; try contradiction Result.
      * destruct Result as (t' & z & Tbl & Cells & Kept & Map & Write & End & Hand).
        exists (insert_at j (kv,ex) rs),t',(S g).
        split; [exact Tbl|]. split; [exact Kept|]. split; [exact Map|]. split; [exact Hand|].
        exists j,true. split; [exact (Index _ eq_refl)|].
        split; [reflexivity|]. split; [reflexivity|]. split; [exact Write|].
        split; [rewrite Size, Time; exact End|now exists z].
      * destruct Result as (Eq & Tbl & Kept & Unchanged & Clock).
        change (N = M) in Unchanged. subst N.
        exists rs,t,g. split; [exact Tbl|]. split; [exact Kept|].
        split; [exact (map_clock _ _ _ _ _ _ Mp)|]. split; [exact Eq|].
        repeat split; exact Clock.
Qed.

Lemma values_body : forall i sigma c M A p g cq gq t rs names B m op part addr idx w s v x te rows,
  let key := at_cell addr in let expr := at_cell idx in
  let ks := Auto key in let kv := enc_typed w s v in let ex := enc_expression rows x in
  let X := eq (Some kv) in
  let start := values_start [] A c B m op part cq key expr TReturn [] in
  table_in B cq gq t -> (depth t < 2 ^ 28)%Z -> values_kept B t rs ->
  map fst rs = map VKeys.enc_key names -> every VKeys.key_fits names -> VKeys.key_fits (w,s,v) ->
  NativeCxxLogic.below c M -> NativeCxxLogic.below m B ->
  fetch M key = Some kv -> fetch A key = Some kv ->
  fetch M expr = Some ex -> fetch A expr = Some (expression_at te x) -> holds_terms B te rows ->
  map_at T_values rs g (State M c) p -> own_object p ->
  values_run i sigma c M A B p g cq gq t rs (kv,ex) addr expr start.
Proof.
  intros i sigma c M A p g cq gq t rs names B m op part addr idx w s v x te rows
    key expr ks kv ex X start Table Depth Held Names Fit Good Low Bound Key Phys Expr Physical Terms Mp Own.
  destruct (values_body_ranked i sigma c M A p g cq gq t rs names B m op part addr idx w s v x te rows
    Table Depth Held Names Fit Good Low Bound Key Phys Expr Physical Terms Mp Own)
    as (u & fs & tau & N & f & r & events & clock & h & physical & Run & Walk & Safe & Paid & Cost & Read & _ & Outcome).
  exists u,fs,tau,N,f,r,events,clock,h,physical.
  exact (conj Run (conj Walk (conj Safe (conj Paid (conj Cost (conj Read Outcome)))))).
Qed.

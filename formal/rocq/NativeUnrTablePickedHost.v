(* Bridge a divisions_.try_emplace run to the answering host.
   Keep the requests from this drawing and the physical witnesses for
   each of them. At return use the actual continuation and remaining
   picks. The host can consume the final consult before resuming the
   client, and both projections then agree on the clock. *)

From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelOrderedTable
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrCalls NativeUnrBufferMachine NativeUnrKernelMembers
  NativeUnrTableMachine NativeUnrTableSource NativeUnrTableCode NativeUnrTableLogic NativeUnrTableTree
  NativeUnrTableMembers NativeUnrTableSites NativeUnrTableParked NativeUnrTableStored
  NativeUnrChoices NativeUnrTableSearch NativeUnrTableAgreement NativeUnrTableCompared NativeUnrTableTurns
  NativeUnrSpecialSource NativeUnrTableStack NativeUnrTableDispatch NativeUnrTableCallbacks NativeUnrTableQuestions
  NativeUnrTablePicked NativeUnrTablePickedWalk NativeUnrTablePickedPolicy NativeUnrTablePickedDivisions.
From CppL Require NativeUnrRun NativeUnrMarks NativeCxxOrderBridge NativeCxxLogic NativeUnrAnswering NativeUnrBufferReturn
  NativeUnrBufferHost NativeUnrBufferClient NativeUnrBufferSource NativeUnrBufferJoin NativeUnrBufferEvidence
  NativeUnrBufferEndpoint
  NativeUnrNesting NativeUnrOpaque NativeUnrBufferTags NativeUnrBufferAgreement.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation turning := NativeCxxOrderBridge.turning.
Local Abbreviation run_entry := NativeUnrRun.kernel_enter.
Local Abbreviation run_open := NativeUnrRun.kernel_open.


(* Record events on the given physical walk. Each segment uses exactly
   its original truns witness, and the intervening callback is a run on
   the actual pair of addresses. *)
Inductive emitted {E ks t M p q g} : forall {c x ms y},
  picked_walk E ks t M p q g c x ms y -> list event -> Prop :=
| EmittedEnd : forall c x es ns y Steps Def,
    emitted (WalkEnd E ks t M p q g c x es ns y Steps Def) es
| EmittedAsk : forall c x es h a b k K z d r tail y Steps Def Cl Rank L R Le Typed Pick More body rest,
    runs E run_entry run_open
      (callback (fst (row_places g p q z)) (snd (row_places g p q z)) (State M (c + code_width (List.length (cells t)))))
      body (answer r (State M d)) ->
    emitted More rest ->
    emitted (WalkAsk E ks t M p q g c x es h a b k K z d r tail y Steps Def Cl Rank L R Le Typed Pick More)
      (es ++ body ++ rest).

Lemma emitted_safe : forall E ks t M p q g c x ms y (Walk : picked_walk E ks t M p q g c x ms y) fs,
  emitted Walk fs -> Forall defined fs.
Proof.
  intros E ks t M p q g c x ms y Walk fs Run.
  induction Run as [c x es ns y Steps Def | c x es h a b k K z d r tail y Steps Def Cl Rank L R Le Typed Pick More
                    body rest Body _ IH]; [exact Def|].
  apply Forall_app. split; [exact Def|]. apply Forall_app. split; [|exact IH].
  eapply runs_defined; [exact Body|destruct r; discriminate].
Qed.

(* The platform need not give the same requests on different picks.
   Its comparator does give one final clock on all completed runs. *)
Lemma returned_at : forall E M n p q g c z d r h a b es f,
  NativeCxxLogic.below c M ->
  key_at_both h a M (fst (row_places g p q z)) -> key_at_both h b M (snd (row_places g p q z)) ->
  picked_comparison E M c n p q g z d r ->
  runs E run_entry run_open
    (callback (fst (row_places g p q z)) (snd (row_places g p q z)) (State M (c + code_width n)))
    es (answer r (State M f)) -> d = f.
Proof.
  intros E M n p q g c z d r h a b es f Low (v & V & _ & L) (w & W & _ & R) (plan & _ & _ & Pick) Body.
  destruct (comparator_runs E M (c + code_width n) _ _ v w
             (NativeCxxLogic.below_later _ _ _ Low (Nat.le_add_r _ _)) L R V W) as (d' & r' & _ & _ & Run).
  destruct (Pick (fun _ => 0) 0) as (seen & Draw & _).
  destruct (leads_ends _ _ _ _ _ _ Run _ _ (drawn_runs _ _ _ _ _ _ _ _ Draw)) as [First _].
  destruct (leads_ends _ _ _ _ _ _ Run _ _ Body) as [Second _].
  rewrite <- Second in First. destruct r; injection First as Eq; exact Eq.
Qed.


Scheme picked_walk_dep := Induction for picked_walk Sort Prop.

Theorem emitted_trace : forall E ks t M p q g c x ms y (Walk : picked_walk E ks t M p q g c x ms y),
  off_storage ks -> NoDup (cells t) -> NativeCxxLogic.below c M ->
  forall pre ns qs last d rs, ms = pre ++ noting ns -> script ks (cells t) pre qs last ->
  search_trace E M (List.length (cells t)) p q g c qs last d rs ->
  exists fs, emitted Walk fs /\ requests fs = rs ++ wanted ns.
Proof.
  intros E ks t M p q g c x ms y Walk Apart Unique.
  induction Walk as [c x es notes y Steps Def|c x es h a b k K z f reply tail y Steps Def Cl Rank L R Le Typed Pick More IH]
    using picked_walk_dep;
     intros Low pre ns qs last d rs Eq Script Trace.
  - destruct qs as [|[q' bit] qs].
    + destruct last as [[q' e]|].
      * destruct Script as (xs & l & v & -> & Ans & _). inversion Ans; subst. destruct notes; discriminate.
      * inversion Script; subst. apply (f_equal notes_of) in Eq.
        cbn [app] in Eq. rewrite !notes_of_noting in Eq. subst notes.
        destruct Trace as [_ ->]. exists es. split; [constructor|exact (truns_questions _ _ _ _ _ _ Steps)].
    + destruct (script_step _ _ _ _ _ _ _ Script) as (l & v & s & u & rest & -> & _). destruct notes; discriminate.
  - assert (Low' : NativeCxxLogic.below f M) by (eapply NativeCxxLogic.below_later; [exact Low|lia]).
    destruct qs as [|[q' bit] qs].
    + destruct last as [[q' e]|].
      * destruct Script as (xs & l & v & -> & Ans & Pos). inversion Ans; subst.
        destruct reply as [bit|ex]; [discriminate|]. injection Eq as -> -> -> ->.
        rewrite <- (one_rank _ _ _ _ _ _ Apart Unique Rank Pos) in Trace.
        destruct Trace as (body & -> & Run & _).
        pose proof (returned_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Low L R Pick Run) as <-.
        destruct (IH Low' [] ns [] None (f + digits (List.length (cells t))) []
                     eq_refl (Forall2_nil _) (conj eq_refl eq_refl)) as (rest & Done & Costs).
        exists (es ++ body ++ rest). split; [econstructor; eassumption|].
        unfold requests in *. rewrite !flat_map_app, (truns_questions _ _ _ _ _ _ Steps), Costs. reflexivity.
      * inversion Script; subst. destruct reply,ns; discriminate.
    + destruct (script_step _ _ _ _ _ _ _ Script) as (l & v & s & u & rest & -> & Pos & Tail).
      destruct reply as [bit'|ex]; [|discriminate]. injection Eq as -> -> _ _ -> ->.
      rewrite <- (one_rank _ _ _ _ _ _ Apart Unique Rank Pos) in Trace.
      destruct Trace as (mid & first & later & -> & (body & -> & Run & _) & Calls).
      pose proof (returned_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Low L R Pick Run) as <-.
      destruct (IH Low' rest ns qs last d later eq_refl Tail Calls) as (after & Done & Costs).
      exists (es ++ body ++ after). split; [econstructor; eassumption|].
      unfold requests in *. rewrite !flat_map_app, (truns_questions _ _ _ _ _ _ Steps), Costs.
      cbn [flat_map app]. apply app_assoc.
Qed.


(* Host picks advance only at Arrange. Follow the remaining picks of the
   actual drawing, irrespective of how many other steps each stack takes. *)
Local Abbreviation host_course i := (course drawing reply event count (stepping i)).
Local Abbreviation host_reaches i := (reaches drawing reply event count (stepping i)).

Lemma leads_course : forall i pi P x y,
  leads (replying (environment i) pi) run_entry run_open P x y ->
  forall sigma, exists es tau, host_course i pi (sigma,x) es (tau,y) /\ P es.
Proof.
  intros i pi P x y Run. induction Run as [P x Here|P x y Go All IH]; intro sigma.
  - exists [],sigma. split; [constructor|exact Here].
  - destruct (progress (replying (environment i) pi) run_entry run_open (sigma 0) x)
      as [[o ->]|(e & z & Step)].
    + destruct Go as (pick & e & z & Bad). discriminate.
    + destruct (IH _ _ _ Step (rest_of x sigma)) as (es & tau & C & Paid).
      exists (e :: es),tau. split; [|exact Paid].
      eapply NativeUnrAdaptive.Go; [|exact C]. unfold stepping. rewrite pace_on. cbn [fst snd].
      rewrite same_entered, same_opened, Step. reflexivity.
Qed.

Definition table_reply i u := reply_at (turning (allocator (environment i)) u).
Lemma reply_table : forall i u, replying (environment i) (table_reply i u) = turning (allocator (environment i)) u.
Proof. intros. reflexivity. Qed.

(* Neither the start nor the intermediate points of a returning
   course are lost. Transfer uses just the interval of this course,
   with no global assumption about the surrounding program. *)
Lemma course_interval : forall i pi d es z, host_course i pi d es z -> ~ lost z ->
  ~ lost d /\ count d <= count z /\
  forall next_policy, (forall j, count d <= j < count z -> next_policy j = pi j) ->
    host_course i next_policy d es z.
Proof.
  intros i pi d es z C. induction C as [d|d e w es z Step Run IH]; intro Live.
  - split; [exact Live|]. split; [lia|intros; constructor].
  - destruct (IH Live) as (Safe & Le & Later).
    assert (Good : ~ lost d).
    { pose proof (course_runs (environment i) (NativeUnrHost.entered captured) (opened captured)
        pi d [e] w (NativeUnrAdaptive.Go _ _ _ _ _ _ _ _ _ _ _ Step (Still _ _ _ _ _ _ _))) as One.
      exact (proj1 (NativeUnrBufferReturn.requests_between _ _ _ _ One Safe)). }
    unfold on in Step.
    destruct (pace_local (environment i) (NativeUnrHost.entered captured) (opened captured)
                (pi (count d)) d e w Step) as [Up|[Free [Bad|Eq]]]; [|contradiction|].
    + split; [exact Good|]. split; [lia|]. intros next_policy Same.
      eapply NativeUnrAdaptive.Go; [unfold on; rewrite Same by lia; exact Step|].
      apply Later. intros j L. apply Same; lia.
    + split; [exact Good|]. split; [lia|]. intros next_policy Same.
      eapply NativeUnrAdaptive.Go; [exact (Free _)|]. apply Later. intros j L. apply Same; lia.
Qed.

Lemma prior_course : forall i pi d0 d, host_reaches i pi d0 d -> exists es, host_course i pi d0 es d.
Proof.
  intros i pi d0 d Before. induction Before as [|w e d _ [es C] Step].
  - exists []. constructor.
  - exists (es ++ [e]). eapply course_app; [exact C|]. eapply NativeUnrAdaptive.Go; [exact Step|constructor].
Qed.

Definition through_call i (d : drawing) (pi : nat -> reply) es (z : drawing) :=
  host_course i pi d es z /\
  (forall G, NativeUnrBufferJoin.led i G d -> exists H, NativeUnrBufferJoin.led i H z) /\
  forall next_policy, (forall j, count d <= j < count z -> next_policy j = pi j) ->
   host_course i next_policy d es z /\
   forall d0 old, host_reaches i old d0 d ->
     (forall j, j < count d -> next_policy j = old j) -> host_reaches i next_policy d0 z.

Lemma keep_course : forall i d pi es z, host_course i pi d es z -> ~ lost z -> through_call i d pi es z.
Proof.
  intros i d pi es z C Live. split; [exact C|].
  split; [exact (NativeUnrBufferEvidence.course_led i pi d es z C)|].
  intros next_policy Match.
  destruct (course_interval _ _ _ _ _ C Live) as (Good & Le & Move).
  pose proof (Move _ Match) as Run. split; [exact Run|]. intros d0 old Before Prefix.
  destruct (prior_course _ _ _ _ Before) as (pre & Steps).
  destruct (course_interval _ _ _ _ _ Steps Good) as (_ & _ & Shift).
  eapply NativeUnrAnswering.course_reached; [exact Run|].
  eapply NativeUnrAnswering.course_reached; [apply Shift; intros j L; apply Prefix; lia|constructor].
Qed.

Lemma causes_transfer : forall es fs, requests es = requests fs ->
  forall E e, caused E fs e -> caused E es e.
Proof.
  intros es fs Same E e (d & j & ds & At & Serve).
  exists d,j,ds. split; [|exact Serve]. apply asked_for. rewrite Same.
  apply in_flat_map. exists (RequestAt d j ds). split; [exact At|now left].
Qed.


(* Across a suspended body, ignore its local grants. Each Invoke or
   Apply adds one, and unwinding a Caller removes it. Even Enter with
   an explicit Caller frame cannot give the old caller a new grant. *)
Local Abbreviation grants := NativeUnrOpaque.grants.
Local Abbreviation objects := NativeUnrOpaque.objects.
Local Abbreviation ghosted := NativeUnrBufferJoin.ghosted.
Local Abbreviation led := NativeUnrBufferJoin.led.
Local Abbreviation accounts := NativeUnrBufferEndpoint.accounts.
Local Abbreviation callers := NativeUnrNesting.callers.

Definition local_depth (x : config) :=
  match x with Running _ K _ | Unwound _ K _ => S (callers K) | Stopped _ => 0 end.

Lemma skip_more : forall A n (xs : list A), incl (skipn (S n) xs) (skipn n xs).
Proof.
  intros A n. induction n as [|n IH]; intros [|x xs]; try apply incl_refl.
  - intros z In. right. exact In.
  - apply IH.
Qed.

Lemma skip_tail : forall A n (xs : list A), skipn n (tl xs) = skipn (S n) xs.
Proof. intros A n [|x xs]; [apply skipn_nil|reflexivity]. Qed.

Lemma outer_grants : forall E enter open pick x e y, step E enter open pick x = Some (e,y) ->
  ~ spoiled y -> forall starts member gives yields G k K,
  incl (skipn (local_depth y) (grants (NativeUnrOpaque.after starts member gives yields G (suspend k K x))))
       (skipn (local_depth x) (grants G)).
Proof.
  intros E enter open pick [cmd F s|u F s|o] e y S Live starts member gives yields G k K;
    [destruct cmd; cbn [step NativeUnrMachine.perform] in S |
     cbn [step] in S; unfold NativeUnrMachine.unwind in S | discriminate].
  all: repeat match type of S with context [match ?z with _ => _ end] => destruct z end; unfold NativeUnrMachine.wrong in S;
    injection S as <- <-; try solve [exfalso; apply Live; left; reflexivity | exfalso; apply Live; right; reflexivity].
  all: cbn [suspend NativeUnrOpaque.after grants local_depth callers app]; try apply incl_refl;
    try solve [rewrite skip_tail; apply incl_refl].
  all: try solve [destruct f; cbn [callers]; first [apply incl_refl|apply skip_more]].
  all: destruct (starts i); [destruct args as [|[a|a|a] [|b rest]]|]; apply incl_refl.
Qed.


Definition covered (own : nat -> bool) (G : NativeUnrOpaque.ghost) (n : nat) :=
  forall a, own a = true -> In a (objects G) /\ ~ In (Some a) (map fst (skipn n (grants G))).

Lemma covered_after : forall x G n m own,
  incl (skipn m (grants (ghosted G x))) (skipn n (grants G)) ->
  covered own G n -> covered own (ghosted G x) m.
Proof.
  intros x G n m own Keep Prior a Held. destruct (Prior a Held) as [Obj Free]. split.
  - unfold ghosted.
    destruct (NativeUnrOpaque.after_held (NativeUnrMarks.mark_begins NativeUnrRun.kernel_marks)
      (NativeUnrMarks.mark_member NativeUnrRun.kernel_marks)
      (fun _ => NativeUnrOpaque.Shared) (fun _ => NativeUnrOpaque.Shared) G x) as [Old|(i & p & k & K & s & _ & _ & Old)];
      rewrite Old; [exact Obj|right; exact Obj].
  - intro Bad. apply Free. apply in_map_iff in Bad as (pair & Same & In).
    apply in_map_iff. exists pair. exact (conj Same (Keep _ In)).
Qed.

Lemma invoke_grants : forall starts member gives yields G j args k K s,
  skipn 1 (grants (NativeUnrOpaque.after starts member gives yields G
                      (Running (Invoke j args k) K s))) = grants G.
Proof.
  intros. cbn [NativeUnrOpaque.after]. destruct (starts j); [destruct args as [|[a|a|a] [|b rest]]|]; reflexivity.
Qed.

Definition under_caller k K (d : drawing) := (fst d, suspend k K (snd d)).

Lemma suspend_course : forall i pi d fs z, host_course i pi d fs z -> ~ lost z ->
  forall k K, host_course i pi (under_caller k K d) fs (under_caller k K z) /\
  forall own G, led i G (under_caller k K d) -> covered own G (local_depth (snd d)) ->
    exists H, led i H (under_caller k K z) /\ covered own H (local_depth (snd z)).
Proof.
  intros i pi d fs z C. induction C as [d|[sigma x] e w fs z One Rest IH]; intros Live k K.
  - split; [constructor|]. intros own G Lead Free. exists G. exact (conj Lead Free).
  - destruct (IH Live k K) as [After Keep]. pose proof (proj1 (course_interval _ _ _ _ _ Rest Live)) as Good.
    unfold stepping in One. rewrite pace_on in One. cbn [fst snd] in One.
    destruct (step _ _ _ _ x) as [[ev y]|] eqn:Step; [|discriminate One].
    injection One as -> <-.
    assert (Run : on drawing reply event count (stepping i) pi (under_caller k K (sigma,x)) =
                  Some (e,under_caller k K (rest_of x sigma,y))).
    { unfold stepping. rewrite pace_on. cbn [under_caller fst snd].
      rewrite (suspended_step _ _ _ k K _ _ _ _ Step). destruct x; [reflexivity|reflexivity|discriminate Step]. }
    split; [eapply NativeUnrAdaptive.Go; [exact Run |exact After]|].
    intros own G Lead Free. eapply Keep.
    + exact (NativeUnrBufferJoin.LedNext _ _ _ _ _ _ Lead Run).
    + eapply covered_after; [eapply outer_grants; [exact Step|exact Good]|exact Free].
Qed.


(* Choose the course of the body before suspending it on the caller's
   stack. This keeps the actual sequence of unused picks, including on
   exception, and restores accounts for every held FrameBuffer. *)
Lemma invocation_body : forall i pi j args s P t r,
  reports (replying (environment i) pi) (Invoke j args) s P t r ->
  forall sigma k K,
  let start := (sigma,Running (Invoke j args k) K s) in
  exists fs tau, fs <> [] /\ P (requests (Action Control :: fs)) /\
    through_call i start pi (Action Control :: fs) (tau, ends k K t r) /\
    host_course i pi (sigma,Running (run_entry j args) [] s) fs
      (tau,Stopped (NativeUnrTableStack.returned t r)) /\
    forall own G, led i G start -> accounts own G -> exists H, led i H (tau, ends k K t r) /\ accounts own H.
Proof.
  intros i pi j args s P t r Body sigma k K start.
  pose proof (invoke_body _ _ _ j args s _ t r (Body Return [])) as Lead.
  destruct (leads_course _ _ _ _ _ Lead sigma) as (es & tau & C & Paid).
  assert (Safe : ~ lost (tau,Stopped (NativeUnrTableStack.returned t r))).
  { intros [Bad|Bad]; destruct r; discriminate. }
  destruct (suspend_course _ _ _ _ _ C Safe k K) as [Moves Keep].
  set (next := (sigma,Running (run_entry j args) (Caller k :: K) s)).
  assert (First : on drawing reply event count (stepping i) pi start = Some (Action Control,next)).
  { unfold stepping. rewrite pace_on, same_entered, same_opened. reflexivity. }
  unfold under_caller in Moves,Keep. cbn [fst snd] in Moves,Keep. rewrite suspended_end in Moves,Keep.
  exists es,tau. split.
  - intros ->. inversion C.
  - split; [exact Paid|]. split.
    + eapply keep_course.
      * eapply NativeUnrAdaptive.Go; [exact First|exact Moves].
      * intros [Bad|Bad]; destruct r; discriminate.
    + split; [exact C|]. intros own G Before Prior. unfold accounts in Prior |- *.
      pose proof (NativeUnrBufferJoin.LedNext _ _ _ (pi (count start)) _ _ Before First) as Entered.
      assert (Cover : covered own (ghosted G (snd start)) 1).
      { apply (covered_after _ _ 0); [unfold ghosted, start; cbn [snd]; rewrite invoke_grants; apply incl_refl|exact Prior]. }
      destruct (Keep own _ Entered Cover) as (H & After & Free). exists H. exact (conj After Free).
Qed.

Lemma invocation_course : forall i pi j args s P t r,
  reports (replying (environment i) pi) (Invoke j args) s P t r ->
  forall sigma k K,
  let start := (sigma,Running (Invoke j args k) K s) in
  exists fs tau, fs <> [] /\ P (requests (Action Control :: fs)) /\
    through_call i start pi (Action Control :: fs) (tau, ends k K t r) /\
    forall own G, led i G start -> accounts own G -> exists H, led i H (tau, ends k K t r) /\ accounts own H.
Proof.
  intros * Run sigma k K.
  destruct (invocation_body _ _ _ _ _ _ _ _ Run sigma k K)
    as (es & tau & More & Paid & Path & _ & Restore).
  exists es,tau. exact (conj More (conj Paid (conj Path Restore))).
Qed.

Lemma separate_map : forall own M c T rows g p, NativeUnrBufferTags.tagged own M ->
  map_at T rows g (State M c) p -> own_object p -> own (root p) = false.
Proof.
  intros own M c T rows g p Tags (v & Look & _ & Path) [_ Fields].
  destruct (own (root p)) eqn:Owned; [|reflexivity].
  destruct (Tags _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Look) Owned) as (kind & xs & Same).
  cbn [contents] in Same. subst v. destruct (NativeCxxValue.path p) as [|st tail]; [discriminate|].
  destruct (Forall_inv Fields) as [field ->]. discriminate.
Qed.

Lemma division_tags : forall E t row p M g res d ns t' M' g' b f r,
  division_change E t row p M g res d ns t' M' g' b f r ->
  forall own, NativeUnrBufferTags.tagged own M -> own (root p) = false -> NativeUnrBufferTags.tagged own M'.
Proof.
  intros E t row p M g [[i [|]]|e] d ns t' M' g' b f r Change own Tags Free;
    cbn [division_change] in Change.
  - destruct Change as (_ & _ & _ & _ & _ & -> & _). exact Tags.
  - destruct (serve E d 0 _).
    + destruct Change as (_ & _ & _ & _ & _ & -> & _). exact Tags.
    + destruct Change as (_ & _ & _ & _ & _ & _ & _ & Assign).
      exact (NativeUnrBufferTags.tagged_assign _ _ _ _ _ _ Tags Free Assign).
  - destruct Change as (_ & _ & _ & _ & _ & -> & _). exact Tags.
Qed.


(* Only the successful grant leaves a last consult. Charge its digits
   using actual Choose/Tick steps of the host. There is no step of the
   physical table machine that can silently change a clock. *)
Definition final_digits (t : tree) (ns : list note) :=
  match ns with [Acquired _ _ None] => digits (List.length (cells t)) | _ => 0 end.

Lemma final_charge : forall E t row p M g res d ns t' M' g' b f r,
  division_change E t row p M g res d ns t' M' g' b f r ->
  d <= b /\ f = b + final_digits t ns /\ (forall e, r = Thrown e -> final_digits t ns = 0).
Proof.
  intros E t row p M g [[i [|]]|e] d ns t' M' g' b f r Change; cbn [division_change] in Change.
  - destruct Change as (-> & -> & -> & -> & _). cbn [final_digits]. rewrite Nat.add_0_r. repeat split; auto.
  - destruct (serve E d 0 _) as [e|].
    + destruct Change as (-> & -> & -> & -> & _). cbn [final_digits]. rewrite Nat.add_0_r.
      split; [lia|]. split; reflexivity.
    + destruct Change as (-> & -> & -> & -> & _).
      split; [lia|]. split; [reflexivity|intros e Bad; discriminate].
  - destruct Change as (-> & -> & -> & -> & _). cbn [final_digits]. rewrite Nat.add_0_r. repeat split; auto.
Qed.

(* Member calls must dispatch. Gives denotes the implicit move constructor,
   whose transfer and cleanup are handled by the ownership proofs. *)
Definition table_member j :=
  match NativeUnrMarks.table_at NativeUnrRun.kernel_marks j with
  | None | Some NativeUnrMarks.Gives => false
  | Some _ => true
  end.
Definition calls_table (c : command) :=
  match c with Invoke j _ _ => table_member j | _ => false end.
Definition at_table (p : NativeUnrBufferEndpoint.point) :=
  match snd (snd p) with
  | NativeUnrBufferHost.PRunning c _ _ _ => calls_table c
  | _ => false
  end.
Definition non_table_step (p : NativeUnrBufferEndpoint.point) :=
  if at_table p then None else NativeUnrBufferEndpoint.stepP p.

Lemma non_table_step_exact : forall p e q, non_table_step p = Some (e,q) ->
  at_table p = false /\ NativeUnrBufferEndpoint.stepP p = Some (e,q).
Proof.
  intros * Step. unfold non_table_step in Step. destruct (at_table p);[discriminate|now split].
Qed.

Local Abbreviation host_walk := (NativeUnrAdaptive.walk NativeUnrBufferEndpoint.point event non_table_step).
Local Abbreviation at_host := NativeUnrBufferEndpoint.clock.
Local Abbreviation client_view := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy).

Lemma host_digits : forall E sigma own k K n h said,
  host_walk (E,(sigma,NativeUnrBufferHost.PRunning (turn_number n said (fun _ => k)) K own h))
    (List.repeat Tick n) (E,(sigma,NativeUnrBufferHost.PRunning k K own (Nat.iter n ticked h))).
Proof.
  intros E sigma own k K n. induction n as [|n IH]; intros h said.
  - constructor.
  - rewrite Nat.iter_succ_r. cbn [List.repeat]. eapply NativeUnrAdaptive.Move.
    + reflexivity.
    + exact (IH (ticked h) (2 * said + (turn E (next (client h))) mod 2)).
Qed.

Definition response_point E sigma own h k K (r : ending rv) width : NativeUnrBufferEndpoint.point :=
  (E,(sigma,match r with
     | Normal v => NativeUnrBufferHost.PRunning (turn_number width 0 (fun _ => k v)) K own h
     | Thrown e => NativeUnrBufferHost.PUnwound e K own h
     end)).

Lemma finish_digits : forall E sigma own h k K r n,
  (forall e, r = Thrown e -> n = 0) ->
  host_walk (response_point E sigma own h k K r n) (List.repeat Tick n)
    (response_point E sigma own (Nat.iter n ticked h) k K r 0).
Proof.
  intros E sigma own h k K [v|e] n No.
  - exact (host_digits E sigma own (k v) K n h 0).
  - rewrite (No e eq_refl). constructor.
Qed.

Lemma digits_store : forall h n, Nat.iter n ticked h = at_clock h (next (client h) + n).
Proof.
  intros h n. induction n as [|n IH].
  - rewrite Nat.add_0_r. destruct h as [[M c] A B op j]. reflexivity.
  - rewrite Nat.iter_succ, IH, Nat.add_succ_r. reflexivity.
Qed.

Theorem digits_preserve : forall h n, let h' := Nat.iter n ticked h in
  (forall l, spot_fetch h' l = spot_fetch h l) /\
  (forall E own, NativeUnrBufferHost.tidy E own h -> NativeUnrBufferHost.tidy E own h') /\
  forall own, client_view own h' = State (memory (client_view own h)) (next (client h) + n).
Proof.
  intros h n h'. split.
  - unfold h'. rewrite digits_store. destruct h. intros l. apply fetch_clock.
  - unfold h'. clear h'. induction n as [|n IH].
    + split; [intros E own T; exact T|]. rewrite Nat.add_0_r. intros own. reflexivity.
    + rewrite Nat.iter_succ. split.
      * intros E own T. apply NativeUnrBufferHost.tidy_ticked, (proj1 IH E own T).
      * intros own. rewrite NativeUnrBufferClient.ticked_view, (proj2 IH), Nat.add_succ_r. reflexivity.
Qed.


(* In the projection of the caller that holds the live FrameBuffers,
   put back the map only for an insertion. The assigned place can be
   a field of an object. Its enclosing cell cannot itself be a held
   FrameBuffer, by separate_map. *)
Definition writeback own p t' (ns : list note) entry :=
  match ns with
  | [Acquired _ _ None] =>
      NativeUnrBufferClient.assigned own true entry p (map_value T_divisions (rows t'))
  | _ => Some entry
  end.

Local Abbreviation tidy := NativeUnrBufferHost.tidy.
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation before E sigma j args k K own entry :=
  ((E,(sigma,NativeUnrBufferHost.PRunning (Invoke j args k) K own entry)) : NativeUnrBufferEndpoint.point).

Lemma written_back : forall E t row p M g res d ns t' M' g' b f r,
  division_change E t row p M g res d ns t' M' g' b f r ->
  forall own entry c, tidy E own entry -> client_view own entry = State M c -> own (root p) = false ->
  exists h, writeback own p t' ns entry = Some h /\ tidy E own h /\ client_view own h = State M' c.
Proof.
  intros E t row p M g [[i [|]]|e] d ns t' M' g' b f r Change own entry c T V Free;
    cbn [division_change] in Change.
  - destruct Change as (-> & _ & _ & _ & _ & -> & _). exists entry. exact (conj eq_refl (conj T V)).
  - destruct (serve E d 0 _) as [e|].
    + destruct Change as (-> & _ & _ & _ & _ & -> & _). exists entry. exact (conj eq_refl (conj T V)).
    + destruct Change as (-> & _ & _ & _ & _ & _ & _ & Assign). cbn [writeback].
      pose proof (NativeUnrBufferClient.assigned_shows E own true entry p
        (map_value T_divisions (rows t')) (proj1 T) (or_introl Free)) as Same.
      rewrite V in Same. cbn [memory] in Same. rewrite Assign in Same.
      destruct (NativeUnrBufferClient.assigned own true entry p _) as [h|] eqn:As; [|discriminate].
      exists h. split; [reflexivity|]. split.
      * assert (Write : assign true (memory (client_view own entry)) p
                  (map_value T_divisions (rows t')) = Some M') by (rewrite V; exact Assign).
        exact (proj2 (NativeUnrBufferHost.tidy_assigned E own true entry p _ h M' T Free As Write)).
      * cbn [option_map next] in Same. inversion Same. reflexivity.
  - destruct Change as (-> & _ & _ & _ & _ & -> & _). exists entry. exact (conj eq_refl (conj T V)).
Qed.

Lemma entering : forall i sigma j args k K own entry M c,
  client_at i (before (allocator (environment i)) sigma j args k K own entry)
              (sigma,Running (Invoke j args k) K (State M c)) ->
  tidy (allocator (environment i)) own entry /\ client_view own entry = State M c /\
  NativeUnrBufferTags.tagged own M /\
  exists G, led i G (sigma,Running (Invoke j args k) K (State M c)) /\ accounts own G.
Proof.
  intros i sigma j args k K own entry M c ([_ Sees] & (G & Lead & Prior & Tags) & _).
  cbn [snd] in Sees. inversion Sees as [cmd F seen h T| | |]; subst.
  split; [exact T|]. split; [reflexivity|]. split; [exact Tags|]. exists G. exact (conj Lead Prior).
Qed.

Lemma returning : forall i tau k K own h M f r,
  tidy (allocator (environment i)) own h -> client_view own h = State M f ->
  NativeUnrBufferTags.tagged own M ->
  (exists G, led i G (tau, ends k K (State M f) r) /\ accounts own G) ->
  client_at i (response_point (allocator (environment i)) tau own h k K r 0)
              (tau, ends k K (State M f) r).
Proof.
  intros i tau k K own h M f r T V Tags (G & Lead & Prior). split.
  - split; [reflexivity|]. rewrite <- V. destruct r; constructor; exact T.
  - split.
    + exists G. split; [exact Lead|]. destruct r; exact (conj Prior Tags).
    + destruct r; exact I.
Qed.

(* The table machine owns its physical tree. The client projection is
   the existing host with the map represented as a library value and
   the other, held, buffers still in their physical representation. *)
Definition resumes i p t' ns b j args M c M' f r sigma tau k K :=
  let E := allocator (environment i) in
  let d := (sigma,Running (Invoke j args k) K (State M c)) in
  let z := (tau, ends k K (State M' f) r) in
  forall own entry, client_at i (before E sigma j args k K own entry) d ->
  exists saved,
    let h := at_clock saved b in
    let done := response_point E tau own (at_clock saved f) k K r 0 in
    writeback own p t' ns entry = Some saved /\
    host_walk (response_point E tau own h k K r (f - b)) (List.repeat Tick (f - b)) done /\
    at_host done = f /\ client_at i done z.

Lemma resume_call : forall i t row p M g res d ns t' M' g' b f r c,
  map_at T_divisions (rows t) g (State M c) p -> own_object p ->
  division_change (allocator (environment i)) t row p M g res d ns t' M' g' b f r ->
  c <= b -> forall j args sigma tau k K,
  (forall own G, led i G (sigma,Running (Invoke j args k) K (State M c)) -> accounts own G ->
    exists H, led i H (tau, ends k K (State M' f) r) /\ accounts own H) ->
  resumes i p t' ns b j args M c M' f r sigma tau k K.
Proof.
  intros i t row p M g res d ns t' M' g' b f r c Mp Own Change Order j args sigma tau k K Give.
  intros own entry Seen.
  destruct (entering _ _ _ _ _ _ _ _ _ _ Seen) as (T & View & Tags & G & Lead & Prior).
  pose proof (separate_map _ _ _ _ _ _ _ Tags Mp Own) as Free.
  destruct (written_back _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change own entry c T View Free)
    as (saved & Write & Good & Look).
  destruct (final_charge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change) as (_ & Time & No).
  assert (Width : f - b = final_digits t ns) by lia.
  assert (Clock : next (client saved) = c) by (exact (f_equal next Look)).
  assert (Fit : forall n, c <= n -> Nat.iter (n - c) ticked saved = at_clock saved n).
  { intros n Ge. rewrite digits_store, Clock. replace (c + (n - c)) with n by lia. reflexivity. }
  exists saved. split; [exact Write|]. split.
  - rewrite Width. pose proof (finish_digits (allocator (environment i)) tau own (at_clock saved b)
       k K r _ No) as Moves. rewrite digits_store in Moves.
    rewrite Time. exact Moves.
  - split; [destruct r; reflexivity|]. apply returning.
    + rewrite <- Fit by lia. exact (proj1 (proj2 (digits_preserve saved (f - c))) _ _ Good).
    + rewrite <- Fit by lia. rewrite (proj2 (proj2 (digits_preserve saved (f - c)))), Look, Clock.
      replace (c + (f - c)) with f by lia. reflexivity.
    + exact (division_tags _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change own Tags Free).
    + exact (Give own G Lead Prior).
Qed.

(* The same selected policy serves the whole call, but requests and
   remaining picks come from the particular execution. The caller
   receives its original continuation with both clocks at f. *)
Definition division_response i A n cq gq t key M c p g x k K base :=
  let E := allocator (environment i) in
  let kv := Keys.enc_key key in
  let ks := Auto (at_cell n) in
  let L := (c,Cell 0 kv) :: M in
  let args := [RLoc p; RVal kv; RVal (VBool true)] in
  exists pre ns res d h r t' M' g' f r' u
    (Walk : picked_walk E ks t L p (at_cell c) g (S c) x (pre ++ noting ns) (lands k K h r)),
    let aligned := Nat.iter (final_digits t ns) ticked h in
    let b := next (client h) in
    search_result ks (eq (Some kv)) t pre res /\
    division_change E t (division_row key) p M g res d ns t' M' g' b f r' /\
    outside (S c) f base u /\ inside d b base u /\ alike E (replying (environment i) (table_reply i u)) /\
    memory (autos aligned) = A /\ table_in (memory (blocks aligned)) cq gq t' /\
    map_at T_divisions (rows t') g' (State M' f) p /\ ends_alike t' (stamped g' p) r r' /\
    table_clock (lands k K aligned r) = Some f /\ (forall l, spot_fetch aligned l = spot_fetch h l) /\
    forall sigma kont frames,
      let start := (sigma,Running (Invoke 136 args kont) frames (State M c)) in
      exists fs tau es,
        let target := (tau, ends kont frames (State M' f) r') in
        fs <> [] /\ through_call i start (table_reply i u) fs target /\
        emitted Walk es /\ Forall defined es /\ requests es = requests fs /\
        (forall n j ds, In (RequestAt n j ds) fs -> c <= n < f) /\
        (forall F e, caused F fs e -> caused F es e) /\
        (forall own, host_walk (response_point E tau own h kont frames r' (final_digits t ns))
            (List.repeat Tick (final_digits t ns)) (response_point E tau own aligned kont frames r' 0)) /\
        resumes i p t' ns b 136 args M c M' f r' sigma tau kont frames.

Lemma selected_response : forall i A n cq gq t key M c p g x k K base,
  map_at T_divisions (rows t) g (State M c) p -> own_object p ->
  NativeCxxLogic.below c M -> NoDup (cells t) ->
  division_complete (allocator (environment i)) A n cq gq t key M c p g x k K base ->
  division_response i A n cq gq t key M c p g x k K base.
Proof.
  intros i A n cq gq t key M c p g x k K base Mp Own Low Unique Complete.
  destruct Complete as (pre & ns & res & d & qs & last & h & r & t' & M' & g' & f & r' & u &
    Res & Script & Taken & Walk & Auto & Table & Mp' & Alike & Change & Le & Out & Eqt & Al & Call).
  destruct (final_charge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change) as (Order & Time & No).
  exists pre, ns, res, d, h, r, t', M', g', f, r', u, Walk.
  split; [exact Res|]. split; [exact Change|]. split; [exact Out|]. split; [exact Eqt|].
  split; [rewrite reply_table; exact Al|].
  split; [rewrite digits_store; exact Auto|]. split; [rewrite digits_store; exact Table|].
  split; [exact Mp'|]. split; [exact Alike|].
  split; [rewrite digits_store, <- Time; destruct r; reflexivity|].
  split; [exact (proj1 (digits_preserve h _))|].
  intros sigma kont frames start.
  destruct (Call u (fun _ _ => eq_refl)) as [Reports _].
  rewrite <- (reply_table i u) in Reports at 1.
  destruct (invocation_course i (table_reply i u) _ _ _ _ _ _ Reports sigma kont frames)
    as (body & tau & NE & (first & Trace & Eq) & Through & Give).
  assert (Low' : NativeCxxLogic.below (S c) ((c,Cell 0 (Keys.enc_key key)) :: M)).
  { apply NativeCxxLogic.below_cons.
    - exact (NativeCxxLogic.below_later _ (S c) _ Low (Nat.le_succ_diag_r _)).
    - exact (Nat.lt_succ_diag_r _). }
  destruct (emitted_trace _ _ _ _ _ _ _ _ _ _ _ Walk I Unique Low' _ ns _ _ _ _ eq_refl Script Trace)
    as (es & Em & Costs).
  assert (Same : requests es = requests (Action Control :: body)) by (rewrite Eq; exact Costs).
  exists (Action Control :: body), tau, es.
  split; [discriminate|]. split; [exact Through|]. split; [exact Em|].
  split; [exact (emitted_safe _ _ _ _ _ _ _ _ _ _ _ Walk _ Em)|]. split; [exact Same|].
  split.
  - pose proof (course_runs (environment i) (NativeUnrHost.entered captured) (opened captured)
      (table_reply i u) _ _ _ (proj1 Through)) as Actual.
    assert (Safe : ~ spoiled (ends kont frames (State M' f) r')) by (intros [Bad|Bad]; destruct r'; discriminate).
    pose proof (proj2 (proj2 (NativeUnrBufferReturn.requests_between _ _ _ _ Actual Safe))) as Range.
    destruct r'; exact Range.
  - split; [exact (causes_transfer _ _ Same)|].
    split; [intros own; exact (finish_digits _ _ _ _ _ _ _ _ No)|].
    exact (resume_call i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mp Own Change (Nat.le_trans c d _
          (Nat.le_trans _ _ _ (Nat.le_succ_diag_r c) Le) Order) _ _ sigma tau kont frames Give).
Qed.

Theorem divisions_answer : forall i C A n B m op j cq gq t dt key M c p g k K,
  table_in B cq gq t -> NativeCxxLogic.below m B -> (depth t < 2 ^ 28)%Z ->
  rows t = map division_row dt -> every Keys.key_fits dt -> Keys.key_fits key ->
  NativeCxxLogic.below c M -> map_at T_divisions (rows t) g (State M c) p -> own_object p ->
  let kv := Keys.enc_key key in
  let x := TRunning (TCall false T_divisions 136 [HLoc (Slot (at_cell cq)); HVal kv; HVal (VBool true)] k) K
             (HStore (State C (S c)) (State A n) (State B m) op j) in
  forall base, division_response i A n cq gq t key M c p g x k K base.
Proof.
  intros i C A n B m op j cq gq t dt key M c p g k K Table Bl Depth Rows Fit Key Low Mp Own kv x base.
  apply selected_response; [exact Mp|exact Own|exact Low| |].
  - exact (proj2 (proj1 (NoDup_cons_iff _ _) (proj1 (proj2 (proj2 Table))))).
  - exact (divisions_run (allocator (environment i)) C A n B m op j cq gq t dt key M c p g k K
             Table Bl Depth Rows Fit Key Low Mp Own base).
Qed.

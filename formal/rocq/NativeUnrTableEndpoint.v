From Stdlib Require Import List ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine
  NativeUnrTableMachine NativeUnrTableProjection NativeUnrTableQuestions
  NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableRangeSteps
  NativeUnrTableRecorded NativeUnrTableLoan NativeUnrTableResident NativeUnrTableSearch NativeUnrSpecialSource.
From CppL Require NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferBound NativeUnrBufferSource NativeUnrTableExecution.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module B := NativeUnrBufferEndpoint.
Module H := NativeUnrBufferHost.

(* The suspended client provides the clock until receipt. Only emitted
   requests and questions already asked can affect the observation.
   The physical step reads neither field. *)
Record point := Point {
  active : bool * segment;
  client_point : B.point;
  sent : list request;
  replies : nat -> nat
}.
Definition outside b s p := Point (b,AtClient s p) p [] (turn (fst p)).
Definition advance y e (a : bool * segment) :=
  match snd a with
  | AtClient s p => outside (fst a) s p
  | _ => Point a (client_point y) (sent y ++ requests [e]) (heard (snd (active y)) (replies y))
  end.
Definition stepP y :=
  match loan_step (active y) with
  | Some (e,a) => Some (e,advance y e a)
  | None => None
  end.
Definition clock y := B.clock (client_point y).
Definition policy y :=
  match snd (active y) with
  | AtClient _ p => B.policy p
  | x => reply_at (NativeCxxOrderBridge.turning (fst (client_point y)) (at_receipt x (replies y)))
  end.
Definition exitP y :=
  match snd (active y) with
  | AtClient _ p => B.exitP p
  | _ => None
  end.

Local Abbreviation inner_step := (NativeUnrAdaptive.later segment event segment_step).
Definition below (z y : point) : Prop :=
  match snd (active z), snd (active y) with
  | AtText _ _ _ _, AtText _ _ _ _ =>
      Acc inner_step (snd (active y)) /\ inner_step (snd (active z)) (snd (active y))
  | AtText _ _ _ _, AtClient _ _ => True
  | AtClient _ q, AtClient _ p => B.smaller q p
  | _, _ => False
  end.

Lemma text_ends : forall E w ctx st b p rs u0,
  Acc below (Point (b,AtText E w ctx st) p rs u0).
Proof.
  intros *.
  assert (Bound : forall x, Acc inner_step x -> forall E w ctx st b p rs u0,
    x = AtText E w ctx st -> Acc below (Point (b,x) p rs u0)).
  { intros x Ready. induction Ready as [x Next IH].
    intros * ->. constructor. intros [[u [s q|F v c r|s q]] t ns v0] Less; try contradiction.
    exact (IH _ (proj2 Less) F v c r u t ns v0 eq_refl). }
  constructor. intros [[u [s q|F v c r|s q]] t ns v0] Less; try contradiction.
  exact (Bound _ (Acc_inv (proj1 Less) (proj2 Less)) F v c r u t ns v0 eq_refl).
Qed.

Theorem below_ends : well_founded below.
Proof.
  intros [[b [s p|E w ctx st|s p]] q rs u0].
  - constructor. intros [[u []] t ns v0] Less; contradiction.
  - apply text_ends.
  - revert b s q rs u0.
    induction (NativeUnrBufferBound.below_ends NativeUnrBufferSource.kernel_buffer _ B.inside_call p) as [p _ IH].
    intros. constructor. intros [[u [a y|F v c r|a y]] t ns v0] Less; try contradiction.
    + apply text_ends.
    + exact (IH y Less u a t ns v0).
Qed.

Lemma outside_move : forall b s p e a x, at_table p = false ->
  loan_step (b,AtClient s p) = Some (e,(a,x)) ->
  exists t q, x = AtClient t q /\ B.stepP p = Some (e,q).
Proof.
  intros * Off Step. cbn [loan_step] in Step. rewrite Off in Step.
  destruct (B.stepP p) as [[j q]|];[|discriminate].
  destruct b;[destruct j|];try (injection Step as <- _ <-;do 2 eexists;split;reflexivity).
  match type of Step with context [match ?flag with true => _ | false => _ end] =>
    destruct flag;[injection Step as <- _ <-;do 2 eexists;split;reflexivity|] end.
  match type of Step with context [write_through _ ?l ?v] =>
    destruct (write_through s l v);[injection Step as <- _ <-;do 2 eexists;split;reflexivity|discriminate] end.
Qed.

Lemma launch_text : forall s p e a x b,
  forward b (segment_step (AtSite s p)) = Some (e,(a,x)) ->
  defined e /\ exists E w ctx st, x = AtText E w ctx st.
Proof.
  intros * Step. cbn [segment_step] in Step. unfold launch_site in Step.
  destruct (dispatch_site s p) as [[w init]|];[|discriminate].
  destruct (tstep (fst p) kernel_special init) as [[j z]|] eqn:One;[|discriminate].
  destruct (context_at s w), (table_clock z) eqn:Clock;try discriminate.
  injection Step as <- _ <-. split;[|do 4 eexists; reflexivity].
  destruct j;try exact I. rewrite (tfault_stops _ _ _ _ _ One) in Clock. discriminate.
Qed.

Definition recorded y es :=
  incl (sent y) (requests es) /\
  match snd (active y) with
  | AtClient _ p => sent y = [] /\ B.recorded p es
  | _ => True
  end.

Lemma text_receipt : forall b E w ctx st e a s p,
  loan_step (b,AtText E w ctx st) = Some (e,(a,AtClient s p)) ->
  forall es, B.recorded p es.
Proof.
  intros * Step es. cbn [loan_step segment_step] in Step.
  destruct (table_step E ctx st) as [[f [c tau z|]]|];try discriminate.
  unfold deliver,receive,receive_site in Step.
  destruct z as [| |[h v|h ex| |]];try discriminate.
  all: unfold resume_site in Step;
    match type of Step with context [read_end ?u ?store ?r] =>
      destruct (read_end u store r) as [[[held [x|x]] n]|];try discriminate;
      injection Step as _ _ _ <-;exact I end.
Qed.

Lemma record_step : forall y es e z, recorded y es -> stepP y = Some (e,z) ->
  recorded z (es ++ [e]).
Proof.
  intros y es e z [Incl Rec] Step. unfold stepP in Step.
  destruct (loan_step (active y)) as [[f [b x]]|] eqn:One;[|discriminate].
  injection Step as -> <-. split.
  - unfold requests in *. rewrite flat_map_app.
    destruct x;[apply incl_app_app;[exact Incl|apply incl_refl]
               |apply incl_app_app;[exact Incl|apply incl_refl]|intros a Empty;contradiction].
  - destruct x as [| |s p];[exact I|exact I|]. split;[reflexivity|].
    destruct y as [[a [t q|E w ctx st|t q]] view rs u0];cbn [active snd] in One,Rec.
    + destruct (launch_text t q _ _ _ _ One) as (_ & ? & ? & ? & ? & Bad). discriminate.
    + exact (text_receipt _ _ _ _ _ _ _ _ _ One _).
    + destruct (at_table q) eqn:Mark.
      * cbn [loan_step] in One. rewrite Mark in One.
        destruct (launch_text _ _ _ _ _ _ One) as (_ & ? & ? & ? & ? & Bad). discriminate.
      * destruct (outside_move _ _ _ _ _ _ Mark One) as (t' & q' & Eq & Step).
        injection Eq as <- <-. exact (B.record_step _ _ _ _ (proj2 Rec) Step).
Qed.

Definition reflects y e fs :=
  match snd (active y) with
  | AtClient _ p => at_table p = false /\ B.reflects p e fs
  | x => requests fs = sent y ++ requests [e] /\
      match segment_step x with Some (_,AtClient _ _) => True | _ => False end
  end.

Definition observes i y d :=
  B.observes i (client_point y) d /\
  match snd (active y) with
  | AtSite _ _ => False
  | AtClient _ p => client_point y = p /\ sent y = []
  | AtText _ _ _ _ =>
      exists s p es fs d',
        walk segment event segment_step (snd (active y)) es (AtClient s p) /\
        Forall defined es /\ fs <> [] /\
        course drawing reply event count (stepping i)
          (table_reply i (answers_on (snd (active y)) es (replies y))) d fs d' /\
        B.observes i p d' /\ requests fs = sent y ++ requests es
  end.

Lemma on_time : forall i y d, observes i y d -> count d = clock y.
Proof. intros * [View _]. exact (B.on_time _ _ _ View). Qed.

Lemma exits : forall i y d o, observes i y d -> exitP y = Some o -> snd d = Stopped o.
Proof.
  intros i [[b [| |s p]] u rs u0] d o [View At] Exit;try discriminate.
  cbn [active snd client_point] in At. destruct At as [-> _]. exact (B.exits i p d o View Exit).
Qed.

Lemma reflected : forall i pi y es e z d fs x, recorded y es -> observes i y d ->
  stepP y = Some (e,z) -> reflects y e fs ->
  (forall n, clock y <= n < clock z -> pi n = policy y n) ->
  caused (replying (environment i) pi) fs x -> caused (replying (environment i) pi) (es ++ [e]) x.
Proof.
  intros i pi [[b [s p|E w ctx st|s p]] u rs u0] es e z d fs x [Incl Rec] [View At] Step Seen Time Cause;
    cbn [active snd client_point] in At;try contradiction.
  - destruct Cause as (n & j & ds & Used & Serve).
    exists n,j,ds. split;[|exact Serve]. apply asked_for.
    assert (Pay : In (n,j,ds) (requests fs)).
    { apply in_flat_map. exists (RequestAt n j ds). split;[exact Used|now left]. }
    destruct Seen as [Seen _]. change (requests fs = rs ++ requests [e]) in Seen. rewrite Seen in Pay.
    unfold requests. rewrite flat_map_app. exact (incl_app_app Incl (incl_refl _) _ Pay).
  - destruct At as [-> _]. destruct Seen as [Off Show].
    unfold stepP in Step.
    destruct (loan_step _) as [[f [a u]]|] eqn:One;[|discriminate].
    injection Step as -> <-.
    destruct (outside_move b s p _ _ _ Off One) as (t & q & -> & Move).
    exact (B.reflected i pi p es e q d fs x (proj2 Rec) View Move Show Time Cause).
Qed.

Lemma segment_finishes : forall x es z, walk segment event segment_step x es z ->
  forall s p, z = AtClient s p -> Acc (NativeUnrAdaptive.later segment event segment_step) x.
Proof.
  intros x es z Run. induction Run as [x|x e y es z Step Tail IH].
  - intros * ->. constructor. intros a [f Move]. discriminate.
  - intros s p End. constructor. intros a [f Move]. rewrite Step in Move.
    injection Move as _ <-. exact (IH _ _ End).
Qed.

Local Abbreviation together i :=
  (shadow drawing reply event count (stepping i) point event stepP (observes i) clock policy below reflects).
Local Abbreviation follows i y d e z :=
  (silent drawing point (observes i) below y z d \/
   NativeUnrAdaptive.shown drawing reply event count (stepping i) point event (observes i) reflects (policy y) y e z d).

Lemma text_shadow : forall x es z, walk segment event segment_step x es z ->
  forall E w ctx st t q, x = AtText E w ctx st -> z = AtClient t q ->
  forall i b p rs u d fs d',
  B.observes i p d -> Forall defined es -> fs <> [] ->
  course drawing reply event count (stepping i) (table_reply i (answers_on x es u)) d fs d' ->
  B.observes i q d' -> requests fs = rs ++ requests es ->
  together i (table_reply i (answers_on x es u)) (Point (b,x) p rs u) d es fs
    (outside (delivered b z) t q) d'.
Proof.
  intros x es z Run. induction Run as [x|x e y es z Step Tail IH].
  - intros * -> Bad. discriminate.
  - intros E w ctx st t q -> -> i b p rs u d fs d' View Safe More Text Back Same.
    inversion Safe as [|? ? Defined Rest];subst.
    assert (Next : stepP (Point (b,AtText E w ctx st) p rs u) =
      Some (e,advance (Point (b,AtText E w ctx st) p rs u) e (delivered b y,y))).
    { unfold stepP. cbn [active loan_step]. now rewrite Step. }
    destruct y as [s r|D v c a|s r].
    + cbn [segment_step] in Step. destruct (table_step E ctx st) as [[f y]|];[|discriminate].
      unfold deliver in Step. destruct (receive E w y);[destruct p0|];discriminate.
    + assert (Paid : requests fs = (rs ++ requests [e]) ++ requests es).
      { rewrite <- app_assoc. unfold requests. cbn [flat_map]. rewrite app_nil_r. exact Same. }
      assert (Live : es <> []) by (intros ->;inversion Tail).
      rewrite (answers_step _ _ _ Step _ _ Live) in Text |- *.
      eapply Unseen;[exact Next| |].
      * split.
        -- split;[exact View|]. exists t,q,es,fs,d'.
           exact (conj Tail (conj Rest (conj More (conj Text (conj Back Paid))))).
        -- split;[|exists e;exact Step].
           eapply segment_finishes;[eapply Move;[exact Step|exact Tail]|reflexivity].
      * exact (IH D v c a t q eq_refl eq_refl i b p (rs ++ requests [e]) (heard (AtText E w ctx st) u) d fs d' View Rest More Text Back Paid).
    + inversion Tail as [|? ? ? ? ? Impossible];[|discriminate]. subst.
      rewrite <- (app_nil_r fs) at 1.
      eapply NativeUnrAdaptive.Seen;[exact Next|exact More|exact Text| | | |constructor].
      * exact (conj Back (conj eq_refl eq_refl)).
      * split;[exact Same|]. cbn [active snd]. now rewrite Step.
      * intros. cbn [policy active client_point replies snd]. now rewrite (proj1 View).
Qed.

Theorem member_shadow : forall i s p es t q d fs d',
  walk segment event segment_step (AtSite s p) es (AtClient t q) ->
  B.observes i p d -> Forall defined es -> fs <> [] ->
  course drawing reply event count (stepping i) (table_reply i (answers s p es)) d fs d' ->
  B.observes i q d' -> requests fs = requests es ->
  together i (table_reply i (answers s p es)) (outside false s p) d es fs
    (outside (delivered (subscript p) (AtClient t q)) t q) d'.
Proof.
  intros * Run View Safe More Text Back Same.
  inversion Run as [|? e y tail ? Step Rest];subst.
  assert (Mark : at_table p = true /\ exists E w ctx st, y = AtText E w ctx st).
  { cbn [segment_step] in Step. unfold launch_site in Step.
    destruct (dispatch_site s p) as [[w x]|] eqn:Dispatch;[|discriminate].
    split;[exact (dispatch_is_marked _ _ _ _ Dispatch)|].
    destruct (tstep (fst p) kernel_special x) as [[a z]|];[|discriminate].
    destruct (context_at s w), (table_clock z);try discriminate.
    injection Step as _ <-. do 4 eexists. reflexivity. }
  destruct Mark as (Mark & E & w & ctx & st & ->).
  assert (Next : stepP (outside false s p) =
    Some (e,Point (subscript p,AtText E w ctx st) p (requests [e]) (turn (fst p)))).
  { unfold stepP,outside. cbn [active loan_step]. now rewrite Mark,Step. }
  inversion Safe as [|? ? First Tail];subst.
  assert (Paid : requests fs = requests [e] ++ requests tail).
  { unfold requests. cbn [flat_map]. now rewrite app_nil_r. }
  assert (Live : tail <> []) by (intros ->;inversion Rest).
  unfold answers in Text |- *. rewrite (answers_step _ _ _ Step _ _ Live) in Text |- *.
  eapply Unseen;[exact Next| |].
  - split;[|exact I]. split;[exact View|]. exists t,q,tail,fs,d'.
    exact (conj Rest (conj Tail (conj More (conj Text (conj Back Paid))))).
  - exact (text_shadow _ _ _ Rest E w ctx st t q eq_refl eq_refl i (subscript p) p (requests [e]) (turn (fst p))
      d fs d' View Tail More Text Back Paid).
Qed.

Lemma shadow_head : forall i y d e z,
  stepP y = Some (e,z) ->
  forall pi es fs last target,
    together i pi y d es fs last target -> es <> [] ->
    (forall gs, reflects y e gs -> pi = policy y) -> follows i y d e z.
Proof.
  intros * Step pi es fs last target Run Nonempty Agree.
  inversion Run;subst;try contradiction;
    match goal with
    | H : stepP y = Some _ |- _ => rewrite Step in H; injection H as <- <-
    end.
  - left. assumption.
  - assert (Eq : pi = policy y) by (eapply Agree;eassumption). subst pi.
    right. do 2 eexists. split;[eassumption|]. split;[eassumption|]. split;assumption.
Qed.

Theorem text_progress : forall i b E w ctx st p rs u d,
  let y := Point (b,AtText E w ctx st) p rs u in
  observes i y d -> exists e z, stepP y = Some (e,z) /\ follows i y d e z.
Proof.
  intros * [View (t & q & es & fs & d' & Run & Safe & More & Text & Back & Same)].
  change (B.observes i p d) in View.
  change (walk segment event segment_step (AtText E w ctx st) es (AtClient t q)) in Run.
  pose proof (text_shadow _ _ _ Run E w ctx st t q eq_refl eq_refl i b p rs u d fs d'
    View Safe More Text Back Same) as Both.
  inversion Run as [|? e a tail ? Step Rest];subst.
  assert (Next : stepP y = Some (e,advance y e (delivered b a,a))).
  { unfold stepP,y. cbn [active loan_step]. now rewrite Step. }
  eexists. eexists. split;[exact Next|].
  eapply shadow_head;[exact Next|exact Both|discriminate|].
  intros gs [_ Done]. cbn [y active snd] in Done. rewrite Step in Done.
  destruct a;try contradiction. inversion Rest as [|? ? ? ? ? Bad];[|discriminate].
  subst. cbn [y policy active client_point replies snd]. now rewrite (proj1 View).
Qed.

Lemma final : forall y o, exitP y = Some o -> stepP y = None.
Proof.
  intros [[b [| |s [E [sigma p]]]] u rs u0] o Exit;try discriminate.
  destruct p;try discriminate;reflexivity.
Qed.

Lemma outside_seen : forall i p d b s, B.observes i p d -> observes i (outside b s p) d.
Proof. intros * Observe. exact (conj Observe (conj eq_refl eq_refl)). Qed.

Theorem client_follows : forall i init old b s p d e z,
  ready i -> reaches drawing reply event count (stepping i) old (begun i init) d ->
  B.observes i p d -> at_table p = false ->
  stepP (outside b s p) = Some (e,z) ->
  follows i (outside b s p) d e z.
Proof.
  intros * Ready Past View Off Step. unfold stepP in Step.
  destruct (loan_step (active (outside b s p))) as [[f [a x]]|] eqn:One;[|discriminate].
  injection Step as -> <-.
  destruct (outside_move b s p e a x Off One) as (t & q & -> & Move).
  destruct (proj2 (NativeUnrTableExecution.resumed_client i init old p d Ready Past View) e q Move) as [[Next Less]|(fs & d' & More & Run & End & Ref)].
  - left. exact (conj (outside_seen i q d a t Next) Less).
  - right. exists fs,d'. exact (conj More (conj Run (conj (outside_seen i q d' a t End) (conj Off Ref)))).
Qed.

Lemma safe : forall i y e z d, stepP y = Some (e,z) -> observes i z d -> ~ lost d -> defined e.
Proof.
  intros * Step View Live. unfold stepP in Step.
  destruct (loan_step (active y)) as [[j [a x]]|] eqn:One;[|discriminate].
  injection Step as -> <-.
  destruct y as [[b [s p|E w ctx st|s p]] u rs u0];cbn [active] in One.
  - exact (proj1 (launch_text s p _ _ _ _ One)).
  - destruct e;try exact I.
    cbn [loan_step segment_step] in One.
    destruct (table_step E ctx st) as [[j z]|] eqn:Go;[|discriminate].
    injection One as -> _ <-.
    destruct (NativeUnrTableExecution.cursor_fault _ _ _ _ _ Go) as [NoneHere Stop].
    unfold deliver in View. rewrite NoneHere in View.
    destruct View as (_ & t & q & es & fs & d' & Run & _).
    cbn [advance snd active] in Run.
    inversion Run as [|? f ? ? ? Impossible];subst.
    cbn [segment_step] in Impossible. rewrite Stop in Impossible. discriminate.
  - destruct (at_table p) eqn:Marked.
    + cbn [loan_step] in One. rewrite Marked in One. exact (proj1 (launch_text _ _ _ _ _ _ One)).
    + destruct (outside_move _ _ _ _ _ _ Marked One) as (t & q & -> & Move).
      exact (B.safe i p e q d Move (proj1 View) Live).
Qed.

Lemma invokes_move : forall (cmd : command) j args k v,
  cmd = Invoke j args k -> k v <> cmd.
Proof.
  induction cmd; intros j0 args0 k0 v0 Eq;try discriminate Eq.
  injection Eq as <- <- <-. intro Cycle.
  match goal with IH : forall x j args k v, _ -> k v <> _ |- _ =>
    exact (IH v0 _ _ _ v0 Cycle eq_refl) end.
Qed.

Local Abbreviation actual i := (allocator (environment i)).

Theorem returned_shadow : forall i s p es t q sigma j args k K S tau T r fs,
  let d := (sigma,Running (Invoke j args k) K S) in
  let d' := (tau,ends k K T r) in
  B.observes i p d ->
  walk segment event segment_step (AtSite s p) es (AtClient t q) ->
  through_call i d (table_reply i (answers s p es)) fs d' ->
  B.client_at i q d' -> requests fs = requests es ->
  together i (table_reply i (answers s p es)) (outside false s p) d es fs
    (outside (delivered (subscript p) (AtClient t q)) t q) d'.
Proof.
  intros * View Walk [Text _] (Raw & Track & Active) Same.
  destruct (NativeUnrTableExecution.member_returns _ _ _ _ _ Walk) as (Safe & Equal & _).
  destruct View as (Platform & Owed & Fit & V).
  assert (More : fs <> []).
  { intros ->. assert (Eq : d = d') by (unfold d,d';inversion Text;now f_equal).
    unfold d,d' in Eq. destruct r as [v|ex];[|discriminate].
    injection Eq as _ Cmd _. exact (invokes_move _ j args k v eq_refl (eq_sym Cmd)). }
  refine (member_shadow _ _ _ _ _ _ _ _ _ Walk (conj Platform (conj Owed (conj Fit V))) Safe More _ _ Same).
  - exact Text.
  - split;[exact (eq_trans Equal Platform)|]. split;[exact Owed|]. split;[exact Fit|]. split;[exact Raw|].
    destruct (snd (snd q));exact Track || contradiction.
Qed.

Lemma member_progress : forall i s p es t q sigma j args k K S tau T r fs,
  let d := (sigma,Running (Invoke j args k) K S) in
  let d' := (tau,ends k K T r) in
  let initial := outside false s p in
  B.observes i p d ->
  walk segment event segment_step (AtSite s p) es (AtClient t q) ->
  through_call i d (table_reply i (answers s p es)) fs d' ->
  B.client_at i q d' -> requests fs = requests es ->
  exists e z, stepP initial = Some (e,z) /\ follows i initial d e z.
Proof.
  intros * View Walk Through Back Same.
  pose proof (returned_shadow i s p es t q sigma j args k K S tau T r fs View Walk Through Back Same) as Both.
  assert (Nonempty : es <> []) by (intros ->;inversion Walk).
  assert (Move : exists e z, stepP initial = Some (e,z)).
  { inversion Both;subst;try contradiction;do 2 eexists;eassumption. }
  destruct Move as (e & z & Step). exists e,z. split;[exact Step|].
  eapply shadow_head;[exact Step|exact Both|exact Nonempty|].
  intros gs [Off _].
  destruct (NativeUnrTableExecution.member_returns _ _ _ _ _ Walk)
    as (_ & _ & w & x & e' & a & ctx & c & tail & n & tau' & z' & Send & _).
  rewrite (dispatch_is_marked _ _ _ _ Send) in Off. discriminate.
Qed.

(* For methods that work on every sequence of turns, choose the sequence
   recorded at receipt. Determinism identifies both completed invocations. *)
Lemma uniform_progress : forall i s p sigma j args k K S,
  let d := (sigma,Running (Invoke j args k) K S) in
  let initial := outside false s p in
  B.observes i p d ->
  (forall u, exists es t q tau T r fs,
    let target := (tau,ends k K T r) in
    walk segment event segment_step (AtSite s p) es (AtClient t q) /\
    through_call i d (table_reply i u) fs target /\
    B.client_at i q target /\ requests fs = requests es) ->
  exists e z, stepP initial = Some (e,z) /\ follows i initial d e z.
Proof.
  intros * View All.
  destruct (All (turn (actual i))) as (es & t & q & _ & _ & _ & _ & Path & _).
  destruct (All (answers s p es)) as (fs & site & back & tau & T & r & body & Walk & Through & End & Cost).
  pose proof (proj1 (one_receipt _ _ _ Path eq_refl _ _ Walk eq_refl)) as ->.
  eapply member_progress;[exact View|exact Walk|exact Through|exact End|exact Cost].
Qed.

From CppL Require Import NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTableTree NativeUnrTableAgreement NativeUnrTableStored NativeUnrTableSites
  NativeUnrTableCallbacks NativeUnrTableSubtractCalls NativeUnrTableSubtractBridge NativeUnrTableSubtractDispatch.
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,H.PRunning cmd K own h)) : B.point).

Theorem term_progress : forall i A sigma own h k K M c B m op part cq gq t keys g p q ix erase,
  let stored := HStore (State [] c) (State M c) (State B m) op part in
  let cmd := Invoke (term_id erase) [RLoc p;RLoc q] k in
  let start := (sigma,Running cmd K (State M c)) in
  let first := at_host i sigma own h cmd K in
  let initial := outside false (Site p cq A (State B m) op part) first in
  natural_table T_terms stored cq gq t keys ->
  map_at T_terms (rows t) g (State M c) p -> own_object p ->
  fetch M q = Some (V_index ix) -> fits_index ix -> (erase = true -> rows_inert (actual i) t) ->
  B.observes i first start ->
  exists e z, stepP initial = Some (e,z) /\ follows i initial start e z.
Proof.
  intros * Table Map Own Key Fit Inert View.
  assert (Client : B.client_at i first start).
  { destruct View as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  apply uniform_progress;[exact View|]. intros u.
  destruct (term_segment i u A sigma own h k K M c B m op part cq gq t keys g p q ix erase
    Table Map Own Key Fit Inert Client) as (full & physical & es & fs & saved & N & f & r & t' & keys' & g' &
    Walk & Safe & Same & Alike & Autos & Later & Op & Part & Clock & Time & Cost & Through & Back & _).
  do 7 eexists. split;[exact Walk|]. split;[exact Through|]. split;[exact Back|exact Same].
Qed.

From CppL Require Import NativeUnrTableLogic NativeUnrTableQueries NativeUnrTableIterators.

Theorem query_progress : forall i sigma T rs g p M c id t cq gq A B m op j k K own h,
  let cmd := Invoke id [RLoc p] k in
  let start := (sigma,Running cmd K (State M c)) in
  let first := at_host i sigma own h cmd K in
  let initial := outside false (Site p cq A (State B m) op j) first in
  id = 132%positive \/ id = 133%positive \/ id = 134%positive ->
  List.length rs = List.length (cells t) -> map_at T rs g (State M c) p ->
  table_in B cq gq t -> B.observes i first start ->
  exists e z, stepP initial = Some (e,z) /\ follows i initial start e z.
Proof.
  intros * Id Size Map Table View.
  assert (Client : B.client_at i first start).
  { destruct View as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  apply uniform_progress;[exact View|]. intros u.
  destruct (query_segment i u sigma T rs g p M c id t cq gq A B m op j k K own h
    Id Size Map Table Client) as (fs & es & Walk & _ & Empty & Free & Through & Back).
  do 7 eexists. split;[exact Walk|]. split;[exact Through|]. split;[exact Back|exact (eq_trans Free (eq_sym Empty))].
Qed.

Theorem iterator_progress : forall i sigma T rs g p M c id t cq gq A B m op j k K own h x index node,
  let arg := iterator_arg id x (stamped g p) index in
  let cmd := Invoke id [arg] k in
  let start := (sigma,Running cmd K (State M c)) in
  let first := at_host i sigma own h cmd K in
  let initial := outside false (Site p cq A (State B m) op j) first in
  id = 123%positive \/ id = 124%positive \/ id = 125%positive ->
  List.length rs = List.length (cells t) -> map_at T rs g (State M c) p ->
  NativeCxxLogic.below m B -> table_in B cq gq t -> nth_error (cells t) index = Some node ->
  (id = 124%positive -> fetch M x = Some (VIter (stamped g p) index)) ->
  B.observes i first start ->
  exists e z, stepP initial = Some (e,z) /\ follows i initial start e z.
Proof.
  intros * Id Size Map Bound Table Row It View.
  assert (Client : B.client_at i first start).
  { destruct View as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  apply uniform_progress;[exact View|]. intros u.
  destruct (iterator_segment i u sigma T rs g p M c id t cq gq A B m op j k K own h x index node
    Id Size Map Bound Table Row It Client) as (fs & es & Walk & _ & Empty & Free & Through & Back).
  do 7 eexists. split;[exact Walk|]. split;[exact Through|]. split;[exact Back|exact (eq_trans Free (eq_sym Empty))].
Qed.

(* Erase the observation fields on every prefix, and recover the same
   run with its real receipts. No action selects a source execution. *)
Theorem physical_prefix : forall y es z, walk point event stepP y es z ->
  walk (bool * segment)%type event loan_step (active y) es (active z).
Proof.
  intros * Run. induction Run as [x|x e y es z Step Tail IH];[constructor|].
  unfold stepP in Step.
  destruct (loan_step (active x)) as [[j [b u]]|] eqn:One;[|discriminate].
  injection Step as -> <-. eapply Move;[exact One|]. destruct u;exact IH.
Qed.

Lemma observed_walk : forall x es z, walk (bool * segment)%type event loan_step x es z ->
  forall y, active y = x ->
  (forall b s p, x = (b,AtClient s p) -> y = outside b s p) ->
  forall a t q, z = (a,AtClient t q) -> walk point event stepP y es (outside a t q).
Proof.
  intros * Run. induction Run as [x|x e u es z One Tail IH].
  - intros y _ Client a t q Eq. rewrite (Client a t q Eq). constructor.
  - intros y Entry _ a t q Exit. eapply Move with (y' := advance y e u).
    + unfold stepP. now rewrite Entry,One.
    + eapply IH;[destruct u as [b []];reflexivity| |exact Exit].
      intros b s p ->. reflexivity.
Qed.

Theorem run_to_client : forall b s p es a t q,
  walk (bool * segment)%type event loan_step (b,AtClient s p) es (a,AtClient t q) ->
  walk point event stepP (outside b s p) es (outside a t q).
Proof.
  intros * Run. eapply observed_walk;[exact Run|reflexivity| |reflexivity].
  intros * Eq. now injection Eq as <- <- <-.
Qed.

Theorem before_return : forall x es y, walk point event stepP x es y -> Forall defined es ->
  forall prefix z, walk point event stepP x prefix z ->
  (exists post, prefix = es ++ post /\ walk point event stepP y post z) \/
  (exists e next rest, es = prefix ++ e :: rest /\ Forall defined prefix /\
     exitP z = None /\ stepP z = Some (e,next) /\ defined e /\ walk point event stepP next rest y).
Proof.
  intros * Run. induction Run as [x|x e u es y Step Tail IH].
  - intros Safe pre z Steps. left. exists pre. now split.
  - intros Safe pre z Steps. inversion Safe as [|? ? Good Rest];subst.
    inversion Steps as [|? j q more ? Next Later];subst.
    + right. exists e,u,es. split;[reflexivity|]. split;[constructor|]. split.
      * destruct (exitP z) as [o|] eqn:Exit;[|reflexivity].
        rewrite (final z o Exit) in Step. discriminate.
      * exact (conj Step (conj Good Tail)).
    + rewrite Step in Next. injection Next as <- <-.
      destruct (IH Rest _ _ Later) as [(post & -> & End)|(f & v & post & -> & OK & Live)].
      * left. exists post. now split.
      * right. exists f,v,post. split;[reflexivity|]. exact (conj (Forall_cons _ Good OK) Live).
Qed.

(* The call may be part of a longer execution. Every prefix before its
   return has a defined successor. Longer runs start their suffix at the
   actual returned site, with the caller's observation and clock. *)
Definition returns_to i x events t q target :=
  let z := outside false t q in
  walk point event stepP x events z /\ observes i z target /\
  clock z = count target /\
  (at_table q = false -> forall e w, stepP z = Some (e,w) -> follows i z target e w) /\
  forall prefix u, walk point event stepP x prefix u ->
    (exists post, prefix = events ++ post /\ walk point event stepP z post u) \/
    (exists e next rest, events = prefix ++ e :: rest /\ Forall defined prefix /\
       exitP u = None /\ stepP u = Some (e,next) /\ defined e /\ walk point event stepP next rest z).

Theorem resumed_run : forall i init old origin first plan es sigma own h k K M c r events s t,
  let q := response_point (actual i) sigma own h k K r 0 in
  let target := (sigma,ends k K (State M c) r) in
  ready i ->
  NativeUnrTableExecution.resumed_trace i init old origin first plan es sigma own h k K M c r events ->
  walk (bool * segment)%type event loan_step (false,AtClient s first) events (false,AtClient t q) ->
  returns_to i (outside false s first) events t q target.
Proof.
  intros * Ready (pi & _ & Safe & _ & _ & _ & _ & _ & _ & Past & View & Clock & _) Run.
  pose proof (run_to_client _ _ _ _ _ _ _ Run) as Full.
  split;[exact Full|]. split;[exact (outside_seen _ _ _ _ _ View)|]. split;[exact Clock|].
  split.
  - intros Off e w Step. exact (client_follows _ _ _ _ _ _ _ _ _ Ready Past View Off Step).
  - exact (before_return _ _ _ Full Safe).
Qed.

From CppL Require Import NativeCxxSyntax NativeCxxSemantics NativeKernelProgram
  NativeUnrTableNatural NativeUnrTableNaturalInsert.

Theorem natural_progress : forall i sigma T g p M c q v t keys cq gq A B m op j k K own h,
  let s := Site p cq A (State B m) op j in
  let cmd := Invoke 135 [RLoc p; RLoc q] k in
  let start := (sigma,Running cmd K (State M c)) in
  let first := at_host i sigma own h cmd K in
  let initial := outside false s first in
  i_order T = None -> i_key T = RInt (KU 32) ->
  table_in B cq gq t -> keyed_by t keys -> NativeCxxLogic.below m B ->
  NativeCxxLogic.below c M -> map_at T (rows t) g (State M c) p ->
  fetch M q = Some (V_index v) -> fits_index v ->
  B.observes i first start ->
  exists e z, stepP initial = Some (e,z) /\ follows i initial start e z.
Proof.
  intros * Order Key Table Keys Small Low Map Got Fit View.
  assert (Client : B.client_at i first start).
  { destruct View as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  apply uniform_progress;[exact View|]. intros u.
  destruct (natural_segment i u sigma T g p M c q v t keys cq gq A B m op j k K own h
    Order Key Table Keys Small Low Map Got Fit Client)
    as (index & hit & fs & es & _ & Walk & _ & Empty & Free & Through & Back).
  do 7 eexists. split;[exact Walk|]. split;[exact Through|]. split;[exact Back|exact (eq_trans Free (eq_sym Empty))].
Qed.

Theorem insert_progress : forall i A T sigma own h k K M c B m op part cq gq t keys g p q ix id args raw x,
  let stored := HStore (State [] c) (State M c) (State B m) op part in
  let cmd := Invoke id (inserting p q args) k in
  let start := (sigma,Running cmd K (State M c)) in
  let first := at_host i sigma own h cmd K in
  let initial := outside false (Site p cq A (State B m) op part) first in
  natural_table T stored cq gq t keys ->
  map_at T (rows t) g (State M c) p -> own_object p ->
  fetch M q = Some (V_index ix) -> fits_index ix ->
  insert_arguments T M id args raw x ->
  coerce kernel_layout conversion_depth (i_value T) raw = Some x ->
  B.observes i first start ->
  exists e z, stepP initial = Some (e,z) /\ follows i initial start e z.
Proof.
  intros * Table Map Own Got Fit Args Convert View.
  assert (Client : B.client_at i first start).
  { destruct View as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  apply uniform_progress;[exact View|]. intros u.
  destruct (insert_segment i u A T sigma own h k K M c B m op part cq gq t keys g p q ix id args raw x
    Table Map Own Got Fit Args Convert Client)
    as (full & physical & es & body & ns & saved & N & f & r & t' & keys' & g' &
        Walk & _ & Same & _ & _ & _ & _ & _ & _ & _ & _ & Through & Back & _).
  do 7 eexists. split;[exact Walk|]. split;[exact Through|]. split;[exact Back|exact Same].
Qed.

From CppL Require NativeUnrTableCompared NativeKernelLinearValues.
Theorem typed_progress : forall i T same rs A M c B m op j cq gq t w s v p n g sigma own h k K,
  let key := at_cell n in let cmd := Invoke 135 [RLoc p;RLoc key] k in
  let first := at_host i sigma own h cmd K in
  let start := (sigma,Running cmd K (State M c)) in
  let initial := outside false (Site p cq A (State B m) op j) first in
  i_order T = Some C_TypedTermOrder -> i_key T = RClass C_TypedTerm ->
  table_in B cq gq t -> NativeUnrTableCompared.shown same B t rs ->
  (exists keys, map fst rs = map NativeKernelLinearValues.enc_key keys /\ every NativeKernelLinearValues.key_fits keys) ->
  NativeKernelLinearValues.key_fits (w,s,v) -> fetch M key = Some (enc_typed w s v) ->
  map_at T rs g (State M c) p -> B.observes i first start ->
  exists e z, stepP initial = Some (e,z) /\ follows i initial start e z.
Proof.
  intros * Order TypeKey Table Shown Keys Fit Read Mp View.
  assert (Client : B.client_at i first start).
  { destruct View as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  destruct (recorded_find i T same rs A M c B m op j cq gq t w s v p n g sigma own h k K
    Order TypeKey Table Shown Keys Fit Read Mp Client)
    as (full & res & es & fs & tau & Walk & Through & Back & Same & _).
  eapply member_progress;[exact View|exact Walk|exact Through|exact Back|exact Same].
Qed.

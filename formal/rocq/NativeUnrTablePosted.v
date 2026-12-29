From Stdlib Require Import List ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeKernelProgram NativeKernelOrderedTable NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine
  NativeUnrTableMachine NativeUnrTableProjection NativeUnrTableQuestions
  NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableRangeSteps
  NativeUnrTableRecorded NativeUnrTableLoan NativeUnrTableResident NativeUnrTableSearch NativeUnrSpecialSource.
From CppL Require NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferBound NativeUnrBufferSource NativeUnrBufferClient.
From CppL Require Import NativeUnrTableAgreement NativeUnrTableCompared NativeUnrTableValuesClient NativeUnrTableValuesReceipt.
From CppL Require NativeUnrTableEndpoint NativeUnrBufferReturn NativeUnrTableExecution NativeCxxOrderBridge NativeUnrAnswering.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module B := NativeUnrBufferEndpoint.
Module H := NativeUnrBufferHost.

Module A := NativeUnrTableEndpoint.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation wait := (walk B.point event non_table_step).
Local Abbreviation running E sigma own h k K :=
  ((E,(sigma,H.PRunning k K own h)) : B.point).

(* The pending turns carry no new questions. While the client counts
   down, the source is at the returned command, on its final clock. *)
Definition pending i p n d :=
  match n with
  | 0 => B.observes i p d
  | S m =>
      exists E sigma own h cmd K bits,
        p = running E sigma own h (turn_number (S m) bits (fun _ => cmd)) K /\
        B.observes i (running E sigma own (Nat.iter (S m) ticked h) cmd K) d
  end.

Lemma pending_time : forall i p n d, pending i p n d -> count d = B.clock p + n.
Proof.
  intros i p [|n] d P.
  - rewrite Nat.add_0_r. exact (B.on_time _ _ _ P).
  - destruct P as (E & sigma & own & h & cmd & K & bits & -> & End).
    rewrite (B.on_time _ _ _ End),digits_store. reflexivity.
Qed.

Lemma pending_tick : forall i p n d, pending i p (S n) d ->
  exists q, non_table_step p = Some (Tick,q) /\ pending i q n d.
Proof.
  intros * (E & sigma & own & h & cmd & K & bits & -> & End).
  rewrite Nat.iter_succ_r in End.
  exists (running E sigma own (ticked h)
    (turn_number n (2 * bits + turn E (next (client h)) mod 2) (fun _ => cmd)) K).
  split;[reflexivity|]. destruct n;[exact End|].
  exists E,sigma,own,(ticked h),cmd,K,(2 * bits + turn E (next (client h)) mod 2).
  exact (conj eq_refl End).
Qed.

Lemma waiting_return : forall i E sigma own h k K r n q d,
  wait (response_point E sigma own h k K r n) (List.repeat Tick n) q ->
  B.observes i q d -> pending i (response_point E sigma own h k K r n) n d.
Proof.
  intros i E sigma own h k K r n. revert r h.
  assert (Turns : forall m cmd bits h q,
      wait (running E sigma own h (turn_number m bits (fun _ => cmd)) K) (List.repeat Tick m) q ->
      q = running E sigma own (Nat.iter m ticked h) cmd K).
  { induction m as [|m IH]; intros cmd bits h q Run.
    - inversion Run. reflexivity.
    - inversion Run as [|? e y es ? Step Tail];subst.
      assert (Next : y = running E sigma own (ticked h)
        (turn_number m (2 * bits + turn E (next (client h)) mod 2) (fun _ => cmd)) K).
      { change (Some (Tick,running E sigma own (ticked h)
          (turn_number m (2 * bits + turn E (next (client h)) mod 2) (fun _ => cmd)) K) = Some (Tick,y)) in Step.
        now injection Step. }
      subst y. rewrite Nat.iter_succ_r. eapply IH. exact Tail. }
  intros r h q d Run End. destruct n as [|n];[inversion Run;subst;exact End|].
  destruct r as [v|ex].
  - exists E,sigma,own,h,(k v),K,0. split;[reflexivity|].
    rewrite <- (Turns (S n) (k v) 0 h q Run). exact End.
  - inversion Run as [|? e y es ? Step Tail];subst.
    change (B.stepP (response_point E sigma own h k K (NativeUnrTableLogic.Thrown ex) (S n)) = Some (Tick,y)) in Step.
    unfold B.stepP, B.advance, H.ppace, H.pstep, response_point in Step.
    cbn [snd fst] in Step. unfold H.punwind in Step.
    destruct K as [|[] K]; try discriminate.
    + destruct (NativeUnrBufferClient.retired a h); discriminate.
    + destruct (h0 ex);[destruct (storage_failure ex)|];discriminate.
Qed.

Lemma receipt_tail : forall x e y es n, segment_step x = Some (e,y) ->
  receipt x (e :: es) n -> es <> [] -> receipt y es n.
Proof.
  intros * Step (pre & out & z & Eq & Run & Due) Live.
  destruct pre as [|a pre];[injection Eq as _ ->;contradiction|].
  injection Eq as <- ->. inversion Run as [|? f q ? ? One Tail];subst.
  rewrite Step in One. injection One as <-. exists pre,out,z. now split.
Qed.
Lemma receipt_last : forall x e n, receipt x [e] n -> due x = n.
Proof.
  intros * ([|a pre] & j & y & Eq & Run & Due).
  - inversion Run;subst;reflexivity.
  - injection Eq as _ Empty. destruct pre;discriminate.
Qed.


(* The extra counter is an observation of read_end. It never supplies
   an argument to the physical machine or replaces an emitted event. *)
Definition compared_put (p : B.point) :=
  match snd (snd p) with
  | H.PRunning (Invoke j (RLoc l :: _) _) _ own h =>
      if orb (Pos.eqb j 136) (Pos.eqb j 137) then
        match fetch (memory (view NativeUnrBufferSource.kernel_anatomy own h)) l with
        | Some (VMap (Some _) _ _ _) => true
        | _ => false
        end
      else false
  | _ => false
  end.

Definition point : Type := A.point * nat.
Definition duration y :=
  match snd (A.active y) with
  | AtText _ _ _ _ => compared_put (A.client_point y)
  | _ => false
  end.
Definition advance y n z :=
  match n with
  | S m => m
  | 0 => match snd (A.active z) with
         | AtClient _ _ => if duration y then due (snd (A.active y)) else 0
         | _ => 0
         end
  end.
Definition stepP (v : point) :=
  let '(y,n) := v in
  match A.stepP y with
  | Some (e,z) => Some (e,(z,advance y n z))
  | None => None
  end.
Definition clock (v : point) := A.clock (fst v) + snd v.
Definition policy (v : point) := A.policy (fst v).
Definition exitP (v : point) := A.exitP (fst v).
Definition below (q v : point) :=
  match snd v with
  | S n => snd q < S n
  | 0 => snd q = 0 /\ A.below (fst q) (fst v)
  end.

Lemma below_ends : well_founded below.
Proof.
  assert (Base : forall y, Acc below (y,0)).
  { intros y. induction (A.below_ends y) as [y _ IH].
    constructor. intros [z m] [Eq Less]. cbn in Eq. subst m. exact (IH _ Less). }
  intros [y n]. revert y. induction n using lt_wf_ind. intros.
  destruct n as [|n];[apply Base|]. constructor. intros [z m] Less. exact (H _ Less z).
Qed.

Definition returning i y d :=
  let p := A.client_point y in
  let x := snd (A.active y) in
  B.observes i p d /\
  exists t q es fs target n,
    walk segment event segment_step x es (AtClient t q) /\
    receipt x es n /\ fs <> [] /\
    course drawing reply event count (stepping i) (table_reply i (answers_on x es (A.replies y))) d fs target /\
    pending i q n target /\
    (forall c j ds, In (RequestAt c j ds) fs -> count d <= c < count target) /\
    accounted (actual i) fs (A.sent y ++ requests es).

Definition observes (i : invocation) (v : point) (d : drawing) :=
  let '(y,n) := v in
  match n with
  | 0 => if duration y then returning i y d else A.observes i y d
  | S m =>
      match snd (A.active y) with
      | AtClient _ p => A.client_point y = p /\ pending i p (S m) d
      | _ => False
      end
  end.

Lemma on_time : forall i y d, observes i y d -> count d = clock y.
Proof.
  intros i [y [|n]] d V.
  - unfold clock. cbn [snd fst]. rewrite Nat.add_0_r.
    cbn [observes] in V. destruct (duration y).
    + exact (B.on_time _ _ _ (proj1 V)).
    + exact (A.on_time _ _ _ V).
  - cbn [observes] in V. destruct (snd (A.active y)) as [| |t p];try contradiction.
    unfold clock,A.clock. cbn [snd fst]. rewrite (proj1 V). exact (pending_time _ _ _ _ (proj2 V)).
Qed.

Definition reflects (v : point) e fs :=
  let '(y,n) := v in n = 0 /\
  if duration y then
    forall z, stepP v = Some (e,z) ->
      (forall c j ds, In (RequestAt c j ds) fs -> clock v <= c < clock z) /\
      accounted (fst (A.client_point y)) fs (A.sent y ++ requests [e])
  else A.reflects y e fs.

Definition recorded (v : point) es := A.recorded (fst v) es.
Lemma record_step : forall v es e w, recorded v es -> stepP v = Some (e,w) ->
  recorded w (es ++ [e]).
Proof.
  intros [y n] es e w Old Step. unfold stepP in Step.
  destruct (A.stepP y) as [[j z]|] eqn:One;[|discriminate].
  injection Step as -> <-. exact (A.record_step _ _ _ _ Old One).
Qed.

Lemma reflected : forall i pi v es e w d fs x, recorded v es -> observes i v d ->
  stepP v = Some (e,w) -> reflects v e fs ->
  (forall n, clock v <= n < clock w -> pi n = policy v n) ->
  caused (replying (environment i) pi) fs x -> caused (replying (environment i) pi) (es ++ [e]) x.
Proof.
  intros i pi [y m] es e w d fs x Past View Step [Eq Seen] Time Cause. subst m.
  cbn [observes] in View. destruct (duration y) eqn:Mode.
  - destruct (Seen w Step) as [Range Pay].
    assert (Ag : forall c j ds, clock (y,0) <= c < clock w ->
      serve (replying (environment i) pi) c j ds = serve (fst (A.client_point y)) c j ds).
    { intros c j ds Bound. rewrite (serve_now _ pi c ds j), (Time c Bound).
      rewrite <- (serve_now (environment i) (policy (y,0)) c ds j).
      unfold policy,A.policy. cbn [fst]. unfold duration in Mode.
      destruct (snd (A.active y));try discriminate.
      rewrite (proj1 (proj1 View)). reflexivity. }
    destruct Cause as (c & j & ds & Used & Fail). specialize (Range _ _ _ Used).
    rewrite (Ag _ _ _ Range) in Fail.
    destruct (Pay _ _ _ Used x Fail) as (k & needs & At & Bad).
    exists c,k,needs. split;[|rewrite (Ag _ _ _ Range);exact Bad].
    apply asked_for. unfold requests. rewrite flat_map_app.
    exact (incl_app_app (proj1 Past) (incl_refl _) _ At).
  - unfold stepP in Step. destruct (A.stepP y) as [[j z]|] eqn:One;[|discriminate].
    injection Step as -> <-.
    eapply A.reflected;[exact Past|exact View|exact One|exact Seen| |exact Cause].
    intros c Bound. apply Time. unfold clock. cbn [snd fst].
    rewrite Nat.add_0_r. split;[exact (proj1 Bound)|].
    exact (Nat.lt_le_trans _ _ _ (proj2 Bound) (Nat.le_add_r _ _)).
Qed.

Definition follows i y d e z :=
  silent drawing point (observes i) below y z d \/
  NativeUnrAdaptive.shown drawing reply event count (stepping i) point event (observes i) reflects (policy y) y e z d.

Lemma at_client : forall i b t p n d, pending i p n d ->
  observes i (A.outside b t p,n) d.
Proof.
  intros * View. destruct n;[exact (A.outside_seen i p d b t View)|exact (conj eq_refl View)].
Qed.

Lemma tick_progress : forall i y n d, observes i (y,S n) d ->
  exists e z, stepP (y,S n) = Some (e,z) /\ follows i (y,S n) d e z.
Proof.
  intros i [[b [| |t p]] a rs u] n d View;try contradiction.
  cbn [observes A.active snd A.client_point] in View.
  destruct (pending_tick _ _ _ _ (proj2 View)) as (q & Step & End).
  destruct (non_table_step_exact _ _ _ Step) as [Off Move].
  exists Tick,(A.outside b t q,n). split.
  - unfold stepP,A.stepP. cbn [A.active loan_step]. rewrite Off,Move. destruct b;reflexivity.
  - left. exact (conj (at_client i b t q n d End) (Nat.lt_succ_diag_r n)).
Qed.

Lemma text_move : forall i b E w ctx st p rs u d,
  let y := A.Point (b,AtText E w ctx st) p rs u in
  compared_put p = true -> returning i y d ->
  exists e z, stepP (y,0) = Some (e,z) /\ follows i (y,0) d e z.
Proof.
  intros * Mode (View & t & q & es & fs & target & ticks & Run & Due & More & Text & Back & Range & Pay).
  change (walk segment event segment_step (AtText E w ctx st) es (AtClient t q)) in Run.
  change (B.observes i p d) in View.
  inversion Run as [|? e a tail ? Step Rest];subst.
  assert (Next : A.stepP y = Some (e,A.advance y e (delivered b a,a))).
  { unfold A.stepP. cbn [y A.active loan_step]. now rewrite Step. }
  exists e,(A.advance y e (delivered b a,a),advance y 0 (A.advance y e (delivered b a,a))).
  split;[unfold stepP;now rewrite Next|].
  destruct a as [l r|F v c x|l r].
  - cbn [segment_step] in Step. destruct (table_step E ctx st) as [[f z]|];[|discriminate].
    unfold deliver in Step. destruct (receive E w z) as [[s q']|];discriminate.
  - left. assert (Live : tail <> []) by (intros ->;inversion Rest).
    split.
    + change (observes i (A.Point (b,AtText F v c x) p (rs ++ requests [e])
        (NativeUnrTableRecorded.heard (AtText E w ctx st) u),0) d).
      cbn [observes duration A.client_point A.active snd]. rewrite Mode.
      split;[exact View|]. exists t,q,tail,fs,target,ticks.
      split;[exact Rest|]. split;[exact (receipt_tail _ _ _ _ _ Step Due Live)|]. split;[exact More|].
      split.
      * cbn [y A.active snd A.replies] in Text. rewrite (answers_step _ _ _ Step _ _ Live) in Text. exact Text.
      * split;[exact Back|]. split;[exact Range|].
        cbn [A.sent]. rewrite <- app_assoc. unfold requests. cbn [flat_map]. now rewrite app_nil_r.
    + split;[reflexivity|]. split;[|exists e;exact Step].
      eapply A.segment_finishes;[eapply Move;[exact Step|exact Rest]|reflexivity].
  - inversion Rest as [|? ? ? ? ? Bad];[|discriminate]. subst.
    assert (Delay : advance y 0 (A.advance y e (delivered b (AtClient t q),AtClient t q)) = ticks).
    { cbn [advance A.advance A.outside A.active snd y duration A.client_point]. rewrite Mode.
      exact (receipt_last _ _ _ Due). }
    rewrite Delay. right. exists fs,target. split;[exact More|]. split.
    + cbn [policy A.policy A.active A.client_point snd fst A.replies y]. rewrite (proj1 View). exact Text.
    + assert (Last : observes i (A.outside (delivered b (AtClient t q)) t q,ticks) target)
        by (apply at_client;exact Back).
      split;[exact Last|]. split;[reflexivity|].
      change (duration y = true) in Mode. cbn [fst]. rewrite Mode.
      intros z St. unfold stepP in St. rewrite Next,Delay in St. injection St as <-.
      split.
      * intros a j ds Used.
        change (clock (y,0) <= a < clock (A.outside (delivered b (AtClient t q)) t q,ticks)).
        rewrite <- (on_time _ _ _ Last).
        unfold clock,A.clock. cbn [y A.client_point snd fst]. rewrite Nat.add_0_r.
        rewrite <- (B.on_time _ _ _ View). exact (Range _ _ _ Used).
      * cbn [y A.client_point]. rewrite (proj1 View). exact Pay.
Qed.

Lemma physical_step : forall v e w, stepP v = Some (e,w) ->
  A.stepP (fst v) = Some (e,fst w).
Proof.
  intros [y n] e w Step. unfold stepP in Step.
  destruct (A.stepP y) as [[j z]|] eqn:One;[|discriminate].
  injection Step as -> <-. exact One.
Qed.

Lemma final : forall v o, exitP v = Some o -> stepP v = None.
Proof.
  intros [y n] o Exit. unfold stepP. now rewrite (A.final y o Exit).
Qed.

Lemma in_progress : forall i v d, observes i v d ->
  A.observes i (fst v) d \/ exists e w, stepP v = Some (e,w) /\ follows i v d e w.
Proof.
  intros i [y [|n]] d V;[|right;exact (tick_progress _ _ _ _ V)].
  cbn [observes] in V. destruct (duration y) eqn:Mode;[|left;exact V].
  right. destruct y as [[b [|E w ctx st|]] p rs u];try discriminate.
  exact (text_move i b E w ctx st p rs u d Mode V).
Qed.

Lemma exits : forall i v d o, observes i v d -> exitP v = Some o -> snd d = Stopped o.
Proof.
  intros * View End. destruct (in_progress _ _ _ View) as [Prior|(e & w & Step & _)].
  - exact (A.exits i _ d o Prior End).
  - rewrite (final _ _ End) in Step. discriminate.
Qed.

Lemma fault_stops : forall y op z, A.stepP y = Some (Fault op,z) -> A.stepP z = None.
Proof.
  intros y op z Step. unfold A.stepP in Step.
  destruct (loan_step (A.active y)) as [[j [a x]]|] eqn:One;[|discriminate].
  injection Step as -> <-.
  destruct y as [[b [s p|E w ctx st|s p]] u rs u0];cbn [A.active] in One.
  - contradiction (proj1 (A.launch_text s p _ _ _ _ One)).
  - cbn [loan_step segment_step] in One.
    destruct (table_step E ctx st) as [[j z]|] eqn:Go;[|discriminate].
    injection One as -> _ <-.
    destruct (NativeUnrTableExecution.cursor_fault _ _ _ _ _ Go) as [NoneHere Stop].
    unfold deliver. rewrite NoneHere. unfold A.stepP.
    cbn [A.advance A.active snd loan_step segment_step]. now rewrite Stop.
  - destruct (at_table p) eqn:Marked.
    + cbn [loan_step] in One. rewrite Marked in One.
      contradiction (proj1 (A.launch_text _ _ _ _ _ _ One)).
    + destruct (A.outside_move _ _ _ _ _ _ Marked One) as (t & q & -> & Move).
      destruct p as [E [sigma p]]. unfold B.stepP, B.advance, H.ppace in Move. cbn [fst snd] in Move.
      destruct (H.pstep _ _ _ _ _ _ _ p) as [[e v]|] eqn:S; [|discriminate].
      injection Move as -> <-. rewrite (H.pfault_stops _ _ _ _ _ _ _ _ _ _ S). reflexivity.
Qed.

Lemma safe : forall i v e w d, stepP v = Some (e,w) -> observes i w d -> ~ lost d -> defined e.
Proof.
  intros * Step View Live. pose proof (physical_step _ _ _ Step) as One.
  destruct (in_progress _ _ _ View) as [Prior|(j & y & Next & _)].
  - exact (A.safe _ _ _ _ _ One Prior Live).
  - destruct e;try exact I. pose proof (physical_step _ _ _ Next) as More.
    rewrite (fault_stops _ _ _ One) in More. discriminate.
Qed.

Definition progresses i v d := exists e w, stepP v = Some (e,w) /\ follows i v d e w.

Lemma immediate : forall i y d, compared_put (A.client_point y) = false ->
  (exists e z, A.stepP y = Some (e,z) /\
    (silent drawing A.point (A.observes i) A.below y z d \/
     NativeUnrAdaptive.shown drawing reply event count (stepping i) A.point event
       (A.observes i) A.reflects (A.policy y) y e z d)) ->
  progresses i (y,0) d.
Proof.
  intros * Plain (e & z & Step & Sim).
  assert (Mode : duration y = false).
  { unfold duration. destruct (snd (A.active y));auto. }
  assert (Next : duration z = false).
  { unfold A.stepP in Step.
    destruct (loan_step _) as [[j [b u]]|];[|discriminate].
    injection Step as -> <-. destruct u;[reflexivity|exact Plain|reflexivity]. }
  exists e,(z,0). split.
  - unfold stepP. rewrite Step. unfold advance. rewrite Mode.
    destruct (snd (A.active z));reflexivity.
  - destruct Sim as [[View Less]|(fs & d' & More & Text & Back & Same)].
    + left. split;[cbn [observes];now rewrite Next|exact (conj eq_refl Less)].
    + right. exists fs,d'. split;[exact More|]. split;[exact Text|]. split.
      * cbn [observes]. now rewrite Next.
      * split;[reflexivity|]. now rewrite Mode.
Qed.

Theorem text_progress : forall i b E w ctx st p rs u d,
  let y := A.Point (b,AtText E w ctx st) p rs u in
  observes i (y,0) d -> progresses i (y,0) d.
Proof.
  intros * View. cbn [observes duration y A.client_point A.active snd] in View.
  destruct (compared_put p) eqn:Mode.
  - exact (text_move i b E w ctx st p rs u d Mode View).
  - exact (immediate i y d Mode (A.text_progress i b E w ctx st p rs u d View)).
Qed.

Theorem put_progress : forall i s p t es sigma j args k K S tau T r fs own h n last,
  let d := (sigma,Running (Invoke j args k) K S) in
  let d' := (tau,ends k K T r) in
  let q := response_point (actual i) tau own h k K r n in
  B.observes i p d -> compared_put p = true ->
  through_call i d (table_reply i (answers s p es)) fs d' ->
  receipt (AtSite s p) es n ->
  walk segment event segment_step (AtSite s p) es (AtClient t q) ->
  wait q (List.repeat Tick n) last ->
  copy_cost (actual i) fs (es ++ List.repeat Tick n) ->
  B.observes i last d' -> progresses i (A.outside false s p,0) d.
Proof.
  intros * View Mode [Text _] Due Walk Wait Cost End.
  assert (More : fs <> []).
  { intros ->. assert (Eq : d = d') by (unfold d,d';inversion Text;now f_equal).
    unfold d,d' in Eq. destruct r as [v|ex];[|discriminate].
    injection Eq as _ Cmd _. exact (A.invokes_move _ j args k v eq_refl (eq_sym Cmd)). }
  pose proof (course_runs _ _ _ _ _ _ _ Text) as Runs.
  pose proof (copy_accounted _ _ _ _ _ _ _ _ Runs Cost) as Pay.
  assert (Live : ~ spoiled (snd d')) by (unfold d';destruct r;intros [Bad|Bad];discriminate).
  pose proof (proj2 (proj2 (NativeUnrBufferReturn.requests_between _ _ _ _ Runs Live))) as Range.
  pose proof (waiting_return _ _ _ _ _ _ _ _ _ _ _ Wait End) as Back.
  assert (Mark : at_table p = true).
  { destruct (NativeUnrTableExecution.member_returns _ _ _ _ _ Walk)
      as (_ & _ & w & x & e & a & ctx & c & tail & b & rho & z & Dispatch & _).
    exact (dispatch_is_marked _ _ _ _ Dispatch). }
  inversion Walk as [|? e y tail ? Step Rest];subst.
  assert (Launch : forward (subscript p) (segment_step (AtSite s p)) =
                   Some (e,(delivered (subscript p) y,y))) by now rewrite Step.
  destruct (A.launch_text _ _ _ _ _ _ Launch) as (_ & E & w & ctx & st & ->).
  assert (Nonempty : tail <> []) by (intros ->;inversion Rest).
  set (z := A.Point (subscript p,AtText E w ctx st) p (requests [e]) (turn (fst p))).
  exists e,(z,0). split.
  - unfold stepP,A.stepP. cbn [A.outside A.active loan_step]. now rewrite Mark,Step.
  - left. split;[|exact (conj eq_refl I)].
    cbn [observes z duration A.client_point A.active snd]. rewrite Mode.
    split;[exact View|]. exists t,q,tail,fs,d',n.
    split;[exact Rest|]. split;[exact (receipt_tail _ _ _ _ _ Step Due Nonempty)|].
    split;[exact More|]. split.
    + unfold answers in Text. rewrite (answers_step _ _ _ Step _ _ Nonempty) in Text. exact Text.
    + split;[exact Back|]. split;[exact Range|].
      assert (No : requests (List.repeat Tick n) = []).
      { clear. induction n;[reflexivity|exact IHn]. }
      unfold requests in Pay,No. rewrite flat_map_app,No,app_nil_r in Pay.
      cbn [z A.sent]. unfold requests. cbn [flat_map]. rewrite app_nil_r. exact Pay.
Qed.

From CppL Require NativeUnrBufferJoin NativeUnrBufferExecution.

Definition simulated i y d e z :=
  doomed drawing reply event count (stepping i) (NativeUnrAnswering.amiss NativeUnrBufferJoin.strays)
    point policy y d \/ follows i y d e z.

Lemma first : forall i sigma s, owed i -> fit (environment i) ->
  observes i (A.outside false s (B.initial i sigma),0) (begun i sigma).
Proof. intros. apply at_client. exact (B.first i sigma H H0). Qed.

Lemma recorded_first : forall i sigma s,
  recorded (A.outside false s (B.initial i sigma),0) [].
Proof.
  intros. split;[intros r Empty;contradiction|]. exact (conj eq_refl I).
Qed.

Lemma client_step : forall i b s p a rs u d e z,
  let y := (A.Point (b,AtClient s p) a rs u,0) in
  observes i y d -> at_table p = false -> stepP y = Some (e,z) -> simulated i y d e z.
Proof.
  intros * [View [Eq _]] Off Step. change (a = p) in Eq. subst a.
  unfold stepP,A.stepP,y in Step. cbn [A.active] in Step.
  destruct (loan_step (b,AtClient s p)) as [[j [v x]]|] eqn:One;[|discriminate].
  injection Step as -> <-.
  destruct (A.outside_move _ _ _ _ _ _ Off One) as (t & q & -> & Move).
  destruct (NativeUnrBufferExecution.buffer_simulates i p d e q View Move)
    as [Bad|[[End Less]|(fs & d' & More & Text & Back & Same)]].
  - left. exact Bad.
  - right. left. exact (conj (at_client i v t q 0 d End) (conj eq_refl Less)).
  - right. right. exists fs,d'. split;[exact More|]. split;[exact Text|].
    exact (conj (at_client i v t q 0 d' Back) (conj eq_refl (conj Off Same))).
Qed.

Theorem simulated_inside : forall i v d e w,
  observes i v d -> stepP v = Some (e,w) ->
  (forall b s p a rs u, v = (A.Point (b,AtClient s p) a rs u,0) -> at_table p = true ->
     progresses i v d) ->
  simulated i v d e w.
Proof.
  intros i [y [|n]] d e w View Step At.
  - destruct y as [[b [s p|E waiting ctx st|s p]] a rs u];[exfalso;exact (proj2 View)| |].
    + destruct (text_progress i b E waiting ctx st a rs u d View) as (j & z & One & Sim).
      rewrite One in Step. injection Step as -> ->. now right.
    + destruct (at_table p) eqn:Table.
      * destruct (At _ _ _ _ _ _ eq_refl Table) as (j & z & One & Sim).
        rewrite One in Step. injection Step as -> ->. now right.
      * exact (client_step i b s p a rs u d e w View Table Step).
  - destruct (tick_progress _ _ _ _ View) as (j & z & One & Sim).
    rewrite One in Step. injection Step as -> ->. now right.
Qed.

Theorem stops_exit : forall i v d, observes i v d -> stepP v = None ->
  (forall b s p a rs u, v = (A.Point (b,AtClient s p) a rs u,0) -> at_table p = true ->
     progresses i v d) ->
  (forall s p a rs u l x q, v = (A.Point (true,AtClient s p) a rs u,0) -> at_table p = false ->
     B.stepP p = Some (ChangeCell false l x,q) -> exists t, write_through s l x = Some t) ->
  exists o, exitP v = Some o.
Proof.
  intros i [y [|n]] d View Stop At Write.
  - destruct y as [[b [s p|E waiting ctx st|s p]] a rs u];[exfalso;exact (proj2 View)| |].
    + destruct (text_progress i b E waiting ctx st a rs u d View) as (j & z & One & _).
      rewrite One in Stop. discriminate.
    + destruct (at_table p) eqn:Table.
      * destruct (At _ _ _ _ _ _ eq_refl Table) as (j & z & One & _).
        rewrite One in Stop. discriminate.
      * unfold stepP,A.stepP in Stop. cbn [A.active loan_step] in Stop. rewrite Table in Stop.
        destruct (B.stepP p) as [[e q]|] eqn:One;[|exact (B.stopped p One)].
        destruct b;[|discriminate]. destruct e;try discriminate.
        match type of Stop with context [match ?flag with true => _ | false => _ end] =>
          destruct flag;[discriminate|] end.
        destruct (Write s p a rs u _ _ _ eq_refl Table One) as (t & Done).
        rewrite Done in Stop. discriminate.
  - destruct (tick_progress _ _ _ _ View) as (j & z & One & _).
    rewrite One in Stop. discriminate.
Qed.

From CppL Require Import NativeKernelLinearState NativeKernelObjects NativeKernelEncoding
  NativeUnrTableSites NativeUnrTableStored NativeUnrTableTree NativeUnrTableRegistrationNext
  NativeUnrTableRegistrationFlow NativeUnrTablePathMove NativeUnrTablePathFind
  NativeUnrTableValuesDispatch NativeUnrTableCallbacks NativeUnrTableValuesPhysical
  NativeUnrTableDelivery NativeUnrTableVariableDelivery NativeUnrTableValuesReturn.
From CppL Require NativeCxxLogic NativeKernelLinear NativeKernelLinearValues NativeUnrTablePathCoverage.

Local Abbreviation at_host i sigma own h cmd K := (running (actual i) sigma own h cmd K).

Lemma put_mode : forall i sigma own h k K M c j l args T rs,
  let p := at_host i sigma own h (Invoke j (RLoc l :: args) k) K in
  let d := (sigma,Running (Invoke j (RLoc l :: args) k) K (State M c)) in
  B.observes i p d -> fetch M l = Some (map_value T rs) ->
  compared_put p =
    if orb (Pos.eqb j 136) (Pos.eqb j 137) then
      match i_order T with None => false | Some _ => true end
    else false.
Proof.
  intros * (_ & _ & _ & Raw & Track) Map.
  destruct (entering _ _ _ _ _ _ _ _ _ _ (conj Raw (conj Track I))) as (_ & View & _).
  unfold compared_put,p. cbn [snd]. rewrite View. cbn [memory]. rewrite Map.
  unfold map_value. destruct (i_order T);reflexivity.
Qed.

Lemma same_cost : forall E fs es, requests fs = requests es -> copy_cost E fs es.
Proof.
  intros * Same. exists (requests fs),[]. cbn [flat_map]. rewrite app_nil_r. now split.
Qed.

Theorem division_progress : forall i A n B m op j cq gq t dt key M c p g sigma k K own entry init old,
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
  progresses i (A.outside false s y,0) start.
Proof.
  intros * Ready View Past Table Bl Depth Rows Fit Key Mp Own.
  destruct (division_return i A n B m op j cq gq t dt key M c p g sigma k K own entry init old
     Ready View Past Table Bl Depth Rows Fit Key Mp Own)
    as (h & saved & r & N & f & tau & es & fs & Call & Due & (Walk & Wait) & Same & Paid & Run).
  assert (Mode : compared_put y = true).
  { exact (put_mode i sigma own entry k K M c 136 p [RVal v;RVal (VBool true)] _ _
       View (map_fetch _ _ _ _ _ Mp)). }
  eapply put_progress;[exact View|exact Mode|exact Call|exact Due|exact Walk|exact Wait|
    apply same_cost;exact Same|exact (proj1 (proj1 (proj2 Run)))].
Qed.

Theorem variables_progress : forall i sigma own h k K M c
    a A D m op part slot gen vt addr idx ix w s u budget fields init old,
  let key := at_cell addr in let index := at_cell idx in let kv := enc_typed w s u in
  let p := vars a in let current := Invoke 137 [RLoc p;RMove key;RLoc index] k in
  let start := (sigma,Running current K (State M c)) in
  let here := at_host i sigma own h current K in
  let site := Site p slot A (State D m) op part in
  ready i -> B.observes i here start ->
  reaches drawing reply event count (stepping i) old (begun i init) start ->
  variable_link a M D m slot gen vt ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) -> fetch M key = Some kv ->
  fetch M index = Some (V_index ix) -> fits_index ix ->
  variable_budget vt budget -> NativeKernelLinearValues.key_fits (w,s,u) ->
  progresses i (A.outside false site here,0) start.
Proof.
  intros * Ready Observed Past Link Builder Key Index Fit Budget Good.
  destruct (variables_return i sigma own h k K M c a A D m op part slot gen vt addr idx ix w s u budget
     fields init old Ready Observed Past Link Builder Key Index Fit Budget Good)
    as (saved & N & f & r & final & vt' & tau & es & fs & Call & Due & (Walk & Wait) &
        Same & Paid & Next & Run).
  assert (Mode : compared_put here = true).
  { exact (put_mode i sigma own h k K M c 137 p [RMove key;RLoc index] _ _
       Observed (proj2 (proj2 Link))). }
  eapply put_progress;[exact Observed|exact Mode|exact Call|exact Due|exact Walk|exact Wait|
    apply same_cost;exact Same|exact (proj1 (proj1 (proj2 Run)))].
Qed.

Theorem values_progress : forall i a ds L G budget st rs M c B m op part cq gq t w s v addr idx g
    x te rows sigma own h k K limit init old,
  let p := values_field a in let key := at_cell addr in let expr := at_cell idx in
  let kv := enc_typed w s v in let ex := enc_expression rows x in
  let cmd := Invoke 137 [RLoc p;RLoc key;RLoc expr] k in
  let start := (sigma,Running cmd K (State M c)) in
  NativeKernelLinear.builder_at M a ds L G budget st ->
  NativeUnrTablePathCoverage.cache_room limit st -> (Z.of_nat limit <= 3 * 2 ^ 63)%Z ->
  table_in B cq gq t -> values_kept B t rs ->
  map_at T_values rs g (State M c) p -> NativeCxxLogic.below m B ->
  VKeys.key_fits (w,s,v) -> fetch M key = Some kv ->
  fetch M expr = Some ex -> holds_terms B te rows ->
  let first := at_host i sigma own h cmd K in
  ready i -> B.observes i first start ->
  reaches drawing reply event count (stepping i) old (begun i init) start ->
  let local := expression_locals M idx te x in
  let site := Site p cq (State local c) (State B m) op part in
  progresses i (A.outside false site first,0) start.
Proof.
  intros * Builder Room Bound Table Kept Map Small Fit Key Expr Terms first Ready View Past local site.
  destruct (values_return i a ds L G budget st rs M c B m op part cq gq t w s v addr idx g
    x te rows sigma own h k K limit init old
    Builder Room Bound Table Kept Map Small Fit Key Expr Terms Ready View Past)
    as (full & es & fs & tau & saved & N & f & r & rs' & t' & g' &
        Position & Call & Due & (Walk & Wait) & Cost & Paid & Table' & Kept' & Map' & Run).
  assert (Mode : compared_put first = true).
  { exact (put_mode i sigma own h k K M c 137 p [RLoc key;RLoc expr] _ _
       View (map_fetch _ _ _ _ _ Map)). }
  eapply put_progress;[exact View|exact Mode|exact Call|exact Due|exact Walk|exact Wait|
    exact Cost|exact (proj1 (proj1 (proj2 Run)))].
Qed.

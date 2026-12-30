From Stdlib Require Import List Arith Bool Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeKernelProgram
  NativeKernelEncoding NativeKernelLinearState NativeKernelObjects NativeKernelOrderedTable
  NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers
  NativeUnrPlatforms NativeUnrScope NativeUnrAnswering NativeUnrBufferJoin NativeUnrBufferMachine
  NativeUnrTableMachine NativeUnrTableLoan NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableProjection
  NativeUnrTableStorage NativeUnrTableRouting NativeUnrTableChecking NativeUnrTableAllocation
  NativeUnrTableDonors NativeUnrTableReceivers NativeUnrTableInput NativeUnrTableCopyReceipt NativeUnrTableAddressPath.
From CppL Require NativeUnrTableBuilder NativeUnrTableStable NativeUnrBufferSource
  NativeUnrBufferSteps NativeUnrBufferClosed.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module S := NativeUnrTableStable.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation past_to i sigma pi d :=
  (reaches drawing reply event count (stepping i) pi (begun i sigma) d).
Local Abbreviation via i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation field a f := (NativeCxxValue.member (at_cell a) f).
Local Abbreviation runs := (walk point event stepP).
Local Abbreviation at_host i tau own h cmd K :=
  ((actual i,(tau,H.PRunning cmd K own h)) : B.point).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).

Lemma continued : forall i sigma pi d rho fs z, ready i ->
  past_to i sigma pi d -> via i rho d fs z ->
  count d <= count z /\ exists theta, past_to i sigma theta z.
Proof.
  intros * Ready Past Path.
  assert (Safe : forall theta x, past_to i sigma theta x -> ~ amiss strays x).
  { intros theta x Seen [Lost|Bad].
    - exact (proj2 (call_paces i sigma Ready theta) x Seen Lost).
    - exact (NativeUnrBufferClosed.buffer_stays i sigma theta x Ready Seen Bad). }
  set (theta := fun n => if n <? count d then pi n else rho n).
  assert (Before : past_to i sigma theta d).
  { apply (reaches_alike _ _ _ _ _ _ (NativeUnrAnswering.local strays i) _ Safe pi);
      [exact Past|]. intros n Lt. unfold theta. now rewrite (proj2 (Nat.ltb_lt _ _) Lt). }
  destruct (course_above _ _ _ _ _ _ (NativeUnrAnswering.local strays i) _ Safe
    _ _ _ _ _ Path Before) as [After Up].
  - intros n Le. unfold theta. now rewrite (proj2 (Nat.ltb_ge _ _) Le).
  - split;[exact Up|]. exists theta. exact (course_reaches _ _ _ _ _ _ _ _ _ _ After Before).
Qed.

Lemma taken : forall i sigma pi r v d e t w,
  ready i -> past_to i sigma pi d -> P.observes i v d ->
  stepP (r,v) = Some (e,(t,w)) -> launchable i (fst r) v d ->
  exists fs d', via i (P.policy v) d fs d' /\ P.observes i w d' /\
    (fs = [] -> P.below w v).
Proof.
  intros * Ready Past View Step Can.
  destruct (simulated _ _ _ _ _ _ _ View Step Can)
    as [(fs & z & Path & Bad)|[[Next Less]|(fs & z & NE & Path & Next & _ )]].
  - destruct (continued _ _ _ _ _ _ _ Ready Past Path) as [_ [theta Seen]].
    exfalso. destruct Bad as [Lost|Stray].
    + exact (proj2 (call_paces i sigma Ready theta) z Seen Lost).
    + exact (NativeUnrBufferClosed.buffer_stays i sigma theta z Ready Seen Stray).
  - exists [],d. split;[constructor|]. auto.
  - exists fs,z. exact (conj Path (conj Next (fun Eq => False_rect _ (NE Eq)))).
Qed.

Lemma client_pace : forall i sigma pi p d e q,
  ready i -> past_to i sigma pi d -> B.observes i p d ->
  H.outside join (snd (snd p)) = true ->
  B.stepP p = Some (e,q) ->
  exists G d', led i G d /\
    on drawing reply event count (stepping i) (B.policy p) d = Some (e,d') /\ B.raw i q d'.
Proof.
  intros i sigma pi [E [tau p]] d e q Ready Past (Eq & Ow & Fit & Sn & Tr) Out Step.
  cbn [fst snd] in Eq,Out,Tr. subst E.
  assert (T : B.tracked i p d) by (destruct p;try discriminate Out;exact Tr).
  destruct T as (G & Lead & Accounts & Tags).
  destruct (H.strayb join (H.held p) (snd d)) eqn:Clear.
  { destruct (NativeUnrBufferSteps.stray_amiss i pi _ _ _ Accounts Lead Clear)
      as (es & y & Course & Bad).
    pose proof (course_reaches _ _ _ _ _ _ _ _ _ _ Course Past) as Seen.
    exfalso. destruct Bad as [Lost|Stray].
    - exact (proj2 (call_paces i sigma Ready pi) y Seen Lost).
    - apply (NativeUnrBufferClosed.buffer_stays i sigma pi y Ready Seen).
      destruct Stray as [F Lost]. exists i,F. exact (conj Ow (conj Fit Lost)). }
  assert (Pol : B.policy (actual i,(tau,p)) = reply_at (actual i)).
  { destruct p as [c K own h| | |];try discriminate Out;try reflexivity.
    destruct c;try reflexivity. cbn [H.outside] in Out. cbn [B.policy fst snd].
    destruct (join own i0 args);[reflexivity|reflexivity|discriminate Out]. }
  unfold B.stepP in Step. cbn [fst snd] in Step.
  destruct (B.advance _ _) as [[ev y]|] eqn:One;[|discriminate Step]. injection Step as -> <-.
  destruct (H.client_shown _ _ _ _ _ _ _ _ _ _ Sn Out Clear One) as (d' & Pace & Image).
  exists G,d'. split;[exact Lead|]. split;[|exact Image].
  change (on drawing reply event count (stepping i) (B.policy (actual i,(tau,p))) d = Some (e,d')).
  rewrite Pol. exact Pace.
Qed.

Lemma end_event : forall i sigma pi p d a q fs z,
  ready i -> past_to i sigma pi d -> B.observes i p d ->
  H.outside join (snd (snd p)) = true ->
  B.stepP p = Some (EndCell a,q) ->
  via i (B.policy p) d fs z -> fs <> [] -> S.retired a (snd z).
Proof.
  intros * Ready Past View Out Step Path NE.
  destruct (client_pace _ _ _ _ _ _ _ Ready Past View Out Step) as (G & d' & Lead & Pace & _).
  apply (S.retired_along _ _ _ _ _ Path _ _ (proj1 (proj2 View)) Lead). left.
  inversion Path as [|? j ? es ? First];subst;[contradiction|].
  rewrite Pace in First. injection First as <- _. now left.
Qed.

Lemma live_client : forall i sigma pi (s : site) p d e q fs z a f R,
  ready i -> past_to i sigma pi d -> B.observes i p d ->
  B.stepP p = Some (e,q) -> via i (B.policy p) d fs z ->
  (fs = [] -> B.smaller q p) ->
  a < count d -> ~ S.retired a (snd z) -> f <> F_terms ->
  addresses (client_event R p e) (field a f) = addresses R (field a f).
Proof.
  intros i sigma pi s p d e q fs z a f R Ready Past View Step Path Quiet Old Live Other.
  destruct (H.outside join (snd (snd p))) eqn:Out.
  - apply (client_spares _ _ false s _ p [] (fun _ => 0) 0).
    change (match e with
      | BeginCell _ => a < B.clock p
      | EndCell j => a <> j
      | ChangeCell false q _ => misses_terms (field a f) q
      | _ => True end).
    destruct e;try exact I.
    + now rewrite <- (B.on_time _ _ _ View).
    + intros Eq. subst a. apply Live. eapply end_event;try eassumption.
      intros Nil. destruct (Quiet Nil) as (E & x & y & InP & _).
      destruct p as [E' [tau y']]. destruct y';try discriminate InP;discriminate Out.
    + destruct b;[exact I|]. intros Eq middle Bad.
      change ([] ++ [PField f] = NativeCxxValue.path p0 ++ middle ++ [PField F_terms]) in Bad.
      rewrite app_assoc in Bad. apply app_inj_tail in Bad as [_ Bad]. now injection Bad.
  - destruct p as [E [tau [c K own h| | |]]];try reflexivity;try discriminate Out.
    destruct c;try discriminate Out. cbn [snd H.outside] in Out.
    destruct (join own i0 args) eqn:J;try discriminate Out.
    unfold B.stepP,B.advance,H.ppace in Step. cbn [fst snd H.pstep H.pperform] in Step.
    rewrite J in Step. injection Step as <- <-. reflexivity.
Qed.

Lemma off_table : forall b s p e b' s' q,
  loan_step (b,AtClient s p) = Some (e,(b',AtClient s' q)) ->
  at_table p = false /\ B.stepP p = Some (e,q).
Proof.
  intros * One. destruct (at_table p) eqn:Here.
  - cbn [loan_step] in One. rewrite Here in One. cbn [segment_step] in One.
    destruct (launch_site s p) as [[[j w] z]|];[|discriminate].
    destruct (context_at s w);[|discriminate].
    match type of One with context [match ?r with _ => _ end] => destruct r;discriminate end.
  - destruct (A.outside_move _ _ _ _ _ _ Here One) as (t & y & Eq & Move).
    injection Eq as <- <-. now split.
Qed.

Lemma live_commit : forall i sigma pi v d e w fs z a f R,
  ready i -> past_to i sigma pi d -> P.observes i v d ->
  P.stepP v = Some (e,w) -> via i (P.policy v) d fs z ->
  (fs = [] -> P.below w v) ->
  a < count d -> ~ S.retired a (snd z) -> f <> F_terms ->
  addresses (commit R v e w) (field a f) = addresses R (field a f).
Proof.
  intros i sigma pi [[[b [t y|E waiting ctx st|s p]] c rs u] n] d e
    [[[b' [t' y'|E' waiting' ctx' st'|s' q]] c' rs' u'] m] fs z a f R
    Ready Past View Step Path Quiet Old Live Other;try reflexivity.
  destruct (off_table _ _ _ _ _ _ _ (loan_transition _ _ _ Step)) as [Off Move].
  assert (Kept : addresses (client_event R p e) (field a f) = addresses R (field a f)).
  { destruct n as [|n].
    - assert (Eq : c = p) by exact (proj1 (proj2 View)). subst c.
      apply (live_client i sigma pi s p d e q fs z a f R Ready Past (proj1 View) Move Path);
        try assumption.
      intros Nil. exact (proj2 (Quiet Nil)).
    - destruct (P.pending_tick _ _ _ _ (proj2 View)) as (h & Ticked & _).
      destruct (non_table_step_exact _ _ _ Ticked) as [_ Act].
      rewrite Act in Move. injection Move as <- <-.
      exact (client_spares _ _ b s p c rs u 0 Tick I). }
  destruct b;[|exact Kept]. destruct e;try exact Kept. destruct b;[exact Kept|reflexivity].
Qed.

Lemma live_step : forall i sigma pi r v d e t w fs z a f,
  ready i -> past_to i sigma pi d -> P.observes i v d ->
  stepP (r,v) = Some (e,(t,w)) -> via i (P.policy v) d fs z ->
  (fs = [] -> P.below w v) ->
  a < count d -> ~ S.retired a (snd z) -> f <> F_terms ->
  addresses (fst t) (field a f) = addresses (fst r) (field a f).
Proof.
  intros * Ready Past View Step Path Quiet Old Live Other.
  unfold stepP in Step.
  destruct (select _ _) as [x|] eqn:Pick;[|discriminate].
  destruct (P.stepP _) as [[j y]|] eqn:One;[|discriminate].
  destruct (prepare _ _) as [R|] eqn:Do;[|discriminate].
  injection Step as <- <- <-. cbn [fst].
  rewrite (finish_addresses _ _ _ _ _ _ One).
  transitivity (addresses R (field a f));[|unfold addresses;now rewrite (prepared_headers _ _ _ Do)].
  unfold select in Pick. destruct (calling v) as [p|] eqn:Call.
  - destruct (locate _ _) as [s|];[|discriminate]. injection Pick as <-.
    destruct (called _ _ Call) as (b & s' & c & rs & u & Eq & Here).
    pose proof (loan_transition _ _ _ One) as Loan.
    destruct y as [[[v' [t q|E waiting ctx st|t q]] c' rs' u'] m];try reflexivity.
    destruct (off_table _ _ _ _ _ _ _ Loan) as [Off _]. congruence.
  - injection Pick as <-. exact (live_commit _ _ _ _ _ _ _ _ _ _ _ _ Ready Past View One Path Quiet Old Live Other).
Qed.

(* Only strictly shorter prefixes are used to justify a dispatch.
   The receiver currently under consideration need not be served. *)
Definition earlier i sigma n := forall pi pre r v d, List.length pre < n ->
  runs (initial i sigma) pre (r,v) ->
  past_to i sigma pi d -> P.observes i v d -> launchable i (fst r) v d.

Lemma one_more : forall x es y e z,
  runs x es y -> stepP y = Some (e,z) -> runs x (es ++ [e]) z.
Proof.
  intros * Run. induction Run as [x|x j y fs w Step Tail IH];intro Last.
  - econstructor;[exact Last|constructor].
  - econstructor;[exact Step|exact (IH Last)].
Qed.

Lemma live_path : forall i sigma n, ready i -> owed i -> earlier i sigma n ->
  forall x es y, runs x es y ->
  forall pre pi d, runs (initial i sigma) pre x ->
  List.length pre + List.length es <= n -> past_to i sigma pi d -> P.observes i (snd x) d ->
  exists theta z, past_to i sigma theta z /\ P.observes i (snd y) z /\
    forall a, a < count d -> ~ S.retired a (snd z) ->
      ~ S.retired a (snd d) /\ forall f, f <> F_terms ->
      addresses (fst (fst y)) (field a f) = addresses (fst (fst x)) (field a f).
Proof.
  intros i sigma n Ready Ow Before x es y Run.
  induction Run as [x|[r v] e [t w] fs y Step Tail IH];intros pre pi d Prefix Len Past View.
  - exists pi,d. split;[exact Past|]. split;[exact View|]. intros a _ Live. now split.
  - cbn [List.length] in Len.
    pose proof (Before pi pre r v d ltac:(lia) Prefix Past View) as Can.
    destruct (taken _ _ _ _ _ _ _ _ _ Ready Past View Step Can)
      as (events & d' & Path & Next & Quiet).
    destruct (continued _ _ _ _ _ _ _ Ready Past Path) as [Le [theta Moved]].
    destruct (IH _ _ _ (one_more _ _ _ _ _ Prefix Step)
      ltac:(rewrite length_app;cbn [List.length];lia) Moved Next) as (rho & z & Seen & End & Keep).
    exists rho,z. split;[exact Seen|]. split;[exact End|]. intros a Old Here.
    destruct (Keep a (Nat.lt_le_trans _ _ _ Old Le) Here) as [Alive Eq].
    split.
    + intro Gone. apply Alive.
      assert (Reach : exists G, led i G d).
      { clear -Past. induction Past as [|x j y Start [G Lead] One].
        - eexists;constructor.
        - eexists. eapply LedNext;[exact Lead|exact One]. }
      destruct Reach as [G Lead].
      apply (S.retired_along _ _ _ _ _ Path _ _ Ow Lead). now right.
    + intros f Other. rewrite (Eq _ Other).
      exact (live_step _ _ _ _ _ _ _ _ _ _ _ _ _ Ready Past View Step Path Quiet Old Alive Other).
Qed.

Lemma declaration_time : forall R old b s c rs u n E tau v k K own h e t w,
  let y := (A.Point (b,AtClient s (E,(tau,H.PRunning (Begin v k) K own h))) c rs u,n) in
  stepP ((R,old),y) = Some (e,(t,w)) ->
  next (client h) < P.clock w.
Proof.
  intros * Step. assert (Pick : select R y = Some y) by (destruct n;reflexivity).
  assert (Skip : prepare (R,old) y = Some R) by (destruct old as [[[l x]|] mark];reflexivity).
  unfold stepP in Step. change (fst (R,old)) with R in Step. rewrite Pick,Skip in Step.
  unfold y,P.stepP,A.stepP,loan_step in Step. cbn [A.active at_table calls_table snd] in Step.
  destruct b;injection Step as <- <- <-.
  all: unfold P.clock; eapply Nat.lt_le_trans;[exact (Nat.lt_succ_diag_r _)|apply Nat.le_add_r].
Qed.

Theorem receiver_fields : forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n ->
  forall pre R old b s c rs u m E tau pc pl q first amount k K own h e t w es
    r b' s' u' tau' cmd K' own' h',
  let val := NativeUnrTableBuilder.empty_builder pc pl q first amount in
  let addr := next (client h) in let base := next (space R) in
  let y := (A.Point (b,AtClient s (E,(tau,H.PRunning (Begin val k) K own h))) c rs u,m) in
  let p := at_host i tau' own' h' cmd K' in
  List.length pre + S (List.length es) <= n ->
  runs (initial i sigma) pre ((R,old),y) ->
  stepP ((R,old),y) = Some (e,(t,w)) ->
  runs (t,w) es (r,(A.Point (b',AtClient s' p) p [] u',0)) ->
  In addr (map fst (memory (src own' h'))) ->
  addresses (fst r) (field addr F_divisions_) = Some base /\
  addresses (fst r) (field addr F_variables_) = Some (S base) /\
  addresses (fst r) (field addr F_values_) = Some (S (S base)) /\
  addresses (fst r) (field addr F_ranges_) = Some (S (S (S base))).
Proof.
  intros i sigma n Ready Ow Fit Before. intros * Len Prefix Step Suffix Used.
  pose proof (one_more _ _ _ _ _ Prefix Step) as Through.
  destruct (live_path _ _ _ Ready Ow Before _ _ _ Through [] (reply_at (actual i)) (begun i sigma)
    (Stay _ _ _ _) ltac:(rewrite length_app;cbn [List.length];lia) (Reached _ _ _ _ _ _ _)
    (P.first _ _ _ Ow Fit)) as (pi & d & Past & Seen & _).
  destruct (live_path _ _ _ Ready Ow Before _ _ _ Suffix _ _ _ Through
    ltac:(rewrite length_app;cbn [List.length];lia) Past Seen)
    as (rho & z & _ & End & Keep).
  assert (View : B.observes i p z) by exact (proj1 End).
  pose proof (running_source _ _ _ _ _ _ _ View) as Eq. subst z.
  assert (Old : addr < count d).
  { rewrite (P.on_time _ _ _ Seen). exact (declaration_time _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Step). }
  destruct (Keep _ Old ltac:(intros [_ Gone];exact (Gone Used))) as [_ Each].
  change (forall f, f <> F_terms -> addresses (fst r) (field addr f) =
     addresses (fst t) (field addr f)) in Each.
  rewrite (Each F_divisions_ ltac:(discriminate)),(Each F_variables_ ltac:(discriminate)),
    (Each F_values_ ltac:(discriminate)),(Each F_ranges_ ltac:(discriminate)).
  rewrite (proj2 (begin_committed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Step)).
  exact (builder_slots R addr).
Qed.

Theorem receiver_induction :
  (forall i sigma, ready i -> forall pi es r b site u tau cmd K own h,
    let p := at_host i tau own h cmd K in
    let d := (tau,Running cmd K (src own h)) in
    runs (initial i sigma) es (r,(A.Point (b,AtClient site p) p [] u,0)) ->
    past_to i sigma pi d -> B.observes i p d ->
    earlier i sigma (List.length es) -> local_attachment i (fst r) cmd (src own h)) ->
  receivers.
Proof.
  intro Prove. apply (proj2 receiver_cases).
  intros i sigma Ready pi es r b site u tau cmd K own h p d Run Past View.
  apply (Prove _ _ Ready _ _ _ _ _ _ _ _ _ _ _ Run Past View).
  generalize (List.length es). clear -Ready Prove.
  intro n. induction n as [n IH] using lt_wf_ind.
  intros pi pre r v d Bound Run Past View p Called.
  destruct (called _ _ Called) as (b & s & a & rs & u & -> & Table).
  change (B.observes i a d /\ a = p /\ rs = []) in View.
  destruct View as [Base [-> ->]].
  pose proof (calls_on_checks i p d Base Table) as Check.
  destruct p as [E [tau raw]]. destruct raw as [c K own h| | |];try discriminate.
  destruct c;try discriminate.
  pose proof (proj1 Base) as Eq. cbn [fst] in Eq. subst E.
  pose proof (running_source i tau own h (Invoke i0 args k) K _ Base) as Eq. subst d.
  destruct (receiver_input _ _ _ _ _ _ _ _ _ _ Ready Past Base Table Check) as [Form Search].
  pose proof (Prove i sigma Ready pi pre r b s u tau (Invoke i0 args k) K own h
    Run Past Base (IH _ Bound) Table Check Form Search) as Link.
  destruct (src own h) as [M c] eqn:Client.
  pose proof (proj2 (numbered_run _ _ _ _ _ Run)) as Small.
  destruct (space (fst r)) as [D m] eqn:Heap.
  cbn [memory next] in Link.
  exact (dispatch_linked i sigma pi (fst r) tau own h K M c D m _ Ready Past Base Heap Small Link).
Qed.

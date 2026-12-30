From Stdlib Require Import List ZArith Arith Bool.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeKernelProgram
  NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers
  NativeUnrPlatforms NativeUnrScope NativeUnrAnswering NativeUnrBufferJoin NativeUnrBufferMachine
  NativeUnrBufferReview NativeUnrBufferClosures NativeUnrBufferDefinitions
  NativeUnrTableLoan NativeUnrTableProjection NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableStorage
  NativeUnrTableRouting.
From CppL Require NativeUnrTableClientCalls NativeUnrBufferClient NativeUnrBufferSource NativeUnrRun.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Lemma definition_selected : forall i, definition_call i -> @included ClientRegion (symbol i) = true.
Proof.
  intros [| | |] D; [contradiction|reflexivity|contradiction|reflexivity].
Qed.



Theorem calls_on_checks : forall i p d,
  B.observes i p d -> at_table p = true -> checking i.
Proof.
  intros i [E [sigma raw]] d (_ & Ow & _ & [_ Seen] & Tracked) Table.
  destruct (split_call i) as [Def|Check]; [|exact Check].
  destruct raw as [c K own h| | |];try discriminate.
  destruct c;try discriminate.
  destruct Tracked as (G & Lead & _).
  pose proof (frames_from ClientRegion i Ow (definition_selected i Def)
    NativeUnrTableClientCalls.helper_body G d Lead) as Frames.
  cbn [snd] in Seen,Table. inversion Seen;subst.
  match goal with Eq : Running _ _ _ = snd d |- _ => rewrite <- Eq in Frames end.
  pose proof (NativeUnrTableClientCalls.local_invoke _ _ _ _ _ Frames) as Plain.
  unfold client_number in Plain.
  cbn [at_table snd calls_table] in Table. unfold table_member in Table.
  destruct (NativeUnrMarks.mark_at _ _) in Plain;[discriminate|].
  destruct (NativeUnrMarks.table_at _ _) in Plain,Table;discriminate.
Qed.


Local Abbreviation at_run E tau c K own h :=
  ((E,(tau,H.PRunning c K own h)) : B.point).
Local Abbreviation here b s p u := ((A.Point (b,AtClient s p) p [] u,0) : P.point).
Local Abbreviation visited i sigma es r v := (walk point event stepP (initial i sigma) es (r,v)).
Local Abbreviation seen i sigma pi d :=
  (reaches drawing reply event count (stepping i) pi (begun i sigma) d).

Definition member_sites := forall i sigma, ready i -> checking i ->
  forall pi es r d b s u tau j args k K own h,
  let p := at_run (allocator (environment i)) tau (Invoke j args k) K own h in
  table_member j = true -> visited i sigma es r (here b s p u) ->
  seen i sigma pi d -> B.observes i p d -> served i (fst r) p d.

Theorem dispatch_checks : member_sites -> forall i sigma, ready i ->
  forall pi es r v d, visited i sigma es r v -> seen i sigma pi d ->
  P.observes i v d -> launchable i (fst r) v d.
Proof.
  intros Sites i sigma Ready pi es r v d Run Past View p Called.
  destruct (called _ _ Called) as (b & s & a & rs & u & -> & Table).
  change (B.observes i a d /\ a = p /\ rs = []) in View.
  destruct View as [Base [-> ->]].
  pose proof (calls_on_checks i p d Base Table) as Check.
  destruct p as [E [tau raw]]. destruct raw as [c K own h| | |];try discriminate.
  destruct c;try discriminate.
  pose proof (proj1 Base) as Eq. cbn [fst] in Eq. subst E.
  eapply Sites;[exact Ready|exact Check|exact Table|exact Run|exact Past|exact Base].
Qed.


Lemma before_last : forall start es z, walk point event stepP start es z ->
  start = z \/ exists fs y e, walk point event stepP start fs y /\ stepP y = Some (e,z).
Proof.
  intros * Run. induction Run as [x|x e y fs z Step Tail IH]; [now left|right].
  destruct IH as [->|(pre & w & a & Before & Final)].
  - exists [],x,e. split;[constructor|exact Step].
  - exists (e :: pre),w,a. split;[econstructor;eassumption|exact Final].
Qed.

Local Abbreviation store_view := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy).

Lemma acquired : forall i d b s a rs u n E tau ds k K own h,
  let p := at_run E tau (Acquire ds k) K own h in
  P.observes i (A.Point (b,AtClient s p) a rs u,n) d ->
  B.observes i p d.
Proof.
  intros i d b s a rs u n E tau ds k K own h p View. destruct n.
  - change (B.observes i a d /\ a = p /\ rs = []) in View.
    now destruct View as [Base [-> _]].
  - change (a = p /\ P.pending i p (S n) d) in View.
    destruct (P.pending_tick _ _ _ _ (proj2 View)) as (q & Step & _).
    discriminate.
Qed.

Lemma load_source : forall r v e t w l x,
  stepP (r,v) = Some (e,(t,w)) -> fst (snd t) = Some (l,x) ->
  exists b s a rs u n E tau q f K own h z,
    v = (A.Point (b,AtClient s (at_run E tau (Load q f) K own h)) a rs u,n) /\
    fetch (memory (store_view own h)) q = Some z /\ expression_load q z = Some (l,x).
Proof.
  intros r v e t w l x Step From.
  unfold stepP in Step.
  destruct (select (fst r) v) as [y|] eqn:Pick;[|discriminate].
  destruct (P.stepP y) as [[j d]|];[|discriminate].
  destruct (prepare r v) as [after|]; [|discriminate].
  injection Step as _ <- _. change (saved_load y = Some (l,x)) in From.
  assert (Same : v = y).
  { unfold select in Pick. destruct (calling v) as [p|] eqn:Call;[|now injection Pick].
    destruct (locate (fst r) p) as [s|];[|discriminate]. injection Pick as <-.
    destruct (called _ _ Call) as (b & t & a & rs & u & Eq & Table).
    destruct p as [E [tau raw]]. destruct raw as [c K own h| | |];try discriminate.
    destruct c;discriminate. }
  subst y. destruct v as [[[b [| |s [E [tau raw]]]] a rs u] n];try discriminate.
  destruct raw as [c K own h| | |];try discriminate.
  destruct c;try discriminate.
  cbn [saved_load A.active fst snd] in From.
  match type of From with context [fetch ?M ?q] =>
    destruct (fetch M q) as [z|] eqn:Read;[|discriminate] end.
  do 14 eexists. exact (conj eq_refl (conj Read From)).
Qed.

Lemma read_step : forall E tau q f K own h z l x,
  fetch (memory (store_view own h)) q = Some z -> expression_load q z = Some (l,x) ->
  let p := at_run E tau (Load q f) K own h in
  B.stepP p = Some (Action Access,at_run E tau (f z) K own h) \/
  B.stepP p = Some (Fault Access,(E,(tau,H.PStopped Undefined))).
Proof.
  intros E tau q f K own h z l x Read Value p.
  unfold p,B.stepP,B.advance,H.ppace,H.pstep. cbn [fst snd H.pperform].
  destruct (H.whole own q) eqn:Whole; [right;reflexivity|].
  destruct (resolve NativeUnrBufferSource.kernel_anatomy own h q) as [s|] eqn:Spot;
    [|right;reflexivity].
  pose proof (NativeUnrBufferClient.resolve_reads own h q s Spot (H.whole_false _ _ Whole)) as At.
  rewrite <- At,Read. left. destruct z;try discriminate;reflexivity.
Qed.

Local Abbreviation at_read b s a rs u n E tau q f K own h :=
  ((A.Point (b,AtClient s (at_run E tau (Load q f) K own h)) a rs u,n) : P.point).

Lemma read_next : forall r b s a rs u n E tau q f K own h z l x e t w,
  fetch (memory (store_view own h)) q = Some z -> expression_load q z = Some (l,x) ->
  stepP (r,at_read b s a rs u n E tau q f K own h) = Some (e,(t,w)) ->
  fst t = fst r /\
  (w = (A.outside b s (at_run E tau (f z) K own h),Nat.pred n) \/
   w = (A.outside b s (E,(tau,H.PStopped Undefined)),Nat.pred n)).
Proof.
  intros * Read Value Step.
  assert (Pick : select (fst r) (at_read b s a rs u n E tau q f K own h) =
    Some (at_read b s a rs u n E tau q f K own h)) by (destruct n;reflexivity).
  unfold stepP in Step. rewrite Pick in Step.
  unfold P.stepP,P.A.stepP,loan_step in Step. cbn [P.A.active at_table calls_table snd] in Step.
  assert (Do : prepare r (at_read b s a rs u n E tau q f K own h) = Some (fst r))
    by (unfold prepare,copying;destruct (fst (snd r));[destruct p|];reflexivity).
  rewrite Do in Step.
  destruct (read_step E tau q f K own h z l x Read Value) as [Ok|Faulted];
    [rewrite Ok in Step|rewrite Faulted in Step];destruct b;injection Step as _ <- <-;
    split;try reflexivity;destruct n;first [now left | now right].
Qed.

Definition copy_sites := forall i sigma, ready i ->
  forall pi es r d b s a rs u n tau q f K own h z l x ds k,
  let E := allocator (environment i) in
  visited i sigma es r (at_read b s a rs u n E tau q f K own h) ->
  fetch (memory (store_view own h)) q = Some z -> expression_load q z = Some (l,x) ->
  f z = Acquire ds k -> seen i sigma pi d ->
  B.observes i (at_run E tau (Acquire ds k) K own h) d ->
  donor_at (fst r) (store_view own h) l x ds.

Theorem dispatch_copies : copy_sites -> forall i sigma, ready i ->
  forall pi es r v d, visited i sigma es r v -> seen i sigma pi d ->
  P.observes i v d -> supplied_copy r v.
Proof.
  intros Sites i sigma Ready pi es t w d Run Past View platform src l x ds Copy.
  destruct (fst (snd t)) as [[p j]|] eqn:From;[|unfold copying in Copy;rewrite From in Copy;discriminate].
  destruct (before_last _ _ _ Run) as [Start|(fs & [r v] & e & Pre & Step)].
  { injection Start as <- _. discriminate. }
  destruct (load_source _ _ _ _ _ _ _ Step From)
    as (b & s & a & rs & u & n & E & tau & q & f & K & own & h & z & -> & Read & Value).
  destruct (read_next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Read Value Step)
    as [Same [-> | ->]];unfold copying in Copy;rewrite From in Copy;[|discriminate].
  cbn [A.outside A.active fst snd] in Copy.
  destruct (f z) eqn:Call;try discriminate.
  injection Copy as _ <- <- <- <-.
  pose proof (acquired _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ View) as Base.
  pose proof (proj1 Base) as Eq. cbn [fst] in Eq. subst E.
  rewrite Same. eapply Sites;[exact Ready|exact Pre|exact Read|exact Value|exact Call|exact Past|exact Base].
Qed.

Theorem after_definition_calls : member_sites -> copy_sites -> m7 host.
Proof.
  intros Members Copies. apply from_coverage.
  intros i sigma Ready pi es r v d Run Past View.
  split.
  - exact (dispatch_checks Members i sigma Ready pi es r v d Run Past View).
  - exact (dispatch_copies Copies i sigma Ready pi es r v d Run Past View).
Qed.

(* The handoff to client code on a normal return. A library request need
   not be an allocation in the text, but a normal call refuses none. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrAdaptive NativeUnrPlatforms
  NativeUnrHost NativeUnrEveryPlatform NativeUnrBufferMachine NativeUnrBufferSource NativeUnrBufferLogic NativeUnrBufferHost
  NativeUnrBufferJoin NativeUnrKernelMembers NativeUnrBufferCalls NativeUnrBufferEndpoint NativeUnrBufferSteps.
From CppL Require NativeUnrBufferBound.
From CppL Require Import NativeUnrBufferTags.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).

(* The client clock covers precisely the indices a request can use. *)
Lemma request_time : forall E pick x n q ds y,
  NativeUnrMachine.step E enter open pick x = Some (RequestAt n q ds,y) ->
  clock_of x = n /\ n < clock_of y.
Proof.
  intros E pick [c K s|ex K s|o] n q ds y St; cbn [NativeUnrMachine.step] in St; [| |discriminate St]; injection St as St.
  - destruct c; cbn [NativeUnrMachine.perform] in St;
      repeat match type of St with context [match ?t with _ => _ end] => destruct t eqn:? end;
      try discriminate St; injection St as <- <- <- <-; (split; [reflexivity | apply Nat.lt_succ_diag_r]).
  - unfold NativeUnrMachine.unwind in St.
    repeat match type of St with context [match ?t with _ => _ end] => destruct t eqn:? end; discriminate St.
Qed.
Lemma requests_between : forall E x fs y, runs E enter open x fs y -> ~ spoiled y ->
  ~ spoiled x /\ clock_of x <= clock_of y /\
  forall n q ds, In (RequestAt n q ds) fs -> clock_of x <= n < clock_of y.
Proof.
  intros E x fs y R. induction R as [x|pick x e u fs y S R IH]; intros Ok.
  - split; [exact Ok|]. split; [apply Nat.le_refl | intros n q ds []].
  - destruct (IH Ok) as (Good & Le & Range).
    assert (Up : clock_of x <= clock_of u).
    { destruct (step_clock enter open E pick x e u S) as [Lt|[_ [Bad|Eq]]]; [lia | contradiction | lia]. }
    split; [intros [Eq|Eq]; subst x; discriminate S|]. split; [lia|].
    intros n q ds [Eq|I].
    + subst e. destruct (request_time _ _ _ _ _ _ _ S). lia.
    + specialize (Range n q ds I). lia.
Qed.

(* Use the one complete run given by a contract for any observed stop.
   Equality includes the trace and notes, not just the value. *)
Lemma same_stop : forall E x fs ns o gs ms p,
  bruns E (kernel_buffer E) x fs ns (BStopped o) -> bruns E (kernel_buffer E) x gs ms (BStopped p) ->
  fs = gs /\ ns = ms /\ o = p.
Proof.
  intros E x fs ns o gs ms p F G.
  destruct (bruns_split _ _ _ _ _ _ F eq_refl _ _ _ G) as (rest & more & -> & -> & R).
  inversion R as [|w e v rs qs z S T]; subst; [rewrite !app_nil_r; repeat split | discriminate S].
Qed.

Definition answers (i : invocation) (m : pending) :=
  H.pol (allocator (environment i)) (member (allocator (environment i)))
    ((fun _ => 0), PInside m (started_at (allocator (environment i)) m)).
Definition restored (i : invocation) (sigma : nat -> nat) (m : pending) (own : nat -> bool) :=
  exists G, led i G (sigma,waiting m) /\
    forall a, own a = true -> In a (O.objects G) /\ ~ In (Some a) (map fst (tl (O.grants G))).
Lemma unchanged_grants : forall i sigma m G,
  led i G (sigma,call_site m) -> accounts (p_held m) G ->
  Marks.mark_begins NativeUnrRun.kernel_marks (p_index m) = false ->
  restored i sigma m (p_held m).
Proof.
  intros i sigma m G Le A B.
  destruct (entered_led i (answers i m) G sigma _ _ _ _ _ Le B) as (G' & Le' & Ob & Gr).
  exists G'. split; [exact Le'|]. intros a Ow. rewrite Ob, Gr. exact (A a Ow).
Qed.

Lemma normal_return : forall i sigma m gs ns h r v own h',
  let E := allocator (environment i) in
  bruns E (kernel_buffer E) (started_at E m) gs ns (BStopped (Returned h r)) ->
  Forall defined gs -> j_back (joint_of (member E) m) h r = Some (v,own,h') ->
  tidy E own h' -> tagged own (memory (view kernel_anatomy own h')) -> restored i sigma m own ->
  comes_back i (answers i m) (p_index m) (p_args m) (view kernel_anatomy (p_held m) (p_store m))
    (Returned (view kernel_anatomy own h') v) -> certified i sigma m.
Proof.
  intros i sigma m gs ns h r v own h' E Run Safe Hand T Tags (G & Le & A) Back. subst E.
  right. split.
  - exists gs, ns, h, (Normal r). exact (conj Run Safe).
  - intros fs ms o R. cbv zeta. intros e z St. destruct (same_stop _ _ _ _ _ _ _ _ Run R) as (_ & _ & <-).
    cbv beta iota zeta delta [stepP advance ppace fst snd pstep pleave parranges] in St.
    rewrite Hand in St.
    injection St as <- <-.
    destruct (Back sigma (p_next m) (p_frames m)) as (es & (C & Ne & Give) & Paid).
    destruct (Give G Le) as (G' & Le' & Ob & Gr).
    exists es, (sigma,Running (p_next m v) (p_frames m) (view kernel_anatomy own h')).
    split; [exact Ne|]. split; [exact C|]. split.
    + split; [split; [reflexivity | constructor; exact T]|]. split; [|exact I].
      exists G'. split; [exact Le'|]. split; [|exact Tags]. intros a Ow. rewrite Ob, Gr. exact (A a Ow).
    + right. intros z' Eq. cbv beta iota zeta delta [stepP advance ppace fst snd pstep pleave parranges] in Eq.
      rewrite Hand in Eq. injection Eq as <-. split.
      * pose proof (course_runs (environment i) enter open (answers i m) _ _ _ C) as Runs.
        refine (proj2 (proj2 (requests_between _ _ _ _ Runs _))). intros [Bad|Bad]; discriminate Bad.
      * intros es' x _ Ca. exfalso. exact (Paid x Ca).
Qed.

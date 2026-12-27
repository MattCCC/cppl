(* The label of a completed prefix fixes only earlier platform answers.
   Private comparisons may therefore use any policy from this point on,
   including the concrete host's allocation policy. *)
From Stdlib Require Import List Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrAdaptive NativeUnrPlatforms
  NativeUnrHost NativeUnrEveryPlatform NativeUnrRealize NativeUnrSortedHost.
From CppL Require NativeUnrBufferReturn.
Local Open Scope nat_scope.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).

Section Policy.
Variable E : platform.
Variable before after : nat -> reply.
Local Abbreviation F := (replying E before).
Local Abbreviation G := (replying E after).

Definition same_from (x : config) :=
  ~ spoiled x -> forall n, clock_of x <= n -> before n = after n.

Lemma next_policy : forall pick x e y, step G enter open pick x = Some (e,y) ->
  same_from x -> step F enter open pick x = Some (e,y) /\ same_from y.
Proof.
  intros pick x e y S Same. assert (OK : ~ spoiled x) by (intros [->| ->]; discriminate S).
  specialize (Same OK). split.
  - rewrite (step_now E enter open before pick x), (Same _ (Nat.le_refl _)),
      <- (step_now E enter open after pick x). exact S.
  - intros Good n L. apply Same. destruct (step_clock enter open G _ _ _ _ S) as [Lt|[_ [Bad|Eq]]];
      [lia|contradiction|lia].
Qed.
Lemma run_policy : forall x es y, runs G enter open x es y ->
  same_from x -> runs F enter open x es y /\ same_from y.
Proof.
  intros x es y R. induction R as [x|pick x e u fs y S R IH]; intros Agree.
  - split; [constructor|exact Agree].
  - destruct (next_policy _ _ _ _ S Agree) as [Step Same].
    destruct (IH Same) as [Run End]. split; [econstructor; eassumption|exact End].
Qed.
Lemma ends_policy : forall x,
  Acc (fun y x => exists pick e, step F enter open pick x = Some (e,y)) x ->
  same_from x -> Acc (fun y x => exists pick e, step G enter open pick x = Some (e,y)) x.
Proof.
  intros x A. induction A as [x _ IH]. intros Same. constructor. intros y (pick & e & S).
  destruct (next_policy _ _ _ _ S Same) as [Step End]. apply IH; [exists pick, e; exact Step|exact End].
Qed.
Lemma passes_policy : forall s c, NativeUnrRealize.passes F enter open s c ->
  same_from (Running c nil s) -> NativeUnrRealize.passes G enter open s c.
Proof.
  intros s c P. induction P as [s c Ends Done Sub IH]. intros Same. constructor.
  - exact (ends_policy _ Ends Same).
  - intros es o Run. destruct (run_policy _ _ _ Run Same) as [Old _].
    specialize (Done es o Old). destruct o as [t r|t e| |]; try exact Done.
    destruct Done as [Fail (n & index & ds & Asked & Claim)]. split; [exact Fail|].
    exists n, index, ds. split; [exact Asked|].
    destruct (NativeUnrBufferReturn.requests_between _ _ _ _ Run ltac:(intros [B|B]; discriminate B))
      as (Ok & _ & Requests).
    rewrite (serve_now E after n ds index), <- (Same Ok n (proj1 (Requests n index ds Asked))),
      <- (serve_now E before n ds index). exact Claim.
  - intros es k ask K t i j probe Run A. destruct (run_policy _ _ _ Run Same) as [Old End].
    apply (IH _ _ _ _ _ _ _ _ Old A). intros _ n L. apply End; [intros [B|B]; discriminate B|exact L].
Qed.
Theorem checked_policy : forall x, checked F enter open x -> same_from x -> checked G enter open x.
Proof.
  intros [c K s| |] H Same; try exact I. destruct c; try exact I.
  intros i j. specialize (H i j). destruct (ask i j); [|exact I].
  apply passes_policy; [exact H|]. intros _ n L. apply Same; [intros [B|B]; discriminate B|exact L].
Qed.
End Policy.

Theorem checked_replies : forall i sigma pi d, ready i ->
  NativeUnrAdaptive.reaches drawing reply event count (stepping i) pi (begun i sigma) d ->
  forall policy, checked (replying (environment i) policy) enter open (snd d).
Proof.
  intros i sigma pi d R Re policy. set (both := fun n => if n <? count d then pi n else policy n).
  assert (Seen : NativeUnrAdaptive.reaches drawing reply event count (stepping i) both (begun i sigma) d).
  { refine (reaches_alike drawing reply event count (stepping i) lost (pace_local _ _ _)
      (begun i sigma) (fun p => proj2 (call_paces i sigma R p)) pi both d Re _).
    intros n Lt. unfold both. now rewrite (proj2 (Nat.ltb_lt _ _) Lt). }
  apply (checked_policy _ both _ _ (answering_checks i sigma both d R Seen)). intros _ n Le.
  unfold both, count. now rewrite (proj2 (Nat.ltb_ge _ _) Le).
Qed.

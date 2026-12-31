(* What a run of the kernel loses on a platform whose stack ends.

   source_host has room for every call, so NativeUnrClosed.kernel_refined says
   that each run comes to its exit. A thread has a stack of some size. Where the
   stack is used up the platform stops the thread: the guard page behind it, and
   the probes that a compiler puts into a function with a large frame.

   `stopping allows` is source_host on such a platform. It takes a step only
   where `allows` holds of it: of the situation before the step, of its event and
   of the situation after it. Where no step is allowed the run stands still
   without an exit. Nothing is asked of `allows`, so it stands for any limit: on
   the calls that wait, on the size of their frames, on all that one step does
   inside, as the copy, the end or the comparison of a nested object.

   - any_stop, any_stop_callable, any_stop_gap: whatever is allowed, a run ends,
     no operation of it is undefined, and at an exit that it reaches holds what
     kernel_refined says of that exit, with what is published there. Too small a
     stack takes an answer away and makes none wrong.
   - any_room: on the platform that has room for `room` waiting calls and no
     more, a run that stands still without an exit stopped at a call for which
     there was no room.
   - enough_room: room for D * S lambdas + turns calls is enough, for any depth D
     at which the evaluator ends the call. The refinement holds of that start
     as it does on source_host: no run is stopped and each comes to its exit.

   So the stack that a run needs is a demand on the platform, stated in calls,
   and what is trusted of a platform that does not meet it is that a used-up
   stack stops the thread. How many octets a frame takes is not said, nor how
   deep the copy, the end and the comparison of an object recurse: they are one
   step here, and compiled they recurse as deep as the object is nested. *)
From Stdlib Require Import List Arith Lia.
From CppL Require Import NativeUnrTarget NativeExecution NativeCxxPlatform NativeSourceOctets KernelEntry NativeObligations NativeKernelSourceDispatch
  NativeUnrMachine NativeUnrHost NativeUnrScope NativeUnrProgress NativeUnrClosed NativeUnrValid NativeUnrRunWithin NativeUnrHostWithin.
Import ListNotations.
Local Open Scope nat_scope.

Module On.
Lemma one_more : forall H s es t e u, NativeUnrTarget.path H s es t -> transition H t e u ->
  NativeUnrTarget.path H s (es ++ [e]) u.
Proof.
  intros H s es t e u W. induction W as [s|s t v x es Move W IH]; intros Last; cbn [app];
    [exact (More H _ _ _ _ _ Last (Here H _)) | exact (More H _ _ _ _ _ Move (IH Last))].
Qed.

Section Host.
Variable H : semantics.
Hypothesis refined : m7 H.

Section Stopping.
Variable allows : (configuration H) -> event -> (configuration H) -> Prop.
Definition stopping : semantics := {|
  configuration := (configuration H); start := start H; observe_arguments := observe_arguments H;
  transition := fun s e t => transition H s e t /\ allows s e t;
  observe_exit := observe_exit H |}.

Lemma stopping_path : forall s es t, NativeUnrTarget.path stopping s es t -> NativeUnrTarget.path H s es t.
Proof. intros s es t W. induction W as [|s t u e es [Move _] W IH]; [constructor | econstructor; eassumption]. Qed.
Lemma stopping_ends : forall s, Acc (successor H) s -> Acc (successor stopping) s.
Proof. intros s A. induction A as [s _ IH]. constructor. intros t (e & Move & _). apply IH. exists e. exact Move. Qed.
Lemma stopping_last : forall t, (forall u, ~ successor H u t) -> forall u, ~ successor stopping u t.
Proof. intros t Last u (e & Move & _). exact (Last u (ex_intro _ e Move)). Qed.

Theorem any_stop : forall f s, f = entry_point \/ f = define_point -> start stopping source_octets f s -> exists i,
  observe_arguments stopping s = Some i /\ symbol i = f /\ represented i /\ Acc (successor stopping) s /\
  forall es t, NativeUnrTarget.path stopping s es t -> Forall NativeUnrTarget.defined es /\
    forall o, observe_exit stopping t = Some o -> (forall u, ~ successor stopping u t) /\ post i es o.
Proof.
  intros f s Public Begins. destruct (proj2 (proj1 refined f Public) s Begins) as (i & Obs & Sy & Rep & Ends & Paths).
  exists i. split; [exact Obs|]. split; [exact Sy|]. split; [exact Rep|]. split; [exact (stopping_ends s Ends)|].
  intros es t W. destruct (Paths es t (stopping_path s es t W)) as [Def Exit]. split; [exact Def|].
  intros o Out. change (observe_exit H t = Some o) in Out. rewrite Out in Exit. destruct Exit as [Last Good].
  exact (conj (stopping_last t Last) Good).
Qed.

Theorem any_stop_callable : forall c im s, start stopping source_octets entry_point s ->
  observe_arguments stopping s = Some (Check c im) -> callable c -> Acc (successor stopping) s /\
  forall es t, NativeUnrTarget.path stopping s es t -> Forall NativeUnrTarget.defined es /\
    forall o, observe_exit stopping t = Some o -> (forall u, ~ successor stopping u t) /\ callable_post c es o.
Proof.
  intros c im s Begins Obs Call. destruct (proj1 (proj2 refined) c im s Begins Obs Call) as [Ends Paths].
  split; [exact (stopping_ends s Ends)|].
  intros es t W. destruct (Paths es t (stopping_path s es t W)) as [Def Exit]. split; [exact Def|].
  intros o Out. change (observe_exit H t = Some o) in Out. rewrite Out in Exit. destruct Exit as [Last Good].
  exact (conj (stopping_last t Last) Good).
Qed.

(* A call whose goal or evidence has a gap: if it answers, it refuses. *)
Theorem any_stop_gap : forall c im s, start stopping source_octets entry_point s ->
  observe_arguments stopping s = Some (CheckGap c im) -> open_callable c -> Acc (successor stopping) s /\
  forall es t, NativeUnrTarget.path stopping s es t -> Forall NativeUnrTarget.defined es /\
    forall o, observe_exit stopping t = Some o -> (forall u, ~ successor stopping u t) /\ refuses_gap c (Some o) /\
      match o with Raised _ x => caused (open_machine c) es x | _ => True end.
Proof.
  intros c im s Begins Obs Call. destruct (proj2 (proj2 refined) c im s Begins Obs Call) as [Ends Paths].
  split; [exact (stopping_ends s Ends)|].
  intros es t W. destruct (Paths es t (stopping_path s es t W)) as [Def Exit]. split; [exact Def|].
  intros o Out. change (observe_exit H t = Some o) in Out. rewrite Out in Exit. destruct Exit as (Last & Refuses).
  exact (conj (stopping_last t Last) Refuses).
Qed.
End Stopping.

(* The platform whose stack holds `room` waiting calls. *)
Variable depth_of : configuration H -> nat.
Definition with_room (room : nat) : semantics := stopping (fun _ _ t => depth_of t <= room).

Theorem any_room : forall room f s, f = entry_point \/ f = define_point -> start (with_room room) source_octets f s ->
  forall es t, NativeUnrTarget.path (with_room room) s es t -> observe_exit (with_room room) t = None ->
  (exists u, successor (with_room room) u t) \/ exists e u, transition H t e u /\ room < depth_of u.
Proof.
  intros room f s Public Begins es t W Out. destruct (proj2 (proj1 refined f Public) s Begins) as (i & _ & _ & _ & _ & Paths).
  destruct (Paths es t (stopping_path _ s es t W)) as [_ Exit]. change (observe_exit H t = None) in Out. rewrite Out in Exit.
  destruct Exit as (u & e & Move). destruct (le_lt_dec (depth_of u) room) as [Fits|Over].
  - left. exists u, e. exact (conj Move Fits).
  - right. exists e, u. exact (conj Move Over).
Qed.

Lemma fits : forall f s room, f = entry_point \/ f = define_point -> start H source_octets f s ->
  (forall es u, NativeUnrTarget.path H s es u -> depth_of u <= room) ->
  at_entry (with_room room) f s.
Proof.
  intros f s room Public Begins Bound.
  destruct (proj2 (proj1 refined f Public) s Begins) as (i & Obs & Sy & Rep & Ends & Paths).
  exists i. split; [exact Obs|]. split; [exact Sy|]. split; [exact Rep|]. split; [exact (stopping_ends _ s Ends)|].
  intros es t W. pose proof (stopping_path _ s es t W) as Plain. destruct (Paths es t Plain) as [Def Exit]. split; [exact Def|].
  change (observe_exit (with_room room) t) with (observe_exit H t).
  destruct (observe_exit H t) as [o|]; [exact (conj (stopping_last _ t (proj1 Exit)) (proj2 Exit))|].
  destruct Exit as (u & e & Move). exists u, e. split; [exact Move|].
  exact (Bound _ _ (one_more H s es t e u Plain Move)).
Qed.

(* The start fixes the entire choice stream. The peak is attained on
   that execution and a smaller budget cannot admit a complete run. *)
Hypothesis unique : forall s e u e' v, transition H s e u -> transition H s e' v -> u = v.

Local Lemma highest : forall s es t, NativeUnrTarget.path H s es t -> (forall u, ~ successor H u t) ->
  exists gs x, NativeUnrTarget.path H s gs x /\
    forall fs y, NativeUnrTarget.path H s fs y -> depth_of y <= depth_of x.
Proof.
  intros s es t P. induction P as [s|s u t e es St P IH]; intros Last.
  - exists [],s. split; [constructor|]. intros fs y W. inversion W; subst; [apply Nat.le_refl|].
    exfalso. eapply Last. eexists; eassumption.
  - destruct (IH Last) as (gs & x & Run & Bound).
    assert (Peak : forall fs y, NativeUnrTarget.path H s fs y ->
      depth_of y <= Nat.max (depth_of s) (depth_of x)).
    { intros fs y W. inversion W as [|? v ? a ys Step Rest]; subst; [apply Nat.le_max_l|].
      pose proof (unique _ _ _ _ _ St Step) as Eq. subst v.
      eapply Nat.le_trans; [exact (Bound _ _ Rest)|apply Nat.le_max_r]. }
    destruct (Nat.max_dec (depth_of s) (depth_of x)) as [Eq|Eq]; rewrite Eq in Peak.
    + exists [],s. split; [constructor|exact Peak].
    + exists (e :: gs),x. split; [econstructor; eassumption|exact Peak].
Qed.

Theorem demand : forall f s, f = entry_point \/ f = define_point -> start H source_octets f s ->
  depth_of s = 0 ->
  exists gs x, NativeUnrTarget.path H s gs x /\
    (forall fs y, NativeUnrTarget.path H s fs y -> depth_of y <= depth_of x) /\
    forall room, at_entry (with_room room) f s <-> depth_of x <= room.
Proof.
  intros f s Public Begins Zero.
  destruct (proj2 (proj1 refined f Public) _ Begins) as (i & _ & _ & _ & Done).
  destruct (continuation_exists _ _ _ Done _ _ (Here H s)) as (es & t & o & Path & Exit & _).
  destruct (proj2 Done _ _ Path) as [_ Ends]. rewrite Exit in Ends.
  destruct (highest _ _ _ Path (proj1 Ends)) as (gs & x & Reach & Bound).
  exists gs,x. split; [exact Reach|]. split; [exact Bound|]. intros room. split.
  - intros (j & _ & _ & _ & _ & Safe).
    enough (Follow : forall y fs u, NativeUnrTarget.path H y fs u ->
      forall pre, NativeUnrTarget.path (with_room room) s pre y -> depth_of y <= room -> depth_of u <= room).
    { exact (Follow _ _ _ Reach [] (Here (with_room room) s) ltac:(lia)). }
    intros y fs u W. induction W as [y|y v u e fs Step _ IH]; intros pre Before Fits; [exact Fits|].
    pose proof (proj2 (Safe pre y Before)) as Can.
    change (observe_exit (with_room room) y) with (observe_exit H y) in Can.
    destruct (observe_exit H y) as [out|] eqn:Out.
    + pose proof (proj2 (proj2 Done _ _ (stopping_path _ _ _ _ Before))) as Ended.
      rewrite Out in Ended. exact (False_rect _ (proj1 Ended v (ex_intro _ e Step))).
    + destruct Can as (z & a & Move & Allowed).
      assert (v = z) by exact (unique _ _ _ _ _ Step Move). subst z.
      apply (IH (pre ++ [a])); [|exact Allowed].
      exact (one_more (with_room room) _ _ _ a _ Before (conj Move Allowed)).
  - intros Fits. apply (fits _ _ _ Public Begins).
    intros fs y W. exact (Nat.le_trans _ _ _ (Bound fs y W) Fits).
Qed.
End Host.
End On.

(* Keep the source host interface. *)
Definition stopping := On.stopping source_host.
Definition stopping_path := On.stopping_path source_host.
Definition stopping_ends := On.stopping_ends source_host.
Definition stopping_last := On.stopping_last source_host.
Definition any_stop := On.any_stop source_host kernel_refined.
Definition any_stop_callable := On.any_stop_callable source_host kernel_refined.
Definition any_stop_gap := On.any_stop_gap source_host kernel_refined.
Definition with_room := On.with_room source_host depth_of.
Definition any_room := On.any_room source_host kernel_refined depth_of.
Definition one_more := On.one_more source_host.

Theorem enough_room : forall f s, f = entry_point \/ f = define_point -> start source_host source_octets f s -> exists i,
  observe_arguments source_host s = Some i /\ (exists d, ends_by i d d) /\
  forall near D room, ends_by i near D -> D * S lambdas + turns <= room -> at_entry (with_room room) f s.
Proof.
  intros f s Public Begins.
  destruct (start_nests f s Begins) as (i & Seen & _ & Some_depth & Nests).
  exists i. split; [exact Seen|]. split; [exact Some_depth|]. intros near D room Deep Enough.
  apply (On.fits source_host kernel_refined depth_of _ _ room Public Begins).
  intros es u Path. exact (Nat.le_trans _ _ _ (Nests near D Deep _ _ Path) Enough).
Qed.

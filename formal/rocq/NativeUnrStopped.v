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
  NativeUnrMachine NativeUnrHost NativeUnrScope NativeUnrClosed NativeUnrValid NativeUnrRunWithin NativeUnrHostWithin.
Import ListNotations.
Local Open Scope nat_scope.

Section Stopping.
Variable allows : situation -> event -> situation -> Prop.
Definition stopping : semantics := {|
  configuration := situation; start := start source_host; observe_arguments := observe_arguments source_host;
  transition := fun s e t => transition source_host s e t /\ allows s e t;
  observe_exit := observe_exit source_host |}.

Lemma stopping_path : forall s es t, NativeUnrTarget.path stopping s es t -> NativeUnrTarget.path source_host s es t.
Proof. intros s es t W. induction W as [|s t u e es [Move _] W IH]; [constructor | econstructor; eassumption]. Qed.
Lemma stopping_ends : forall s, Acc (successor source_host) s -> Acc (successor stopping) s.
Proof. intros s A. induction A as [s _ IH]. constructor. intros t (e & Move & _). apply IH. exists e. exact Move. Qed.
Lemma stopping_last : forall t, (forall u, ~ successor source_host u t) -> forall u, ~ successor stopping u t.
Proof. intros t Last u (e & Move & _). exact (Last u (ex_intro _ e Move)). Qed.

Theorem any_stop : forall f s, f = entry_point \/ f = define_point -> start stopping source_octets f s -> exists i,
  observe_arguments stopping s = Some i /\ symbol i = f /\ represented i /\ Acc (successor stopping) s /\
  forall es t, NativeUnrTarget.path stopping s es t -> Forall NativeUnrTarget.defined es /\
    forall o, observe_exit stopping t = Some o -> (forall u, ~ successor stopping u t) /\ post i es o.
Proof.
  intros f s Public Begins. destruct (proj2 (proj1 kernel_refined f Public) s Begins) as (i & Obs & Sy & Rep & Ends & Paths).
  exists i. split; [exact Obs|]. split; [exact Sy|]. split; [exact Rep|]. split; [exact (stopping_ends s Ends)|].
  intros es t W. destruct (Paths es t (stopping_path s es t W)) as [Def Exit]. split; [exact Def|].
  intros o Out. change (observe_exit source_host t = Some o) in Out. rewrite Out in Exit. destruct Exit as [Last Good].
  exact (conj (stopping_last t Last) Good).
Qed.

Theorem any_stop_callable : forall c im s, start stopping source_octets entry_point s ->
  observe_arguments stopping s = Some (Check c im) -> callable c -> Acc (successor stopping) s /\
  forall es t, NativeUnrTarget.path stopping s es t -> Forall NativeUnrTarget.defined es /\
    forall o, observe_exit stopping t = Some o -> (forall u, ~ successor stopping u t) /\ callable_post c es o.
Proof.
  intros c im s Begins Obs Call. destruct (proj1 (proj2 kernel_refined) c im s Begins Obs Call) as [Ends Paths].
  split; [exact (stopping_ends s Ends)|].
  intros es t W. destruct (Paths es t (stopping_path s es t W)) as [Def Exit]. split; [exact Def|].
  intros o Out. change (observe_exit source_host t = Some o) in Out. rewrite Out in Exit. destruct Exit as [Last Good].
  exact (conj (stopping_last t Last) Good).
Qed.

(* A call whose goal or evidence has a gap: if it answers, it refuses. *)
Theorem any_stop_gap : forall c im s, start stopping source_octets entry_point s ->
  observe_arguments stopping s = Some (CheckGap c im) -> open_callable c -> Acc (successor stopping) s /\
  forall es t, NativeUnrTarget.path stopping s es t -> Forall NativeUnrTarget.defined es /\
    forall o, observe_exit stopping t = Some o -> (forall u, ~ successor stopping u t) /\ refuses_gap c (Some o) /\
      match o with Raised _ x => caused (open_machine c) es x | _ => True end.
Proof.
  intros c im s Begins Obs Call. destruct (proj2 (proj2 kernel_refined) c im s Begins Obs Call) as [Ends Paths].
  split; [exact (stopping_ends s Ends)|].
  intros es t W. destruct (Paths es t (stopping_path s es t W)) as [Def Exit]. split; [exact Def|].
  intros o Out. change (observe_exit source_host t = Some o) in Out. rewrite Out in Exit. destruct Exit as (Last & Refuses).
  exact (conj (stopping_last t Last) Refuses).
Qed.
End Stopping.

(* The platform whose stack holds `room` waiting calls. *)
Definition with_room (room : nat) : semantics := stopping (fun _ _ t => depth_of t <= room).

Theorem any_room : forall room f s, f = entry_point \/ f = define_point -> start (with_room room) source_octets f s ->
  forall es t, NativeUnrTarget.path (with_room room) s es t -> observe_exit (with_room room) t = None ->
  (exists u, successor (with_room room) u t) \/ exists e u, transition source_host t e u /\ room < depth_of u.
Proof.
  intros room f s Public Begins es t W Out. destruct (proj2 (proj1 kernel_refined f Public) s Begins) as (i & _ & _ & _ & _ & Paths).
  destruct (Paths es t (stopping_path _ s es t W)) as [_ Exit]. change (observe_exit source_host t = None) in Out. rewrite Out in Exit.
  destruct Exit as (u & e & Move). destruct (le_lt_dec (depth_of u) room) as [Fits|Over].
  - left. exists u, e. exact (conj Move Fits).
  - right. exists e, u. exact (conj Move Over).
Qed.

Lemma one_more : forall s es t e u, NativeUnrTarget.path source_host s es t -> transition source_host t e u ->
  NativeUnrTarget.path source_host s (es ++ [e]) u.
Proof.
  intros s es t e u W. induction W as [s|s t v x es Move W IH]; intros Last; cbn [app];
    [exact (More source_host _ _ _ _ _ Last (Here source_host _)) | exact (More source_host _ _ _ _ _ Move (IH Last))].
Qed.

Theorem enough_room : forall f s, f = entry_point \/ f = define_point -> start source_host source_octets f s -> exists i,
  observe_arguments source_host s = Some i /\ (exists d, ends_by i d d) /\
  forall near D room, ends_by i near D -> D * S lambdas + turns <= room -> at_entry (with_room room) f s.
Proof.
  intros f s Public Begins. destruct (proj2 (proj1 kernel_refined f Public) s Begins) as (i & Obs & Sy & Rep & Ends & Paths).
  destruct (start_nests f s Begins) as (j & Seen & _ & Some_depth & Nests). rewrite Obs in Seen. injection Seen as <-.
  exists i. split; [exact Obs|]. split; [exact Some_depth|]. intros near D room Deep Enough.
  exists i. split; [exact Obs|]. split; [exact Sy|]. split; [exact Rep|]. split; [exact (stopping_ends _ s Ends)|].
  intros es t W. pose proof (stopping_path _ s es t W) as Plain. destruct (Paths es t Plain) as [Def Exit]. split; [exact Def|].
  change (observe_exit (with_room room) t) with (observe_exit source_host t).
  destruct (observe_exit source_host t) as [o|]; [exact (conj (stopping_last _ t (proj1 Exit)) (proj2 Exit))|].
  destruct Exit as (u & e & Move). exists u, e. split; [exact Move|].
  exact (Nat.le_trans _ _ _ (Nests near D Deep _ u (one_more s es t e u Plain Move)) Enough).
Qed.

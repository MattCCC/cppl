(* Frame and interference principles for future resource/lifetime models.
   No new ownership, borrowing, concurrency or pointer calculus is defined.
   The separation/decomposition relation must come from the actual resource
   model; these lemmas preserve only what its contracts establish. *)
From Stdlib Require Import List Bool Arith.
From CppL Require Import RefinementTrace.
Import ListNotations.
Import TraceRefinement.
Module FrameRefinement.
Section Frame.
Context {Whole Part Frame Event : Type}.
Variable whole_step : transition Whole Event.
Variable part_step : transition Part Event.
Variable represents : Whole -> Part -> Frame -> Prop.
Variable inv : Part -> Prop.
Variable stable_frame : Frame -> Prop.

(* This must be proved about the actual whole transition, including aliases,
   exceptional cleanup and allocation. It cannot be obtained from a
   disjointness claim that only inspects one pointer spelling. *)
Definition decomposes := forall w p f ev w',
  represents w p f -> inv p -> stable_frame f -> whole_step w ev w' ->
  exists p', trace part_step p ev p' /\ represents w' p' f /\ inv p'.
Theorem frame_trace : decomposes -> forall w p f ev w',
  represents w p f -> inv p -> stable_frame f -> trace whole_step w ev w' ->
  exists p', trace part_step p ev p' /\ represents w' p' f /\ inv p'.
Proof.
  intros D w p f ev w' R I F T. revert p R I.
  induction T as [w|w u v a b Step Rest IH]; intros p R I.
  - exists p. split; [constructor|auto].
  - destruct (D w p f a u R I F Step) as [q [Q [U J]]].
    destruct (IH q U J) as [r [K [V L]]].
    exists r. split; [eapply trace_append; eauto|auto].
Qed.
Theorem framed_observation_preserved : decomposes ->
  forall (observe : Whole -> Frame -> Prop),
  (forall w p f, represents w p f -> stable_frame f -> observe w f) ->
  forall w p f ev w', represents w p f -> inv p -> stable_frame f ->
    trace whole_step w ev w' -> observe w' f.
Proof.
  intros D O H w p f ev w' R I F T.
  destruct (frame_trace D w p f ev w' R I F T) as [q [_ [Q _]]]. eapply H; eauto.
Qed.
End Frame.

(* Rely/guarantee composition for an interleaving transition system. This is
   an interface for a future concurrency semantics, not an assertion that
   C++ atomics, memory order, scheduling or data races have been modeled. *)
Section Interference.
Context {S E : Type}.
Variable left right : transition S E.
Variable global left_inv right_inv : S -> Prop.
Definition interleaved : transition S E := fun s ev t => left s ev t \/ right s ev t.
Definition jointly_valid s := global s /\ left_inv s /\ right_inv s.
Definition local_guarantee (component : transition S E) (own peer : S -> Prop) :=
  forall s ev t, global s -> own s -> peer s -> component s ev t -> global t /\ own t.
Definition interference_safe (component : transition S E) (own peer : S -> Prop) :=
  forall s ev t, global s -> own s -> peer s -> component s ev t -> peer t.
Theorem joint_step_preserves :
  local_guarantee left left_inv right_inv -> interference_safe left left_inv right_inv ->
  local_guarantee right right_inv left_inv -> interference_safe right right_inv left_inv ->
  forall s ev t, jointly_valid s -> interleaved s ev t -> jointly_valid t.
Proof.
  intros LG LI RG RI s ev t [G [L R]] [A|B].
  - destruct (LG s ev t G L R A) as [GT LT]. repeat split; [exact GT|exact LT|exact (LI s ev t G L R A)].
  - destruct (RG s ev t G R L B) as [GT RT]. repeat split; [exact GT|exact (RI s ev t G R L B)|exact RT].
Qed.
Theorem interleaving_invariant :
  local_guarantee left left_inv right_inv -> interference_safe left left_inv right_inv ->
  local_guarantee right right_inv left_inv -> interference_safe right right_inv left_inv ->
  forall s ev t, jointly_valid s -> trace interleaved s ev t -> jointly_valid t.
Proof.
  intros LG LI RG RI s ev t J T.
  eapply trace_invariant; [eapply joint_step_preserves; eauto|exact T|exact J].
Qed.
End Interference.
End FrameRefinement.

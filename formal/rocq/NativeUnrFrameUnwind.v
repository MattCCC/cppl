(* Bridge the source unwinding invariant to each routed step.
   A destructor can release storage while hidden from the caller. *)
From Stdlib Require Import List Arith ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrPlatforms NativeUnrScope NativeUnrAnswering NativeUnrKernelMembers
  NativeUnrBufferMachine NativeUnrBufferJoin NativeUnrBufferDefinitions NativeUnrBufferSource
  NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTableRouting.
From CppL Require NativeUnrFrameQuiet NativeUnrFrameAddresses NativeUnrFrameRoute NativeUnrFrameHost
  NativeUnrFrameMembers NativeUnrTableSorted NativeUnrCheckUnwind
  NativeUnrTableConstraintRange NativeUnrTableClientCalls.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Module T := NativeUnrTableSorted.
Module Q := NativeUnrTableRouting.
Local Abbreviation project := NativeUnrFrameAddresses.project.
Local Abbreviation cleanup := NativeUnrTableConstraintRange.storage_cleanup.
Local Abbreviation reached := NativeUnrFrameRoute.reached.
Local Abbreviation aligned i := (shadow drawing reply event count (stepping i)
  Q.point event Q.stepP (Q.observes i) Q.clock Q.policy Q.below Q.reflects).
Local Abbreviation source i := (course drawing reply event count (stepping i)).
Local Abbreviation home own h := (NativeUnrBufferMachine.view kernel_anatomy own h).

Local Lemma member : forall j args k K s own,
  cleanup (Running (Invoke j args k) K s) -> join own j args = H.JMember -> j = 88%positive.
Proof.
  intros * Clean Joined. remember (Running (Invoke j args k) K s) as x.
  destruct Clean as [|ex last J t Fail (f & p & [->| ->] & ->)|ex J y Fail Local|]; try discriminate.
  - now injection Heqx as <- _ _ _ _.
  - injection Heqx as <- <- _ _ _. discriminate.
  - destruct y as [c stack st| |[]]; try discriminate.
    injection Heqx as -> _ _.
    destruct (NativeUnrTableClientCalls.helper_entry j args K
      (NativeUnrTableClientCalls.local_invoke _ _ _ _ _ Local)) as [[Unmarked _] _].
    unfold join in Joined. rewrite Unmarked in Joined. discriminate.
Qed.

Definition ordinary (p : B.point) :=
  at_table p = false /\ NativeUnrFrameRoute.local_step p /\
  NativeUnrFrameQuiet.permitted (fst p) (snd (snd p)).

Local Lemma allowed : forall sym s es p i d, start T.sorted_table source_octets sym s ->
  reached s es p -> B.observes i p d -> cleanup (snd d) ->
  (forall c k K t, snd d <> Running (Acquire c k) K t) ->
  NativeUnrFrameQuiet.remaining (fst p) (snd (snd p)) -> ordinary p.
Proof.
  intros sym s es [E [tau p]] i [rho d] Start At (_ & _ & _ & [_ Seen] & _) Clean No Ready.
  cbn [snd] in Clean,Seen,No.
  destruct p as [cmd K own h| | |]; try exact (conj eq_refl (conj eq_refl Ready)).
  inversion Seen; subst d.
  pose proof (NativeUnrTableConstraintRange.cleanup_outside_table _ Clean) as Off.
  split; [exact Off|]. destruct cmd; try exact (conj Off I).
  - exfalso. apply (No _ _ _ _ eq_refl).
  - split; [exact Off|]. intro Joined. pose proof (member _ _ _ _ _ _ Clean Joined) as ->.
    destruct (NativeUnrFrameMembers.calls _ _ _ _ _ _ _ _ _ _ _ Start At) as [_ [_ [_ Run]]].
    destruct (proj2 (proj2 (Run Joined)))
      as (place & t & g & data & xs & cap & gs & u & _ & _ & Free & _ & _ & ns & o & Body & _).
    exists gs,ns,o. exact (conj Body Free).
Qed.

Local Lemma ready_at : forall sym s es y i d, start T.sorted_table source_octets sym s ->
  reached s es (project y) -> Q.observes i y d -> cleanup (snd d) ->
  (forall c k K t, snd d <> Running (Acquire c k) K t) ->
  NativeUnrFrameQuiet.remaining (fst (project y)) (snd (snd (project y))) -> ordinary (project y).
Proof.
  intros sym s es [r [a [|n]]] i d Start At Obs Clean No Ready.
  - exact (allowed _ _ _ _ _ _ Start At (T.observed_client _ _ _ _ Obs) Clean No Ready).
  - destruct Obs as [Obs _]. cbn [snd P.observes] in Obs.
    destruct (snd (A.active a)); try contradiction.
    destruct Obs as [Eq (E & tau & own & h & cmd & K & bits & -> & _)].
    change (ordinary (A.client_point a)). rewrite Eq. exact (conj eq_refl (conj eq_refl I)).
Qed.

Local Lemma advance : forall sym s es y e z,
  start T.sorted_table source_octets sym s -> Q.stepP y = Some (e,z) ->
  NativeUnrFrameHost.linked (snd y) -> reached s es (project y) -> ordinary (project y) ->
  NativeUnrBufferMachine.question e = [] /\
  NativeUnrFrameHost.linked (snd z) /\ reached s (es ++ [e]) (project z) /\
  NativeUnrFrameQuiet.remaining (fst (project z)) (snd (snd (project z))).
Proof.
  intros sym s es [r v] e [t w] Start Step Link At [Off [Here Free]].
  destruct (NativeUnrFrameHost.routed _ _ _ _ _ Step Link) as [Next [[_ Client]|[Bad _]]].
  - destruct (NativeUnrFrameQuiet.progress _ _ _ Free Client) as [No More].
    exact (conj No (conj Next (conj (NativeUnrFrameRoute.next _ _ _ _ _ _ Start At Here Client) More))).
  - change (at_table (A.client_point (fst v)) = false) in Off. congruence.
Qed.

Lemma quiet : forall sym s i pi sigma ex K t G,
  start T.sorted_table source_octets sym s -> checking i -> owed i -> storage_failure ex = true ->
  led i G (sigma,Unwound ex K t) ->
  forall y d fs gs z w, aligned i pi y d fs gs z w -> Q.observes i y d ->
  forall es pre, reached s es (project y) -> NativeUnrFrameHost.linked (snd y) ->
  NativeUnrFrameQuiet.remaining (fst (project y)) (snd (snd (project y))) ->
  source i pi (sigma,Unwound ex K t) pre d ->
  flat_map NativeUnrBufferMachine.question fs = [].
Proof.
  intros sym s i pi sigma ex K t G Start Check Ow Failure Led y d fs gs z w Run.
  induction Run as [y d|y d e v fs gs z w Step [Next Less] Tail IH
    |y d e v d' us fs gs z w Step Ne Course Next Show Said Tail IH];
    intros Obs es pre At Link Remaining Prefix; [reflexivity| |].
  all: pose proof (NativeUnrTableConstraintRange.cleanup_course _ _ _ _ _ Prefix G Ow Led
      (NativeUnrTableConstraintRange.UnwindStorage _ _ _ Failure)) as Clean;
    assert (No : forall c k K' t', snd d <> Running (Acquire c k) K' t') by
      (destruct d as [rho p]; cbn [snd]; intros c k K' t' ->;
       exact (NativeUnrCheckUnwind.no_later_acquire _ _ _ _ _ _ _ _ _ _ _ _ _ Check Ow Failure Led Prefix));
    pose proof (ready_at _ _ _ y _ _ Start At Obs Clean No Remaining) as Allowed;
    destruct (advance _ _ _ _ _ _ Start Step Link At Allowed) as [Free [Later [Moved More]]];
    cbn [flat_map]; rewrite Free.
  - exact (IH Next _ _ Moved Later More Prefix).
  - exact (IH Next _ _ Moved Later More (course_app _ _ _ _ _ _ _ _ _ _ _ Prefix Course)).
Qed.

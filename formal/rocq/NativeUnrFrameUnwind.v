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
  NativeUnrTableConstraintRange NativeUnrTableClientCalls NativeUnrFrameExceptions
  NativeUnrBufferEvidence NativeUnrIntegratedExecution.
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

Definition silent i n ds :=
  NativeUnrFrameExceptions.enough (environment i) n ds /\ ~ checking i.
Definition harmless i (q : nat * nat * list need) :=
  snd (fst q) = 0 /\ silent i (fst (fst q)) (snd q).

Definition ordinary i (p : B.point) :=
  at_table p = false /\
    match snd (snd p) with
    | H.PRunning (Acquire ds _) _ _ h => silent i (next (client h)) ds
    | x => NativeUnrFrameQuiet.permitted (fst p) x
    end.

Local Lemma allowed : forall sym s es p i d, start T.sorted_table source_octets sym s ->
  reached s es p -> B.observes i p d -> cleanup (snd d) ->
  (forall c k K t, snd d = Running (Acquire c k) K t -> silent i (next t) c) ->
  NativeUnrFrameQuiet.remaining (fst p) (snd (snd p)) -> ordinary i p.
Proof.
  intros sym s es [E [tau p]] i [rho d] Start At (_ & _ & _ & [_ Seen] & _) Clean No Ready.
  cbn [snd] in Clean,Seen,No.
  destruct p as [cmd K own h| | |]; try exact (conj eq_refl Ready).
  inversion Seen; subst d.
  pose proof (NativeUnrTableConstraintRange.cleanup_outside_table _ Clean) as Off.
  split; [exact Off|]. destruct cmd; try exact I.
  - exact (No _ _ _ _ eq_refl).
  - intro Joined. pose proof (member _ _ _ _ _ _ Clean Joined) as ->.
    destruct (NativeUnrFrameMembers.calls _ _ _ _ _ _ _ _ _ _ _ Start At) as [_ [_ [_ Run]]].
    destruct (proj2 (proj2 (Run Joined)))
      as (place & t & g & data & xs & cap & gs & u & _ & _ & Free & _ & _ & ns & o & Body & _).
    exists gs,ns,o. exact (conj Body Free).
Qed.

Local Lemma ready_at : forall sym s es y i d, start T.sorted_table source_octets sym s ->
  reached s es (project y) -> Q.observes i y d -> cleanup (snd d) ->
  (forall c k K t, snd d = Running (Acquire c k) K t -> silent i (next t) c) ->
  NativeUnrFrameQuiet.remaining (fst (project y)) (snd (snd (project y))) -> ordinary i (project y).
Proof.
  intros sym s es [r [a [|n]]] i d Start At Obs Clean No Ready.
  - exact (allowed _ _ _ _ _ _ Start At (T.observed_client _ _ _ _ Obs) Clean No Ready).
  - destruct Obs as [Obs _]. cbn [snd P.observes] in Obs.
    destruct (snd (A.active a)); try contradiction.
    destruct Obs as [Eq (E & tau & own & h & cmd & K & bits & -> & _)].
    change (ordinary i (A.client_point a)). rewrite Eq. exact (conj eq_refl I).
Qed.

Local Abbreviation path s es y := (NativeUnrTarget.path T.sorted_table s es (Within Q.point y)).
Local Lemma advance : forall sym s es y e z i,
  start T.sorted_table source_octets sym s -> Q.stepP y = Some (e,z) ->
  path s es y -> ordinary i (project y) ->
  Forall (harmless i) (NativeUnrBufferMachine.question e) /\ path s (es ++ [e]) z /\
  NativeUnrFrameQuiet.remaining (fst (project z)) (snd (snd (project z))).
Proof.
  intros sym s es [r v] e [t w] i Start Step Path [Off Free].
  pose proof (proj1 (proj1 (NativeUnrFrameHost.prefix _ _ _ _ _ Start Path))) as Link.
  destruct (NativeUnrFrameHost.routed _ _ _ _ _ Step Link) as [Next [[_ Client]|[Bad _]]].
  2: { change (at_table (A.client_point (fst v)) = false) in Off. congruence. }
  assert (Go : path s (es ++ [e]) (t,w)).
  { apply (proj2 (T.same_table_paths _ _ Start _ _)).
    refine (NativeUnrIntegratedExecution.through Q.host _ _ _ _ _
      (proj1 (T.same_table_paths _ _ Start _ _) Path) _).
    econstructor; [exists (t,w); exact (conj Step eq_refl)|constructor]. }
  change (B.stepP (project (r,v)) = Some (e,project (t,w))) in Client.
  destruct (project (r,v)) as [E [tau p]].
  destruct p as [cmd K own h| | |]; [destruct cmd| | |].
  all: try solve [destruct (NativeUnrFrameQuiet.progress _ _ _ Free Client) as [No More];
    rewrite No; exact (conj (Forall_nil _) (conj Go More))].
  unfold B.stepP,B.advance,H.ppace in Client.
  cbn [fst snd H.pstep H.pperform] in Client.
  destruct (serve E (next (client h)) 0 ds); injection Client as <- Eq; rewrite <- Eq.
  all: split; [apply Forall_cons; [split; [reflexivity|exact Free]|apply Forall_nil]|exact (conj Go I)].
Qed.

Lemma quiet : forall sym s i pi sigma ex K t G,
  start T.sorted_table source_octets sym s -> ready i -> owed i -> storage_failure ex = true ->
  led i G (sigma,Unwound ex K t) ->
  forall y d fs gs z w, aligned i pi y d fs gs z w -> Q.observes i y d ->
  forall es pre, path s es y ->
  NativeUnrFrameQuiet.remaining (fst (project y)) (snd (snd (project y))) ->
  source i pi (sigma,Unwound ex K t) pre d ->
  Forall (harmless i) (flat_map NativeUnrBufferMachine.question fs).
Proof.
  intros sym s i pi sigma ex K t G Start Ready Ow Failure Led y d fs gs z w Run.
  induction Run as [y d|y d e v fs gs z w Step [Next Less] Tail IH
    |y d e v d' us fs gs z w Step Ne Course Next Show Said Tail IH];
    intros Obs es pre Path Remaining Prefix; [constructor| |].
  all: pose proof (NativeUnrTableConstraintRange.cleanup_course _ _ _ _ _ Prefix G Ow Led
      (NativeUnrTableConstraintRange.UnwindStorage _ _ _ Failure)) as Clean;
    assert (No : forall c k K' t', snd d = Running (Acquire c k) K' t' -> silent i (next t') c).
  1,3: destruct d as [rho p]; cbn [snd]; intros c k K' t' ->;
    split; [destruct (NativeUnrBufferEvidence.course_led _ _ _ _ _ Prefix _ Led) as [J End];
      refine (NativeUnrFrameExceptions.no_demand _ _ _ _ _ _ _ ex Ow Ready End _);
      exact (NativeUnrFrameExceptions.carried _ _ _ _ _ Prefix _ _ Ow Ready Led Failure (or_introl eq_refl))
    |intro Check; exact (NativeUnrCheckUnwind.no_later_acquire _ _ _ _ _ _ _ _ _ _ _ _ _ Check Ow Failure Led Prefix)].
  all: assert (At : reached s es (project y)) by (destruct y; do 2 eexists; exact (conj Path eq_refl));
    pose proof (ready_at _ _ _ y _ _ Start At Obs Clean No Remaining) as Allowed;
    destruct (advance _ _ _ _ _ _ _ Start Step Path Allowed) as [Free [Moved More]];
    cbn [flat_map]; apply Forall_app; split; [exact Free|].
  - exact (IH Next _ _ Moved More Prefix).
  - exact (IH Next _ _ Moved More (course_app _ _ _ _ _ _ _ _ _ _ _ Prefix Course)).
Qed.

(* After a storage exception the original source label and physical
   path agree through cleanup and the caller sees that same exception. *)
From Stdlib Require Import List Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrPlatforms NativeUnrScope NativeUnrAnswering NativeUnrKernelMembers
  NativeUnrBufferMachine NativeUnrBufferSource NativeUnrBufferJoin NativeUnrBufferDefinitions
  NativeUnrBufferReview NativeUnrBufferStack NativeUnrBufferClosures NativeUnrBufferHandlers
  NativeUnrTablePickedHost NativeUnrTableRouting.
From CppL Require NativeUnrHostWithin NativeUnrFrameExceptions NativeUnrFrameAddresses NativeUnrFrameAcquire
  NativeUnrFrameUnwind
  NativeUnrBufferUnwind NativeUnrCheckUnwind NativeUnrBufferEvidence
  NativeUnrTableSorted.
Import ListNotations.
Local Open Scope list_scope.

Module T := NativeUnrTableSorted.
Module Q := NativeUnrTableRouting.
Local Abbreviation project := NativeUnrFrameAddresses.project.
Local Abbreviation running i init pi := (Calling Q.point i init pi).
Local Abbreviation walks := (walk Q.point event Q.stepP).
Local Abbreviation path s es y := (NativeUnrTarget.path T.sorted_table s es (Within Q.point y)).
Local Abbreviation home own h := (NativeUnrBufferMachine.view kernel_anatomy own h).
Local Abbreviation source i := (course drawing reply event count (stepping i)).

Definition returned i ex (o : outcome state rv) :=
  exists t, o = Raised t ex /\ memory t = memory (store_at i).

Local Lemma caller : forall i y d E tau ex K own h, Q.observes i y d ->
  project y = (E,(tau,H.PUnwound ex K own h)) ->
  d = (tau,Unwound ex K (home own h)) /\ exists G, led i G d.
Proof.
  intros i [r [a [|n]]] [rho c] E tau ex K own h Obs Eq;
    change (A.client_point a = (E,(tau,H.PUnwound ex K own h))) in Eq.
  - pose proof (T.observed_client _ _ _ _ Obs) as Base. rewrite Eq in Base.
    destruct Base as (_ & _ & _ & [Time Seen] & g & Led & _).
    split; [|now exists g]. cbn [fst snd] in Time,Seen. subst rho.
    inversion Seen. reflexivity.
  - destruct Obs as [Obs _]. cbn [snd P.observes] in Obs.
    destruct (snd (A.active a)); try contradiction.
    destruct Obs as [Same (F & t & held & u & cmd & J & bits & -> & _)].
    rewrite Eq in Same. discriminate.
Qed.

Definition cleanup i ex K own h fs z :=
  Forall NativeUnrCheckUnwind.can_unwind K /\
  NativeUnrBufferUnwind.restored i K (home own h) /\
  flat_map NativeUnrBufferMachine.question fs = [] /\
  forall o, Q.exitP z = Some o -> returned i ex o.

Definition propagated i ex K own h fs z :=
  Forall NativeUnrCheckUnwind.can_unwind K /\
  Forall (NativeUnrFrameUnwind.harmless i) (flat_map NativeUnrBufferMachine.question fs) /\
  (forall o, Q.exitP z = Some o -> exists t, o = Raised t ex) /\
  (checking i -> cleanup i ex K own h fs z).

Theorem propagates : forall sym i init pi es y E tau ex K own h,
  start T.sorted_table source_octets sym (running i init pi) ->
  path (running i init pi) es y -> project y = (E,(tau,H.PUnwound ex K own h)) ->
  storage_failure ex = true -> forall fs z, walks y fs z -> propagated i ex K own h fs z.
Proof.
  intros sym i init pi es [r v] E tau ex K own h Start Path Eq Fail fs z Tail.
  destruct (T.table_prefix _ _ _ _ Start (proj1 (T.same_table_paths _ _ Start _ _) Path))
    as (a & seed & policy & rest & d & First & _ & _ & Ow & Made & [_ Match] & Walk & _).
  injection First as <- <- <-.
  assert (Both : walks (Q.initial i init) (rest ++ fs) z).
  { clear - Walk Tail. induction Walk; cbn [app]; [exact Tail|econstructor; eauto]. }
  destruct (Match _ _ Both) as (gs & w & End & _ & Trace).
  assert (Begin : Q.observes i (Q.initial i init) (begun i init)).
  { destruct (Match _ _ (Stay _ _ _ _)) as (_ & x & Seen & _).
    destruct (T.observed_client _ _ _ _ Seen) as (_ & _ & Fit & _).
    split; [apply P.first; assumption|intros Bad; discriminate]. }
  destruct (NativeUnrFrameAcquire.suffix _ _ _ Walk _ _ _ _ _ _ _ Begin Trace)
    as (u & qs & Obs & Rest).
  destruct (caller _ _ _ _ _ _ _ _ _ Obs Eq) as [-> [G Led]].
  pose proof (NativeUnrHostWithin.owed_history _ Ow Made) as Ready.
  pose proof (NativeUnrFrameExceptions.single _ _ _ _ _ _ Ow Ready Led Fail) as Can.
  assert (Free : Forall (NativeUnrFrameUnwind.harmless i) (flat_map NativeUnrBufferMachine.question fs)).
  { refine (NativeUnrFrameUnwind.quiet _ _ _ _ _ _ _ _ _ Start Ready Ow Fail Led
      _ _ _ _ _ _ Rest Obs es [] Path _ _).
    - rewrite Eq. exact I.
    - constructor. }
  pose proof (shadow_course _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rest) as Run.
  pose proof (NativeUnrFrameExceptions.carried _ _ _ _ _ Run _ _ Ow Ready Led Fail
    (or_introl eq_refl)) as Due.
  destruct (NativeUnrBufferEvidence.course_led _ _ _ _ _ Run _ Led) as [g Final].
  assert (Same : forall o, Q.exitP z = Some o -> exists t, o = Raised t ex).
  { intros o Exit. pose proof (P.exits _ _ _ _ (proj1 End) Exit) as Last.
    rewrite Last in Due. destruct o as [|t e| |]; try contradiction. exists t. now rewrite (Due : e = ex). }
  refine (conj Can (conj Free (conj Same _))). intro Check.
  pose proof (NativeUnrFrameExceptions.stack _ _ _ _ _ _ Ow Led) as Stack.
  split; [exact Can|]. split.
  - exact (NativeUnrBufferUnwind.unwind_restore _ _ Stack _ _ _ _ Check Ow Fail Led).
  - split.
    + destruct (flat_map NativeUnrBufferMachine.question fs) as [|q restq]; [reflexivity|].
      exact (False_rect _ (proj2 (proj2 (Forall_inv Free)) Check)).
    + intros o Exit. pose proof (P.exits _ _ _ _ (proj1 End) Exit) as Last.
      destruct (Same _ Exit) as (t & ->). exists t. split; [reflexivity|].
      destruct w as [rho c]. cbn [snd] in Last. subst c.
      exact (NativeUnrBufferUnwind.checking_raised _ _ _ _ _ Check Ow Final).
Qed.

Theorem unwinding : forall sym i init pi es y E tau ex K own h,
  start T.sorted_table source_octets sym (running i init pi) ->
  path (running i init pi) es y -> project y = (E,(tau,H.PUnwound ex K own h)) ->
  checking i -> storage_failure ex = true -> forall fs z, walks y fs z -> cleanup i ex K own h fs z.
Proof.
  intros * Start Run Eq Check Fail fs z Tail.
  exact (proj2 (proj2 (proj2
    (propagates _ _ _ _ _ _ _ _ _ _ _ _ Start Run Eq Fail _ _ Tail))) Check).
Qed.

Definition failures i init pi :=
  forall es y E tau ex K own h, path (running i init pi) es y ->
    project y = (E,(tau,H.PUnwound ex K own h)) -> storage_failure ex = true ->
    forall fs z, walks y fs z -> propagated i ex K own h fs z.

Lemma all_failures : forall sym i init pi, start T.sorted_table source_octets sym (running i init pi) ->
  failures i init pi.
Proof.
  intros sym i init pi Start es y E tau ex K own h Run Eq.
  exact (propagates _ _ _ _ _ _ _ _ _ _ _ _ Start Run Eq).
Qed.

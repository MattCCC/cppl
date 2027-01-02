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
From CppL Require NativeUnrFrameAddresses NativeUnrFrameAcquire NativeUnrFrameHost NativeUnrFrameUnwind
  NativeUnrBufferUnwind NativeUnrCheckUnwind NativeUnrCalls NativeUnrBufferEvidence
  NativeUnrTableSorted NativeUnrTablePathReturn.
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

Local Lemma stack : forall i G tau ex K t, owed i ->
  led i G (tau,Unwound ex K t) -> Forall handler_or_cleanup K.
Proof.
  intros * Ow Run.
  destruct (@frames_from with_exits with_closures i Ow (include_all _ _) (@entry_reviewed with_exits)
    G _ Run) as [g [Stack _]].
  clear - Stack. induction K as [|f K IH]; [constructor|].
  constructor; [exact (saved_exit _ _ (proj1 Stack))|exact (IH (proj2 Stack))].
Qed.

Definition returned i ex (o : outcome state rv) :=
  exists t, o = Raised t ex /\ memory t = memory (store_at i).

Local Lemma finish : forall i pi G tau ex K t, checking i -> owed i -> storage_failure ex = true ->
  led i G (tau,Unwound ex K t) -> Forall handler_or_cleanup K ->
  Forall NativeUnrCheckUnwind.can_unwind K /\
  forall fs rho o, source i pi (tau,Unwound ex K t) fs (rho,Stopped o) -> returned i ex o.
Proof.
  intros * Check Ow Fail Run Pass.
  destruct (NativeUnrCheckUnwind.storage_quiet _ _ Pass _ _ _ _ Check Ow Fail Run
    (replying (environment i) pi)) as (Clear & v & Quiet).
  split; [exact Clear|].
  rewrite NativeUnrCalls.same_entered, NativeUnrCalls.same_opened in Quiet.
  destruct (leads_course i pi _ _ _ Quiet tau) as (es & last & Whole & _).
  destruct (NativeUnrBufferEvidence.course_led _ _ _ _ _ Whole _ Run) as [g End].
  intros fs rho o Prefix. exists v. split.
  - destruct (NativeUnrTablePathReturn.common_prefix _ _ _ _ _ Whole _ _ Prefix)
      as [(suffix & _ & Tail)|(suffix & _ & Tail)];
      (inversion Tail as [|? ? ? ? ? Bad]; [reflexivity|discriminate Bad]).
  - exact (NativeUnrBufferUnwind.checking_raised _ _ _ _ _ Check Ow End).
Qed.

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

Theorem unwinding : forall sym i init pi es y E tau ex K own h,
  start T.sorted_table source_octets sym (running i init pi) ->
  path (running i init pi) es y -> project y = (E,(tau,H.PUnwound ex K own h)) ->
  checking i -> storage_failure ex = true -> forall fs z, walks y fs z -> cleanup i ex K own h fs z.
Proof.
  intros sym i init pi es [r v] E tau ex K own h Start Path Eq Check Fail fs z Tail.
  destruct (T.table_prefix _ _ _ _ Start (proj1 (T.same_table_paths _ _ Start _ _) Path))
    as (a & seed & policy & rest & d & First & _ & _ & Ow & _ & [_ Match] & Walk & _).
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
  pose proof (stack _ _ _ _ _ _ Ow Led) as Stack.
  destruct (finish i pi _ _ _ _ _ Check Ow Fail Led Stack) as [Can Done].
  split; [exact Can|]. split.
  - exact (NativeUnrBufferUnwind.unwind_restore _ _ Stack _ _ _ _ Check Ow Fail Led).
  - split.
    + destruct (NativeUnrFrameHost.prefix _ _ _ _ _ Start Path) as [[Link _] _].
      refine (NativeUnrFrameUnwind.quiet _ _ _ _ _ _ _ _ _ Start Check Ow Fail Led
        _ _ _ _ _ _ Rest Obs es [] _ Link _ _).
      * exists r,v. exact (conj Path eq_refl).
      * rewrite Eq. exact I.
      * constructor.
    + intros o Exit. pose proof (shadow_course _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rest) as Run.
      pose proof (P.exits _ _ _ _ (proj1 End) Exit) as Last.
      destruct w as [rho c]. cbn [snd] in Last. subst c. exact (Done _ _ _ Run).
Qed.

Definition failures i init pi :=
  forall es y E tau ex K own h, path (running i init pi) es y ->
    project y = (E,(tau,H.PUnwound ex K own h)) -> checking i -> storage_failure ex = true ->
    forall fs z, walks y fs z -> cleanup i ex K own h fs z.

Lemma all_failures : forall sym i init pi, start T.sorted_table source_octets sym (running i init pi) ->
  failures i init pi.
Proof.
  intros sym i init pi Start es y E tau ex K own h Run Eq.
  exact (unwinding _ _ _ _ _ _ _ _ _ _ _ _ Start Run Eq).
Qed.

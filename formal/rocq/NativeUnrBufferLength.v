(* Bounds at the actual calls of the FrameBuffer host. The request
   uses the count read by the member, not the width of the source field. *)
From Stdlib Require Import List ZArith Bool Arith Lia Wellfounded.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelArgumentOwners NativeKernelPublicStack NativeKernelOpenCaller NativeKernelSourceDispatch
  NativeSourceOctets NativeUnrTarget
  NativeUnrMachine NativeUnrAdaptive NativeUnrPlatforms NativeUnrHost NativeUnrEveryPlatform
  NativeUnrScope NativeUnrAnswering NativeUnrBufferMachine NativeUnrBufferSource
  NativeUnrBufferHost NativeUnrBufferJoin NativeUnrKernelMembers NativeUnrBufferReply.
From CppL Require NativeCxxLogic NativeKernelReachedTokens NativeUnrOpaque NativeUnrBufferBound.
From CppL Require Import NativeUnrBufferTags.
From CppL Require Import NativeUnrBufferSteps NativeUnrBufferIndex NativeUnrBufferBuild
  NativeUnrBufferEnd NativeUnrBufferReserve NativeUnrBufferPush NativeUnrBufferClosures
  NativeUnrBufferClosed NativeUnrBufferEndpoint.
From CppL Require Import NativeUnrBufferSize NativeUnrBufferSimple NativeUnrBufferClient
  NativeUnrBufferAgreement NativeUnrBufferLogic NativeUnrBufferContracts.
From CppL Require Import NativeUnrBufferExecution NativeUnrBufferCalls
  NativeUnrBufferDefinitions NativeUnrBufferGrants NativeUnrBufferActive.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation F := kernel_anatomy.

Lemma observed_invoke : forall i d E tau j args k K own h,
  observes i (E,(tau,PRunning (Invoke j args k) K own h)) d ->
  owed i /\ fit (environment i) /\
  E = allocator (environment i) /\ tidy E own h /\
  exists G, accounts own G /\ led i G (tau,Running (Invoke j args k) K (view F own h)).
Proof.
  intros i [rho x] E tau j args k K own h (Here & Owe & Fit & [Time Seen] & G & Le & A & _).
  split;[exact Owe|]. split;[exact Fit|].
  cbn [fst snd] in Time, Seen, Here. subst rho E.
  inversion Seen as [c stack holds st T| | |]; subst.
  split; [reflexivity|]. split; [exact T|]. exists G. exact (conj A Le).
Qed.

Lemma client_observed : forall i sigma es y,
  owed i -> fit (environment i) -> made_plainly point stepP exitP initial fit (context_given i) ->
  walk point event stepP (initial i sigma) es y -> exists d, observes i y d.
Proof.
  intros * O Fit Made Run.
  destruct (buffer_starts i sigma O Fit Made) as (pi & checker & i' & sigma' & pi' & _ & _ & _ & _ & _ & [_ All] & Eq).
  injection Eq as <- <- <-.
  destruct (All _ _ Run) as (gs & draw & View & _). now exists draw.
Qed.

Lemma client_invoke : forall i sigma es E tau j args k K own h,
  owed i -> fit (environment i) -> made_plainly point stepP exitP initial fit (context_given i) ->
  walk point event stepP (initial i sigma) es (E,(tau,PRunning (Invoke j args k) K own h)) ->
  E = allocator (environment i) /\ tidy E own h /\
  exists G, accounts own G /\ led i G (tau,Running (Invoke j args k) K (view F own h)).
Proof.
  intros i sigma es E tau j args k K own h O Fit Made Run.
  destruct (client_observed _ _ _ _ O Fit Made Run) as [draw View].
  exact (proj2 (proj2 (observed_invoke _ _ _ _ _ _ _ _ _ _ View))).
Qed.

Theorem reserve_bound_at : forall i draw E tau p n k K own h,
  observes i (E,(tau,PRunning (Invoke 95 [RLoc p;n] k) K own h)) draw ->
  join own 95 [RLoc p;n] = JMember ->
  exists t g data xs cap, buffer_at E t (root p) g data xs cap h /\
    (Z.of_nat (count_at own h n) <= max_size E t)%Z.
Proof.
  intros i draw E tau p n k K own h View J.
  destruct (observed_invoke _ _ _ _ _ _ _ _ _ _ View) as (O & Fit & -> & T & G & A & Le).
  assert (W : whole own p = true).
  { unfold join in J. rewrite reserve_marked in J. cbn [reserve_mark Marks.mark_role] in J.
    destruct (whole own p); [reflexivity|discriminate J]. }
  pose proof (object_held own G p (fun a X => proj1 (A a X)) W) as Obj.
  destruct (split_call i) as [Def|Check].
  { destruct Obj as [_ Held]. rewrite (definition_objects _ _ _ O Def Le) in Held. contradiction. }
  destruct (checking_reserve _ _ _ _ _ _ _ _ Check O Le) as (t & xs & l & z & Vec & Read & Ask).
  destruct (held_cell _ _ _ _ T W) as [Missing|(u & g & data & ys & cap & B & Get)].
  { rewrite Vec in Missing. discriminate. }
  rewrite Vec in Get. injection Get as <- <-.
  exists t, g, data, xs, cap. split; [exact B|].
  pose proof (active_suffices (stays_space buffer_stays) _ _ _ _ _ _ _ _ _ _ _ O Fit Le Obj Vec Ask) as Room.
  rewrite (count_read _ _ _ _ _ _ T (Read 0)). unfold count_of.
  pose proof (proj1 (convert_word z)) as Lo. rewrite Z2Nat.id by exact Lo.
  exact (roomy_within _ _ _ Fit Lo Room).
Qed.

Theorem reserve_in_bounds : forall i sigma es E tau p n k K own h,
  owed i -> fit (environment i) -> made_plainly point stepP exitP initial fit (context_given i) ->
  walk point event stepP (initial i sigma) es (E,(tau,PRunning (Invoke 95 [RLoc p;n] k) K own h)) ->
  join own 95 [RLoc p;n] = JMember ->
  exists t g data xs cap, buffer_at E t (root p) g data xs cap h /\
    (Z.of_nat (count_at own h n) <= max_size E t)%Z.
Proof.
  intros i sigma es E tau p n k K own h O Fit Made Run J.
  destruct (client_observed _ _ _ _ O Fit Made Run) as [draw View].
  eapply reserve_bound_at; eassumption.
Qed.

Theorem append_bound_at : forall i draw E tau j p arg d k K own h,
  observes i (E,(tau,PRunning (Invoke j [RLoc p;arg] k) K own h)) draw ->
  join own j [RLoc p;arg] = JMember -> push j arg d ->
  exists t g data xs cap, buffer_at E t (root p) g data xs cap h /\
    (Z.of_nat (S (List.length xs)) <= max_size E t)%Z.
Proof.
  intros i draw E tau j p arg d k K own h View J D.
  destruct (observed_invoke _ _ _ _ _ _ _ _ _ _ View) as (O & Fit & -> & T & G & A & Le).
  destruct (push_marked j arg d D) as [Mk [_ Plain]].
  assert (W : whole own p = true).
  { unfold join in J. rewrite Mk in J. cbn [push_mark Marks.mark_role] in J.
    destruct (whole own p); [reflexivity|discriminate J]. }
  destruct (held_cell _ _ _ _ T W) as [Missing|(t & g & data & xs & cap & B & Get)].
  - destruct (object_held own G p (fun a X => proj1 (A a X)) W) as [_ Held].
    destruct (split_call i) as [Def|Check].
    { rewrite (definition_objects _ _ _ O Def Le) in Held. contradiction. }
    exact (False_rect _ (checked_method _ _ _ _ _ _ _ _ _ Check O Le Plain
      (push_missing _ (reply_at (environment i)) _ _ _ _ _ D Missing))).
  - exists t, g, data, xs, cap. split; [exact B|].
    pose proof (proj1 (andb_prop _ _ W)) as Own.
    destruct (kept_push_fits _ _ _ _ _ _ _ _ _ (proj1 T) Own B) as [Spare|Within]; [|exact Within].
    destruct (kept_within _ _ _ _ _ _ _ _ _ (proj1 T) Own B); lia.
Qed.

Theorem append_in_bounds : forall i sigma es E tau j p arg d k K own h,
  owed i -> fit (environment i) -> made_plainly point stepP exitP initial fit (context_given i) ->
  walk point event stepP (initial i sigma) es (E,(tau,PRunning (Invoke j [RLoc p;arg] k) K own h)) ->
  join own j [RLoc p;arg] = JMember -> push j arg d ->
  exists t g data xs cap, buffer_at E t (root p) g data xs cap h /\
    (Z.of_nat (S (List.length xs)) <= max_size E t)%Z.
Proof.
  intros i sigma es E tau j p arg d k K own h O Fit Made Run J D.
  destruct (client_observed _ _ _ _ O Fit Made Run) as [draw View].
  eapply append_bound_at; eassumption.
Qed.

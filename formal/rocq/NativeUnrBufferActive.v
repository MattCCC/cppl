(* The object ledger is historical. A successful access is necessarily
   to a still active automatic, even while the machine is unwinding. *)
From Stdlib Require Import List String Bool ZArith Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeKernelEncoding NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrMarks NativeUnrHost
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrAdaptive NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrBufferAgreement NativeUnrBufferStack
  NativeUnrBufferInput NativeUnrBufferClosures NativeUnrBufferGrants NativeUnrBufferProtection
  NativeUnrBufferDefinitions NativeUnrBufferReserve NativeUnrBufferIndex NativeUnrBufferCalls NativeUnrBufferEvidence.
From CppL Require NativeUnrRun NativeUnrLibrary.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).

Definition active_names base x :=
  match x with
  | Running _ K s | Unwound _ K s => map fst (memory s) = automatics K ++ base
  | Stopped _ => True
  end.

Lemma assign_names : forall b M p v N, assign b M p v = Some N -> map fst N = map fst M.
Proof.
  intros b M p v N W. unfold assign in W.
  destruct (lookup _ M); [|discriminate]. destruct (current _ _); [|discriminate].
  destruct (path_set _ _ _); [|discriminate]. injection W as <-. apply keys_update.
Qed.

Lemma release_names : forall a s t names, release a s = Some t ->
  map fst (memory s) = a :: names -> map fst (memory t) = names.
Proof.
  intros a [M n] t names R Eq. unfold release in R. cbn [memory] in R, Eq.
  destruct M as [|[b cl] M]; [discriminate|]. destruct (Nat.eqb a b); [|discriminate].
  injection R as <-. injection Eq as _ Eq. exact Eq.
Qed.

Lemma names_step : forall E pick base x ev y, framed x -> active_names base x ->
  NativeUnrMachine.step E enter open pick x = Some (ev,y) -> active_names base y.
Proof.
  intros E pick base [c K s|ex K s|o] ev y Frames A Step;
    cbn [NativeUnrMachine.step] in Step; [| |discriminate]; cbn [active_names] in A.
  - destruct c; cbn [perform] in Step;
      repeat match type of Step with context [match ?v with _ => _ end] => destruct v eqn:? end;
      unfold wrong in Step; injection Step as _ <-; cbn [active_names automatics tick born memory map fst];
      try exact I; try exact A; try solve [eapply release_names; eassumption].
    + rewrite <- A. eapply assign_names; eassumption.
    + now rewrite A.
    + destruct f; try exact A. destruct Frames as (G & _ & fresh & [No _] & _). contradiction.
  - unfold unwind in Step.
    repeat match type of Step with context [match ?v with _ => _ end] => destruct v eqn:? end;
      unfold wrong in Step; injection Step as _ <-; cbn [active_names automatics]; try exact I; try exact A;
      eapply release_names; eassumption.
Qed.

Theorem prefix_names : forall i G d, owed i -> led i G d ->
  active_names (map fst (memory (store_at i))) (snd d).
Proof.
  intros i G d Ow Run. induction Run as [sigma|G d a e y Run IH Step]; [reflexivity|].
  unfold stepping, pace in Step.
  destruct (NativeUnrMachine.step _ _ _ _ _) as [[ev x]|] eqn:One; [|discriminate].
  injection Step as <- <-. exact (names_step _ _ _ _ _ _ (frames_along _ _ _ Ow Run) IH One).
Qed.

Lemma checking_fault : forall i G sigma c K s op, checking i -> owed i ->
  led i G (sigma, Running c K s) ->
  perform (replying (environment i) (fun _ => reply_at (environment i) 0)) enter open
    (sigma 0) c K s <> wrong op.
Proof.
  intros i G sigma c K s op Check Ow Run Bad.
  assert (Step : stepping i (reply_at (environment i) 0) (sigma, Running c K s) =
      Some (Fault op,(rest_of (Running c K s) sigma, Stopped Undefined))).
  { unfold stepping, pace. cbn [fst snd NativeUnrMachine.step]. rewrite Bad. reflexivity. }
  exact (checking_safe _ _ _ Check Ow (LedNext i _ _ _ _ _ Run Step) (or_introl eq_refl)).
Qed.

(* The exceptional alternative of the grant invariant is impossible
   on a check. Follow only the finite sequence of reads of blocked. *)
Lemma checking_unblocked : forall i G sigma c K s, checking i -> owed i ->
  led i G (sigma, Running c K s) -> ~ blocked s c.
Proof.
  intros i G sigma c. revert G sigma.
  induction c; intros G sigma K s Check Ow Run Block; try contradiction.
  - pose proof (checking_fault _ _ _ _ _ _ Access Check Ow Run) as No.
    cbn [perform] in No. destruct (fetch (memory s) p) as [v|] eqn:Read; [|exact (No eq_refl)].
    destruct Block as [Missing|Next]; [rewrite Read in Missing; discriminate|].
    assert (Step : stepping i (reply_at (environment i) 0) (sigma, Running (Load p k) K s) =
        Some (Action Access,(sigma,Running (k v) K s))).
    { unfold stepping, pace. cbn [fst snd NativeUnrMachine.step perform]. rewrite Read.
      destruct v; first [reflexivity|contradiction No; reflexivity]. }
    exact (H v _ _ _ _ Check Ow (LedNext i _ _ _ _ _ Run Step) (Next v)).
  - exact (checking_fault _ _ _ _ _ _ op Check Ow Run eq_refl).
Qed.

Theorem checking_history : forall i G d, checking i -> owed i -> led i G d ->
  history (next (store_at i)) G (snd d).
Proof.
  intros i G [sigma x] Check Ow Run.
  destruct (prefix_or_failure _ _ _ Ow Run) as [H|F]; [exact H|].
  exfalso. destruct x as [c K s| |o]; [exact (checking_unblocked _ _ _ _ _ _ Check Ow Run F)|contradiction|].
  destruct o; try contradiction. exact (checking_safe _ _ _ Check Ow Run (or_introl eq_refl)).
Qed.

Lemma checking_below : forall i, checking i -> owed i ->
  bounded (store_at i).
Proof.
  intros i _ Ow. destruct (ordered_begun i Ow) as ((_ & _ & B & _) & _). exact B.
Qed.

Lemma active_slot : forall K a, In a (automatics K) -> In (Automatic a) K.
Proof.
  induction K as [|f K IH]; [intros a []|].
  destruct f; intros addr H; try solve [right; exact (IH addr H)].
  destruct H as [->|H]; [left; reflexivity|right; exact (IH addr H)].
Qed.

Theorem held_automatic : forall i G sigma c K s p v, checking i -> owed i ->
  led i G (sigma,Running c K s) -> In (root p) (O.objects G) ->
  fetch (memory s) p = Some v ->
  In (Automatic (root p)) K /\ next (store_at i) <= root p < next s.
Proof.
  intros i G sigma c K s p v Check Ow Run Held Read.
  destruct (checking_history i G _ Check Ow Run) as [_ [_ [Bad|[_ Names]]]].
  { destruct Bad; discriminate. }
  specialize (Names _ Held). split; [|exact Names].
  unfold fetch in Read. destruct (lookup _ _) as [cl|] eqn:Look; [|discriminate].
  pose proof (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Look)) as Slot.
  pose proof (prefix_names i G _ Ow Run) as Layout. cbn [active_names snd] in Layout.
  rewrite Layout in Slot. apply in_app_or in Slot as [Slot|Old].
  - exact (active_slot _ _ Slot).
  - exfalso. exact (Nat.lt_irrefl _ (Nat.le_lt_trans _ _ _ (proj1 Names) (checking_below i Check Ow _ Old))).
Qed.

(* Exactly what is available at the three primitive accesses. In
   particular a failed assign is excluded before considering its target. *)
Definition reads_writes c p :=
  match c with
  | Load q _ | Peek q _ => p = q /\ O.whole p
  | Write _ q _ _ => p = q
  | _ => False
  end.

Definition succeeds M c p :=
  match c with
  | Load _ _ => exists v, fetch M p = Some v /\ proper v = true
  | Peek _ _ => exists v, fetch M p = Some v
  | Write b _ v _ => exists N, assign b M p v = Some N
  | _ => False
  end.

Theorem actual_access : forall i G sigma c K s p, checking i -> owed i ->
  led i G (sigma,Running c K s) -> reads_writes c p -> succeeds (memory s) c p.
Proof.
  intros i G sigma c K s p Check Ow Run Accessed.
  pose proof (checking_fault _ _ _ _ _ _ Access Check Ow Run) as Good.
  destruct c; try contradiction; cbn [perform] in Good; cbn [succeeds].
  - destruct Accessed as [-> _]. destruct (fetch _ _) as [v|]; [|contradiction].
    exists v. split; [reflexivity|]. destruct v; first [reflexivity|contradiction].
  - destruct Accessed as [-> _]. destruct (fetch _ _) as [v|]; [exists v; reflexivity|contradiction].
  - cbn [reads_writes] in Accessed. subst p. destruct (assign _ _ _ _) as [N|]; [exists N; reflexivity|contradiction].
Qed.

Lemma successful_fetch : forall M c p, succeeds M c p -> exists v, fetch M p = Some v.
Proof.
  intros M c p OK. destruct c; try contradiction.
  - destruct OK as (v & Read & _). now exists v.
  - exact OK.
  - destruct OK as [N Write]. exact (assign_reads _ _ _ _ _ Write).
Qed.

(* In particular no check can enter a method for which the abstract
   execution already supplies a course to Undefined. *)
Lemma checked_method : forall i G sigma j args k K s pi, checking i -> owed i ->
  led i G (sigma,Running (Invoke j args k) K s) ->
  mark_begins NativeUnrRun.kernel_marks j = false ->
  ~ comes_back i pi j args s Undefined.
Proof.
  intros i G sigma j args k K s pi Check Ow Run Plain Back.
  destruct (entered_led i pi G sigma j args k K s Run Plain) as (H & Inside & _).
  destruct (Back sigma k K) as [fs Steps].
  destruct (course_led i pi _ fs _ Steps H Inside) as [D Stop].
  exact (checking_safe _ _ _ Check Ow Stop (or_introl eq_refl)).
Qed.

Theorem checking_reserve : forall i G sigma p n k K s, checking i -> owed i ->
  led i G (sigma,Running (Invoke 95 [RLoc p;n] k) K s) ->
  exists t xs l z, fetch (memory s) p = Some (VVec t xs) /\
    (forall d, NativeCxxMachine.read n d s = Some (Returned s (VInt l z))) /\ asks_for s n z.
Proof.
  intros i G sigma p n k K s Check Ow Run.
  set (pi := reply_at (environment i)).
  pose proof (checked_method i G sigma 95 [RLoc p;n] k K s pi Check Ow Run eq_refl) as Safe.
  assert (Good : operation_of i pi (DReserve n) p 0 s <> Some Undefined).
  { intro Bad. apply Safe.
    refine (meets_back i pi 95 _ (operation_of i pi (DReserve n) p) _ s Undefined
      (entered_member 95 reserve_mark _ reserve_marked) _ Bad).
    change (meets_at i pi (operation_of i pi (DReserve n) p)
      (NativeUnrLibrary.call_method kernel_layout MReserve (RLoc p) [n]) s).
    apply meets_method. cbn [In]. tauto. }
  assert (Vector : exists t xs, fetch (memory s) p = Some (VVec t xs)).
  { cbn [operation_of NativeCxxMachine.call_method NativeCxxMachine.located] in Good.
    unfold NativeCxxMachine.chain in Good.
    destruct (read_outcome n s) as [Bad|(v & R)].
    - rewrite Bad in Good. contradiction.
    - rewrite R in Good. unfold NativeCxxMachine.load in Good.
      destruct (fetch (memory s) p) as [w|]; [|contradiction].
      destruct w; try solve [contradiction|destruct v; contradiction]. do 2 eexists. reflexivity. }
  destruct Vector as [t [xs Vec]].
  destruct (reserve_input i pi p n s t xs Vec) as [Bad|[l [z Valid]]]; [contradiction|].
  exists t, xs, l, z. exact (conj Vec Valid).
Qed.

Definition active i G K s p :=
  In (root p) (O.objects G) /\ In (Automatic (root p)) K /\
  next (store_at i) <= root p < next s.

Definition active_access := forall i G sigma c K s p, checking i -> owed i ->
  NativeUnrKernelMembers.fit (environment i) -> led i G (sigma,Running c K s) ->
  reads_writes c p -> active i G K s p -> succeeds (memory s) c p ->
  O.grant G = Some (root p).

Lemma at_access : active_access -> forall i G sigma c K s p, checking i -> owed i ->
  NativeUnrKernelMembers.fit (environment i) -> led i G (sigma,Running c K s) ->
  reads_writes c p -> In (root p) (O.objects G) -> O.grant G = Some (root p).
Proof.
  intros A i G sigma c K s p Check Ow Fit Run RW Held.
  pose proof (actual_access _ _ _ _ _ _ _ Check Ow Run RW) as Done.
  destruct (successful_fetch _ _ _ Done) as [v Read].
  exact (A i G sigma c K s p Check Ow Fit Run RW
    (conj Held (held_automatic _ _ _ _ _ _ _ _ Check Ow Run Held Read)) Done).
Qed.

Theorem active_protects : active_access -> protected.
Proof.
  intros A. apply (proj2 protection_checks).
  intros i G [sigma x] Check Ow Fit Run. destruct x as [c K s| |]; try exact I.
  pose proof (at_access A i G sigma c K s) as Here.
  destruct c; try exact I.
  - intros [W H]. exact (Here p Check Ow Fit Run (conj eq_refl W) H).
  - intros [W H]. exact (Here p Check Ow Fit Run (conj eq_refl W) H).
  - intro H. exact (Here p Check Ow Fit Run eq_refl H).
Qed.

Lemma grant_decided : forall G p, O.grant G = Some (root p) \/ O.grant G <> Some (root p).
Proof.
  intros G p. destruct (O.grant G) as [a|]; [|right; discriminate].
  destruct (Nat.eq_dec a (root p)) as [->|Ne]; [left; reflexivity|right; congruence].
Qed.

Theorem stays_grants : stays -> active_access.
Proof.
  intros Stay i G sigma c K s p Check Ow Fit Run RW [Held _] _.
  destruct (grant_decided G p) as [Eq|Ne]; [exact Eq|].
  exfalso. apply (proj1 stays_checks Stay _ _ _ Check Ow Fit Run).
  apply WayAstray. cbn [snd]. destruct c; try contradiction.
  - destruct RW as [-> W]. apply O.AstrayLoad. exact (conj W (conj Held Ne)).
  - destruct RW as [-> W]. apply O.AstrayPeek. exact (conj W (conj Held Ne)).
  - cbn [reads_writes] in RW. subst p. exact (O.AstrayWrite _ _ _ _ _ _ _ _ Held Ne).
Qed.

(* The exact capacity test only on reachable, still active receivers.
   Both reads have succeeded, including for reference arguments. *)
Definition active_space := forall i G sigma p n k K s, checking i -> owed i ->
  NativeUnrKernelMembers.fit (environment i) ->
  led i G (sigma,Running (Invoke 95 [RLoc p;n] k) K s) ->
  O.whole p -> active i G K s p ->
  exists t xs l z, fetch (memory s) p = Some (VVec t xs) /\
    (forall d, NativeCxxMachine.read n d s = Some (Returned s (VInt l z))) /\
    asks_for s n z /\ NativeUnrKernelMembers.roomy (environment i) t
      (NativeCxxInteger.convert (KU 64) z) = true.

Theorem stays_space : stays -> active_space.
Proof.
  intros Stay i G sigma p n k K s Check Ow Fit Run W [Held _].
  destruct (checking_reserve _ _ _ _ _ _ _ _ Check Ow Run) as (t & xs & l & z & Vec & Read & Ask).
  exists t, xs, l, z. split; [exact Vec|]. split; [exact Read|]. split; [exact Ask|].
  destruct (NativeUnrKernelMembers.roomy _ _ _) eqn:Room; [reflexivity|].
  exfalso. apply (proj1 stays_checks Stay _ _ _ Check Ow Fit Run).
  exact (WayReserved _ _ 95 reserve_mark p n k K _ t xs z
    reserve_marked eq_refl (conj W Held) Vec Ask Room).
Qed.

Lemma asked_once : forall s n z z', asks_for s n z -> asks_for s n z' -> z = z'.
Proof.
  intros s [v|q|q] z z' [l A] [l' B]; rewrite A in B; now injection B.
Qed.

Theorem active_suffices : active_space -> sufficient_space.
Proof.
  intros H i sigma G p n k K s t xs z Ow Fit Run [W Held] Vec Ask.
  destruct (split_call i) as [Def|Check].
  { rewrite (definition_objects _ _ _ Ow Def Run) in Held. contradiction. }
  destruct (H _ _ _ _ _ _ _ _ Check Ow Fit Run W
    (conj Held (held_automatic _ _ _ _ _ _ _ _ Check Ow Run Held Vec)))
    as (u & ys & l & r & Fetch & _ & Asked & Room).
  rewrite Vec in Fetch. injection Fetch as <- <-.
  rewrite (asked_once _ _ _ _ Ask Asked). exact Room.
Qed.

Theorem stays_active : stays <-> active_access /\ active_space.
Proof.
  split; [intro Stay; exact (conj (stays_grants Stay) (stays_space Stay))|].
  intros [A S]. apply (proj2 stays_checks). intros i G d _.
  exact (buffer_safe_with_space (uses_protected (active_protects A)) (active_suffices S) i G d).
Qed.

Theorem after_active : active_access -> active_space -> m7 host.
Proof. intros A S. exact (after_closures (proj2 stays_active (conj A S))). Qed.

(* The count is not an arbitrary integer or a value from a reference.
   It is the size observed at a facts field in this very memory.
   Retain the conversion in the capacity test until the input bound
   justifies dropping it. *)
Definition field_space := forall i G sigma p k K s q v m t xs, checking i -> owed i ->
  NativeUnrKernelMembers.fit (environment i) ->
  led i G (sigma,Running (Invoke 95 [RLoc p;RVal (VSize m)] k) K s) ->
  O.whole p -> active i G K s p ->
  fetch (memory s) p = Some (VVec t xs) ->
  fetch (memory s) (NativeCxxValue.member q F_facts) = Some v ->
  size_of v = Some m ->
  NativeUnrKernelMembers.roomy (environment i) t
    (NativeCxxInteger.convert (KU 64) (Z.of_nat m)) = true.

Theorem capacity_at_field : active_space <-> field_space.
Proof.
  split.
  - intros Space i G sigma p k K s q v m t xs Check Ow Fit Run W Live Vec _ _.
    destruct (Space _ _ _ _ _ _ _ _ Check Ow Fit Run W Live) as
      (u & ys & l & z & Read & _ & [kind Eq] & Room).
    rewrite Vec in Read. injection Read as <- <-. injection Eq as <- <-. exact Room.
  - intros Space i G sigma p n k K s Check Ow Fit Run W Live.
    destruct (reserve_observed _ _ _ _ _ _ _ Ow Run)
      as (field & v & Read & q & r & m & -> & Size & Args).
    injection Args as <- ->.
    destruct (checking_reserve _ _ _ _ _ _ _ _ Check Ow Run) as (t & xs & l & z & Vec & _).
    exists t,xs,(KU 64),(Z.of_nat m). split; [exact Vec|]. split; [intros; reflexivity|].
    split; [exists (KU 64); reflexivity|].
    exact (Space _ _ _ _ _ _ _ _ _ _ _ _ Check Ow Fit Run W Live Vec Read Size).
Qed.

Theorem after_fields : active_access -> field_space -> m7 host.
Proof. intros A F. exact (after_active A (proj2 capacity_at_field F)). Qed.

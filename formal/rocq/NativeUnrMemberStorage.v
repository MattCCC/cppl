(* A member uses the same generation and path rules on client objects,
   its own automatics and allocated slots. Only its automatic store can
   grow or shrink at a scope boundary. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableNames.
From CppL Require NativeCxxLogic NativeCxxHeapLogic NativeKernelCallerHistory
  NativeKernelCallerLifetime NativeKernelCallerInstruction NativeKernelAssignProjection
  NativeKernelPathReplacement NativeUnrTableLibrary NativeUnrSpecialStores
  NativeUnrSpecialGoals NativeUnrBufferContracts NativeUnrTableStable NativeUnrBufferHost.
Import ListNotations.
Local Open Scope nat_scope.
Module S := NativeUnrSpecialStores.
Module A := NativeKernelCallerHistory.
Module L := NativeKernelCallerLifetime.
Module I := NativeKernelCallerInstruction.
Module P := NativeKernelAssignProjection.
Local Abbreviation place_of := NativeUnrTableLibrary.spot_place.

Definition region k :=
  match k with S.Autos => autos | S.Blocks => blocks | S.Clients => client end.

Local Lemma heap_of : forall k h, S.heap_of k h = memory (region k h).
Proof. intros [] h; reflexivity. Qed.

(* Include Seen locations. They retain the same address and storage. *)
Lemma write_step : forall b h l v g, spot_assign b h l v = Some g ->
  let k := S.kind l in
  I.caller_step (region k h) (I.ChangeObject b (place_of l) v) = Some (region k g) /\
  forall j, j <> k -> region j g = region j h.
Proof.
  intros b h l v g Step k. rewrite S.assign_is in Step.
  destruct (S.putting_some _ _ _ _ _ Step) as (M & SetAt & ->).
  rewrite <- S.assign_rewritten, heap_of in SetAt. fold k in SetAt |- *.
  split.
  - cbn [I.caller_step]. rewrite SetAt. destruct k; reflexivity.
  - intros j Diff. destruct k,j; try reflexivity; contradiction.
Qed.

(* Region transitions preserve both the stack history and every
   previously retired allocation, even across a nested member call. *)
Definition since base h :=
  A.history (autos base) (autos h) /\
  forall a, NativeUnrTableStable.past a (blocks base) -> NativeUnrTableStable.past a (blocks h).

Definition history s x :=
  match x with
  | BRunning _ _ h | BUnwound _ _ h | BStopped (Returned h _) | BStopped (Raised h _) =>
      since s h
  | BStopped _ => True end.

Lemma write_history : forall s b h l v g, spot_assign b h l v = Some g ->
  since s h -> since s g.
Proof.
  intros * Step [Past Gone]. split.
  - destruct (write_step _ _ _ _ _ Step) as [Change Rest].
    destruct (S.part_eq_dec S.Autos (S.kind l)) as [InAuto|Other].
    + rewrite <- InAuto in Change. exact (A.More _ _ _ Past (I.step_is_edit _ _ _ Change)).
    + exact (eq_ind _ (A.history (autos s)) Past _ (eq_sym (Rest _ Other))).
  - rewrite S.assign_is in Step.
    destruct (S.putting_some _ _ _ _ _ Step) as (M & SetAt & ->).
    intros a Old. specialize (Gone _ Old).
    destruct (S.kind l); try exact Gone.
    unfold NativeUnrTableStable.past. cbn [S.with_heap blocks memory next].
    rewrite (S.rewritten_names _ _ _ _ _ SetAt). exact Gone.
Qed.

Local Lemma claim_history : forall s h t n, since s h -> since s (claimed t n h).
Proof.
  intros s h t n [Past Gone]. split; [exact Past|].
  intros a Old. destruct (Gone _ Old) as [Before Absent].
  unfold NativeUnrTableStable.past. cbn [claimed blocks next memory map fst].
  split; [lia|intros [Eq|Seen]; [lia|exact (Absent Seen)]].
Qed.

Local Lemma push_history : forall s h v, since s h -> since s (pushed v h).
Proof.
  intros s h v [Past Gone]. split; [exact (A.More _ _ _ Past (A.BeginLocal _ _))|exact Gone].
Qed.

Local Lemma release_at : forall a h g, popped a h = Some g ->
  release a (autos h) = Some (autos g).
Proof.
  intros * Pop. unfold popped in Pop. destruct (release _ _); [now injection Pop as <-|discriminate].
Qed.

Local Lemma pop_history : forall s a h g, popped a h = Some g ->
  since s h -> since s g.
Proof.
  intros * Pop [Past Gone]. split; [exact (A.More _ _ _ Past (A.EndLocal _ a _ (release_at _ _ _ Pop)))|].
  unfold popped in Pop. destruct (release _ _); [now injection Pop as <-|discriminate].
Qed.

Local Lemma free_history : forall s p n h g, freed p n h = Some g ->
  since s h -> since s g.
Proof.
  intros * Free [Past Gone]. unfold freed in Free.
  repeat match type of Free with context [match ?r with _ => _ end] =>
    destruct r eqn:?; try discriminate Free end.
  injection Free as <-. split; [exact Past|]. intros a Old.
  destruct (Gone _ Old) as [Before Absent].
  split; [exact Before|]. cbn [blocks memory].
  match goal with D : NativeCxxHeap.remove_cell _ _ = Some _ |- _ =>
    rewrite (remove_cell_is _ _ _ D) end.
  intros Seen. exact (Absent (names_dropped _ _ _ Seen)).
Qed.

Lemma history_step : forall E enter x e y s, bstep E enter x = Some (e,y) ->
  history s x -> history s y.
Proof.
  intros E enter [c K h|ex K h|o] e y s Step Past; [| |discriminate].
  - destruct c; cbn [bstep perform] in Step;
      repeat match type of Step with context [match ?r with _ => _ end] => destruct r eqn:? end;
      unfold wrong in Step; injection Step as <- <-;
      first [exact I | exact Past | apply claim_history; exact Past | apply push_history; exact Past
        | eapply write_history; eassumption | eapply pop_history; eassumption | eapply free_history; eassumption].
  - cbn [bstep] in Step. unfold NativeUnrBufferMachine.unwind in Step.
    repeat match type of Step with context [match ?r with _ => _ end] => destruct r eqn:? end;
      unfold wrong in Step; injection Step as <- <-;
      first [exact I | exact Past | eapply pop_history; eassumption].
Qed.

Definition reads h l v :=
  spot_fetch h l = Some v /\
  NativeUnrBufferContracts.old_spot (next (autos h)) (next (blocks h)) l /\
  let p := place_of l in
  exists cl, lookup (root p) (S.heap_of (S.kind l) h) = Some cl /\
    current p cl = true /\ path_get (NativeCxxValue.path p) (contents cl) = Some v.

Local Lemma readable : forall h l v, numbered h -> A.history (State [] 0) (autos h) ->
  spot_fetch h l = Some v -> reads h l v.
Proof.
  intros h l v Names Past At. split; [exact At|]. split.
  - induction l as [p|p|p|l IH]; [| |exact I|exact (IH At)].
    + exact (NativeCxxLogic.fetch_root _ _ _ _ At (proj1 (proj2 (A.caller_clock _ _ Past)))).
    + exact (NativeCxxLogic.fetch_root _ _ _ _ At (proj2 Names)).
  - rewrite S.fetch_is in At. unfold fetch in At.
    destruct (lookup _ _) as [c|] eqn:Here; [|discriminate].
    destruct (current _ _) eqn:Valid; [|discriminate]. exists c. now repeat split.
Qed.

Definition writes b h l v g :=
  let p := place_of l in
  let area := S.kind l in
  let value := NativeKernelPathReplacement.path_written (NativeCxxValue.path p) v in
  (exists old, reads h l old) /\ numbered g /\
  fetch (S.heap_of area g) (P.refreshed p b) = Some value /\
  spot_fetch g l = (if P.moves_version b p then None else Some value) /\
  forall m, S.kind m <> area \/ P.misses_place b p (place_of m) = true ->
    spot_fetch g m = spot_fetch h m.

Local Lemma writable : forall b h l v g, numbered h -> A.history (State [] 0) (autos h) ->
  spot_assign b h l v = Some g -> writes b h l v g.
Proof.
  intros b h l v g Names Past Step.
  destruct (write_step _ _ _ _ _ Step) as [Change Rest]. unfold writes.
  split.
  - pose proof Change as Read. cbn [I.caller_step] in Read.
    destruct (assign _ _ _ _) as [M|] eqn:Put; [|discriminate].
    destruct (NativeCxxLogic.assign_reads _ _ _ _ _ Put) as [old Get].
    exists old. apply (readable _ _ _ Names Past). now rewrite S.fetch_is, heap_of.
  - split; [exact (numbered_assign _ _ _ _ _ Step Names)|].
    split; [rewrite heap_of; exact (P.change_refresh _ _ _ _ _ Change)|].
    split; [rewrite S.fetch_is, heap_of; exact (P.change_readback _ _ _ _ _ Change)|].
    intros m Different. rewrite !S.fetch_is, !heap_of.
    destruct (S.part_eq_dec (S.kind m) (S.kind l)) as [Eq|Diff].
    + rewrite Eq. apply (P.change_misses _ _ _ _ _ Change). tauto.
    + now rewrite (Rest _ Diff).
Qed.

Definition automatic_end h a :=
  exists g, popped a h = Some g /\ a < next (autos g) /\
    forall future, A.history (autos g) future -> lookup a (memory future) = None.

Local Lemma left_scope : forall h a g,
  A.history (State [] 0) (autos h) -> popped a h = Some g -> automatic_end h a.
Proof.
  intros * Past Pop. pose proof (release_at _ _ _ Pop) as End.
  pose proof (proj1 (A.caller_clock _ _ Past)) as Live.
  exists g. split; [exact Pop|]. split; [exact (proj1 (proj2 (L.end_local _ _ _ Live End)))|].
  intros future Later. exact (A.no_reused_root _ _ _ _ Live End Later).
Qed.

Definition permitted (x : bconfig) :=
  match x with
  | BRunning c K h =>
      match c with
      | BLoad l _ => exists v, reads h l v /\ NativeCxxLogic.proper v = true
      | BPeek l _ => exists v, reads h l v
      | BWrite b l v _ => exists g, spot_assign b h l v = Some g /\ writes b h l v g
      | BBegin v _ =>
          lookup (next (autos h)) (memory (autos h)) = None /\
          NativeUnrSpecialGoals.settled_at (pushed v h) (S.newest h) v
      | BLeave _ => match K with BAutomatic a :: _ => automatic_end h a | _ => True end
      | _ => True end
  | BUnwound _ (BAutomatic a :: _) h => automatic_end h a
  | _ => True end.

(* Both normal scope exit and exception unwinding retire the same
   top cell permanently. The reached step rules out stale operands. *)
Theorem member_permissions : forall E enter x, numbered_at x -> history (NativeUnrBufferHost.bare (State [] 0)) x ->
  (forall op, bstep E enter x <> Some (Fault op, BStopped Undefined)) -> permitted x.
Proof.
  intros E enter [c K h|ex K h|o] Names Past Safe; [| |exact I].
  all: destruct Past as [Past _].
  - destruct c; try exact I; cbn [bstep perform] in Safe.
    + destruct (spot_fetch h l) as [v|] eqn:Read;
        [destruct (NativeCxxLogic.proper v) eqn:Ok|]; try exact (False_rect _ (Safe Access eq_refl)).
      exists v. exact (conj (readable _ _ _ Names Past Read) Ok).
    + destruct (spot_fetch h l) as [v|] eqn:Read; [|exact (False_rect _ (Safe Access eq_refl))].
      exists v. exact (readable _ _ _ Names Past Read).
    + destruct (spot_assign structural h l v) as [g|] eqn:Write; [|exact (False_rect _ (Safe Access eq_refl))].
      exists g. exact (conj Write (writable _ _ _ _ _ Names Past Write)).
    + split; [apply NativeCxxHeapLogic.below_lookup; exact (proj1 (proj2 (A.caller_clock _ _ Past)))|].
      exact (S.settled_newest _ _).
    + destruct K as [|[a| | | |] K]; try exact I.
      destruct (popped a h) as [g|] eqn:Pop; [exact (left_scope _ _ _ Past Pop)|].
      exact (False_rect _ (Safe Destroy eq_refl)).
  - destruct K as [|[a| | | |] K]; try exact I.
    cbn [bstep NativeUnrBufferMachine.unwind] in Safe.
    destruct (popped a h) as [g|] eqn:Pop; [exact (left_scope _ _ _ Past Pop)|].
    exact (False_rect _ (Safe Destroy eq_refl)).
Qed.

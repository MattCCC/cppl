From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationLog NativeKernelAllocationReconcile.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.

Lemma scan_prefix : forall bs tail, scan_blocks (bs ++ tail) = true -> scan_blocks bs = true.
Proof.
  induction bs as [|b bs IH]; intros tail Safe; [reflexivity|].
  cbn [app scan_blocks] in *. rewrite andb_true_iff in Safe. destruct Safe as [Room Rest].
  apply andb_true_iff. split; [|exact (IH tail Rest)].
  unfold room_between in *. rewrite forallb_app in Room. rewrite !andb_true_iff in *. tauto.
Qed.

Lemma disjoint_transport : forall bs cs, disjoint bs -> Permutation bs cs -> disjoint cs.
Proof.
  intros * [xs [Order Safe]] Move. exists xs. split; [|exact Safe].
  exact (Permutation_trans (Permutation_sym Move) Order).
Qed.

Theorem gathered_safe : forall h ids selected extra, arena_ok h ->
  gather_grants ids (active h) = Some (selected,extra) ->
  disjoint (map snd selected ++ map snd extra) /\ scan_blocks (map snd selected) = true.
Proof.
  intros * [_ [_ Safe]] Found. destruct (gather_partition _ _ _ _ Found) as [_ Parts].
  pose proof (disjoint_transport _ _ Safe (Permutation_map snd Parts)) as All.
  rewrite map_app in All. split; [exact All|].
  apply scan_exact in All. eapply scan_prefix. exact All.
Qed.

Theorem all_reservations : forall events h ids selected extra,
  audit_events events = Some h -> gather_grants ids (active h) = Some (selected,extra) ->
  forall id b, survives id b events <-> In (id,b) selected \/ In (id,b) extra.
Proof.
  intros * Replay Found id b. rewrite <- (surviving_grants _ _ Replay), <- in_app_iff.
  destruct (gather_partition _ _ _ _ Found) as [_ Parts].
  split; [apply (Permutation_in _ Parts)|apply (Permutation_in _ (Permutation_sym Parts))].
Qed.

Theorem separate_owners : forall events h ids selected extra,
  audit_events events = Some h -> gather_grants ids (active h) = Some (selected,extra) ->
  forall id b c, In (id,b) selected -> ~ In (id,c) extra.
Proof.
  intros * Replay Found id b c Left Right.
  destruct (audited_arena _ _ Replay) as [_ [Unique _]].
  destruct (gather_partition _ _ _ _ Found) as [Names Parts].
  pose proof (gathered_keys _ _ _ _ Unique Found) as Keys. rewrite <- Names in Keys.
  assert (A : In id (map fst selected)) by exact (in_map fst _ _ Left).
  assert (B : In id (map fst extra)) by exact (in_map fst _ _ Right).
  clear - A B Keys. induction (map fst selected) as [|k ks IH]; [contradiction|].
  inversion Keys as [|? ? Fresh Nd]. destruct A as [->|A].
  - apply Fresh. apply in_or_app. now right.
  - now apply IH.
Qed.

Definition complete_ledger events ids :=
  match audit_events events with
  | None => None
  | Some h => exhaust_grants ids (active h)
  end.

Theorem ledger_sound : forall events ids xs, complete_ledger events ids = Some xs ->
  map fst xs = ids /\ NoDup ids /\ disjoint (map snd xs) /\
  forall id b, In (id,b) xs <-> survives id b events.
Proof.
  intros * Full. unfold complete_ledger in Full.
  destruct (audit_events events) as [h|] eqn:Replay; [|discriminate].
  destruct (audited_arena _ _ Replay) as [_ [Keys Safe]].
  apply (proj1 (exhaustive_iff _ _ _ Keys)) in Full as [Names Parts].
  split; [exact Names|]. split.
  - rewrite <- Names. exact (Permutation_NoDup (Permutation_map fst Parts) Keys).
  - split; [exact (disjoint_transport _ _ Safe (Permutation_map snd Parts))|].
    intros. rewrite <- (surviving_grants _ _ Replay).
    split; [apply (Permutation_in _ (Permutation_sym Parts))|apply (Permutation_in _ Parts)].
Qed.

Theorem ledger_complete : forall events h xs, audit_events events = Some h ->
  Permutation (active h) xs -> complete_ledger events (map fst xs) = Some xs.
Proof.
  intros * Replay Parts. unfold complete_ledger. rewrite Replay.
  destruct (audited_arena _ _ Replay) as [_ [Keys _]].
  apply (proj2 (exhaustive_iff _ _ _ Keys)). now split.
Qed.

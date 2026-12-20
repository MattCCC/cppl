From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelAllocationTickets.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.

Record arena := Arena { serial : nat; active : grants }.
Definition inventory h := map snd (active h).
Definition fresh_keys h := Forall (fun id => id < serial h) (map fst (active h)).
Definition arena_ok h :=
  fresh_keys h /\ NoDup (map fst (active h)) /\ disjoint (inventory h).

Definition initial_arena := Arena 0 [].
Lemma initial_ok : arena_ok initial_arena.
Proof. split; [constructor|split; [constructor|apply scan_exact; reflexivity]]. Qed.

Inductive allocation_action :=
| GrantBlock (id : nat) (b : block)
| DropBlock (id : nat) (address : Z).

Definition arena_step h action :=
  match action with
  | GrantBlock id b =>
      if Nat.eqb id (serial h) && room_between b (inventory h)
      then Some (Arena (S id) ((id,b)::active h)) else None
  | DropBlock id address =>
      match take_grant id (active h) with
      | Some (b,rest) => if Z.eqb (base b) address then Some (Arena (serial h) rest) else None
      | None => None
      end
  end.

Lemma permit_block : forall h id b t,
  arena_step h (GrantBlock id b) = Some t <->
  id = serial h /\ room_between b (inventory h) = true /\ t = Arena (S id) ((id,b)::active h).
Proof.
  intros. cbn [arena_step].
  destruct (Nat.eqb_spec id (serial h)), (room_between b (inventory h)); cbn [andb];
    intuition congruence.
Qed.

Lemma drop_block : forall h id addr t,
  arena_step h (DropBlock id addr) = Some t <->
  exists b rest, take_grant id (active h) = Some (b,rest) /\
    base b = addr /\ t = Arena (serial h) rest.
Proof.
  intros. cbn [arena_step]. destruct (take_grant id (active h)) as [[b rest]|].
  - destruct (Z.eqb_spec (base b) addr); split.
    + intro H. exists b,rest. intuition congruence.
    + intros [x [ys [P [_ ->]]]]. now injection P as -> ->.
    + discriminate.
    + intros [x [ys [P [Eq _]]]]. injection P as -> ->. contradiction.
  - split; [discriminate|intros [b [xs [H _]]]; discriminate].
Qed.

Lemma serial_absent : forall h, fresh_keys h -> ~ In (serial h) (map fst (active h)).
Proof.
  intros * Fresh Here. unfold fresh_keys in Fresh. rewrite Forall_forall in Fresh.
  specialize (Fresh _ Here). lia.
Qed.

Theorem grant_preserves : forall h id b t, arena_ok h ->
  arena_step h (GrantBlock id b) = Some t -> arena_ok t.
Proof.
  intros * [Fresh [Unique Safe]] Step. apply permit_block in Step as [-> [Room ->]].
  split.
  - unfold fresh_keys. cbn [serial active map fst]. constructor; [lia|].
    unfold fresh_keys in Fresh. eapply Forall_impl; [|exact Fresh]. cbn. intros; lia.
  - split.
    + constructor; [now apply serial_absent|assumption].
    + apply scan_exact. change (room_between b (inventory h) && scan_blocks (inventory h) = true).
      rewrite Room. now apply scan_exact.
Qed.

Lemma take_separated : forall xs id b rest,
  disjoint (map snd xs) -> take_grant id xs = Some (b,rest) ->
  room_between b (map snd rest) = true /\ disjoint (map snd rest).
Proof.
  intros * [cs [Order Layout]] Step.
  assert (Kept : disjoint (b::map snd rest)).
  { exists cs. split; [|assumption].
    eapply Permutation_trans; [|exact Order]. exact (Permutation_sym (Permutation_map snd (take_perm _ _ _ _ Step))). }
  apply scan_exact in Kept. cbn [scan_blocks] in Kept.
  rewrite andb_true_iff, scan_exact in Kept. exact Kept.
Qed.

Theorem drop_preserves : forall h id addr t, arena_ok h ->
  arena_step h (DropBlock id addr) = Some t -> arena_ok t.
Proof.
  intros * [Fresh [Unique Safe]] Step. apply drop_block in Step as [b [rest [Take [_ ->]]]].
  split.
  - unfold fresh_keys in *. cbn [serial active].
    pose proof (Permutation_Forall (Permutation_map fst (take_perm _ _ _ _ Take)) Fresh) as Moved.
    inversion Moved; assumption.
  - exact (conj (proj2 (take_unique _ _ _ _ Unique Take)) (proj2 (take_separated _ _ _ _ Safe Take))).
Qed.

Theorem step_preserves : forall h event t, arena_ok h ->
  arena_step h event = Some t -> arena_ok t.
Proof.
  intros h [] t Good Step; [eapply grant_preserves | eapply drop_preserves]; eassumption.
Qed.

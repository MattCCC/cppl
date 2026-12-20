From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelAllocationTickets NativeKernelAllocationState.
From CppL Require Import NativeKernelAllocationLog.
From CppL Require Import NativeKernelTracePressure NativeKernelAllocationFrame NativeKernelGrantOwnership NativeKernelImageClearance.
From CppL Require Import NativeKernelOwnerStorage.
From CppL Require Import NativeKernelAllocationRetirement NativeKernelAllocationReconcile NativeKernelAllocationCoverage NativeKernelAllocationImage NativeKernelAllocationSnapshot.
From CppL Require Import NativeKernelUniqueBase.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


Definition different_bases live := NoDup (map base (map (@snd nat block) live)).
Definition positive_sizes h := Forall (fun b => (0 < extent b)%Z) (inventory h).
Definition nonempty_grant e := match e with
  | GrantBlock _ b => (0 < extent b)%Z
  | DropBlock _ _ => True
  end.

Theorem key_address : forall live addr,
  In addr (map base (map (@snd nat block) live)) <->
  exists id b, In (id,b) live /\ base b = addr.
Proof.
  intros. split.
  - intros Hit. apply in_map_iff in Hit as (b & Eq & Inside).
    apply in_map_iff in Inside as ([id c] & Same & Live).
    cbn [snd] in Same. subst c. now exists id,b.
  - intros (id & b & Live & <-). apply in_map.
    exact (in_map (@snd nat block) _ (id,b) Live).
Qed.

Theorem known_grant : forall live, different_bases live ->
  forall id b, In (id,b) live -> only_grant (base b) live = Some (id,b).
Proof.
  unfold different_bases. induction live as [|[key c] live IH];intros Unique id b Inside.
  - contradiction.
  - apply NoDup_cons_iff in Unique as [Fresh Tail]. cbn [map snd] in Fresh,Tail.
    apply only_grant_exact. unfold matching_base. cbn [filter]. change ((if Z.eqb (base c) (base b) then (key,c) :: filter (at_base (base b)) live else filter (at_base (base b)) live) = [(id,b)]).
    destruct Inside as [Same|Member].
    + injection Same as -> ->. rewrite Z.eqb_refl.
      assert (Empty : matching_base (base b) live = []).
      { apply no_matching_base. intros j v Live Eq.
        apply Fresh. apply key_address. now exists j,v. }
      unfold matching_base in Empty. now rewrite Empty.
    + assert (Ne : base c <> base b).
      { intros Eq. apply Fresh. rewrite Eq. apply key_address. now exists id,b. }
      rewrite (proj2 (Z.eqb_neq _ _) Ne).
      exact (proj1 (only_grant_exact _ _ _ _) (IH Tail _ _ Member)).
Qed.

Theorem separate_nonempty : forall a b,
  (0 < extent a)%Z -> (0 < extent b)%Z -> separate a b = true -> base a <> base b.
Proof.
  unfold separate. intros * A B Gap Eq. rewrite Bool.orb_true_iff,!Z.leb_le in Gap. lia.
Qed.

Theorem positive_bases : forall bs, disjoint bs ->
  Forall (fun b => (0 < extent b)%Z) bs -> NoDup (map base bs).
Proof.
  induction bs as [|b bs IH]; intros Clear Pos;[constructor|].
  apply Forall_cons_iff in Pos as [One Rest]. constructor.
  - intros Member. apply in_map_iff in Member as (c & Eq & Inside).
    apply scan_exact in Clear. cbn [scan_blocks] in Clear.
    apply Bool.andb_true_iff in Clear as [Room _]. unfold room_between in Room.
    apply Bool.andb_true_iff in Room as [_ Others]. rewrite forallb_forall in Others.
    rewrite Forall_forall in Rest.
    exact (separate_nonempty _ _ One (Rest _ Inside) (Others _ Inside) (eq_sym Eq)).
  - exact (IH (disjoint_tail _ _ Clear) Rest).
Qed.

Theorem positive_distinct : forall h, arena_ok h -> positive_sizes h -> different_bases (active h).
Proof. intros * OK Pos. exact (positive_bases _ (proj2 (proj2 OK)) Pos). Qed.

Theorem positive_initial : positive_sizes initial_arena.
Proof. constructor. Qed.

Theorem positive_step : forall h e t, positive_sizes h -> nonempty_grant e ->
  arena_step h e = Some t -> positive_sizes t.
Proof.
  intros * Pos Grant Step. destruct e as [id b|id addr].
  - apply permit_block in Step as [_ [_ ->]]. constructor;assumption.
  - apply drop_block in Step as (b & rest & Take & _ & ->).
    pose proof (Permutation_map (@snd nat block) (take_perm _ _ _ _ Take)) as Move.
    pose proof (Permutation_Forall Move Pos) as Both.
    exact (proj2 (proj1 (Forall_cons_iff _ _ _) Both)).
Qed.

Theorem positive_replay : forall events h t, positive_sizes h ->
  Forall nonempty_grant events -> replay_events h events = Some t -> positive_sizes t.
Proof.
  induction events as [|e events IH];intros h t Pos All Run.
  - injection Run as <-. assumption.
  - apply Forall_cons_iff in All as [First Rest]. cbn [replay_events] in Run.
    destruct (arena_step h e) as [mid|] eqn:Step;[|discriminate].
    exact (IH _ _ (positive_step _ _ _ Pos First Step) Rest Run).
Qed.

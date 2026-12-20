From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxRepresentation
  NativeKernelObjects NativeKernelLinearState NativeKernelOrderedTable
  NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory NativeKernelOrderedTableCopy
  NativeKernelSubscriptAllocation NativeKernelSubtractSchedule NativeKernelSubtractCopy
  NativeKernelNodeSearch NativeKernelNodePacking NativeKernelPhysicalNodes
  NativeKernelAutomaticSubtract NativeKernelImageStorage NativeKernelExpressionImage
  NativeKernelImageNodes NativeKernelImagePacking NativeKernelImageSubtract
  NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationLog NativeKernelAllocationReconcile
  NativeKernelAllocationCoverage NativeKernelAllocationImage NativeKernelAllocationFrame NativeKernelAllocationSnapshot NativeKernelAllocationPacking.
Import ListNotations.
Local Open Scope list_scope.

Fixpoint grant_nodes E id ps :=
  match ps with
  | [] => []
  | p::tail => GrantBlock id (node_at E p) :: grant_nodes E (S id) tail
  end.

Fixpoint release_nodes E id ps :=
  match ps with
  | [] => []
  | p::tail => release_nodes E (S id) tail ++ [DropBlock id (base (node_at E p))]
  end.

Definition push_node E h p :=
  Arena (S (serial h)) ((serial h,node_at E p)::active h).

Lemma node_can_enter : forall h E p, arena_ok h -> room_for E (inventory h) p = true ->
  arena_step h (GrantBlock (serial h) (node_at E p)) = Some (push_node E h p).
Proof.
  intros * [_ [_ Safe]] Room.
  apply (proj1 (room_physical _ _ _ Safe)) in Room as [L _].
  apply scan_exact in L. cbn [scan_blocks] in L. apply andb_true_iff in L as [Fits _].
  apply permit_block. now repeat split.
Qed.

Lemma node_can_exit : forall E h p n,
  arena_step (Arena n (active (push_node E h p)))
    (DropBlock (serial h) (base (node_at E p))) = Some (Arena n (active h)).
Proof.
  intros. cbn [push_node arena_step active take_grant serial].
  now rewrite Nat.eqb_refl,Z.eqb_refl.
Qed.

Theorem place_reservations : forall E ps h, arena_ok h -> placement E (inventory h) ps ->
  exists full, replay_events h (grant_nodes E (serial h) ps) = Some full /\
    inventory full = rev (map (node_at E) ps) ++ inventory h /\
    serial full = (serial h + length ps)%nat /\ arena_ok full /\
    replay_events full (release_nodes E (serial h) ps) =
      Some (Arena (serial full) (active h)).
Proof.
  intros E ps. induction ps as [|p tail IH]; intros h Good Ready.
  - exists h. cbn. split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
    split; [exact Good|]. destruct h; reflexivity.
  - destruct Ready as [Room Continue]. pose proof (node_can_enter _ _ _ Good Room) as Push.
    destruct (IH _ (step_preserves _ _ _ Good Push) Continue)
      as [full [Run [Inventory [Count [Valid Release]]]]].
    exists full. split.
    + cbn [grant_nodes replay_events]. rewrite Push. exact Run.
    + split.
      * rewrite Inventory. cbn [map rev]. rewrite <- app_assoc. reflexivity.
      * split.
        -- rewrite Count. cbn [push_node serial length]. lia.
        -- split; [assumption|]. cbn [release_nodes]. rewrite replay_append.
           change (S (serial h)) with (serial (push_node E h p)). rewrite Release.
           cbn [replay_events]. rewrite node_can_exit. reflexivity.
Qed.

Theorem placement_from_reservations : forall E ps h full,
  arena_ok h -> Forall (appropriate E) ps ->
  replay_events h (grant_nodes E (serial h) ps) = Some full ->
  placement E (inventory h) ps.
Proof.
  intros E ps. induction ps as [|p tail IH]; intros h full Good Fits Run; [exact I|].
  inversion Fits as [|? ? Fit Rest]; subst. cbn [grant_nodes replay_events] in Run.
  destruct (arena_step h (GrantBlock (serial h) (node_at E p))) as [t|] eqn:Step; [|discriminate].
  pose proof (step_preserves _ _ _ Good Step) as Next.
  apply permit_block in Step as [_ [_ ->]]. split.
  - apply (proj2 (room_physical _ _ _ (proj2 (proj2 Good)))). exact (conj (proj2 (proj2 Next)) Fit).
  - exact (IH _ _ Next Rest Run).
Qed.

Theorem temporary_nodes : forall E h count ps,
  arena_ok h -> place_nodes E (inventory h) count = Some ps ->
  replay_events h (grant_nodes E (serial h) ps ++ release_nodes E (serial h) ps) =
    Some (Arena (serial h + count)%nat (active h)).
Proof.
  intros * Good Search. destruct (place_nodes_sound _ _ _ _ Search) as [Len Layout].
  destruct (place_reservations _ _ _ Good Layout) as [full [Add [_ [Count [_ Drop]]]]].
  rewrite replay_append,Add. rewrite Len in Count. now rewrite <- Count.
Qed.

Theorem no_reservations : forall E h count, arena_ok h ->
  (place_nodes E (inventory h) count = None <->
   ~ exists ps full, length ps = count /\ Forall (appropriate E) ps /\
     replay_events h (grant_nodes E (serial h) ps) = Some full).
Proof.
  intros * Good. split.
  - intros Missing [ps [full [Len [Fit Log]]]].
    apply (proj1 (packing_exact _ _ _ (proj2 (proj2 Good))) Missing).
    exists ps. split; [assumption|].
    exact (proj1 (layout_placement _ _ _ (proj2 (proj2 Good)))
      (placement_from_reservations _ _ _ _ Good Fit Log)).
  - intro No. destruct (place_nodes E (inventory h) count) as [ps|] eqn:Search; [|reflexivity].
    destruct (place_nodes_sound _ _ _ _ Search) as [Len Layout].
    destruct (place_reservations _ _ _ Good Layout) as [full [Add _]].
    exfalso. apply No. exists ps,full. split; [exact Len|].
    exact (conj (proj2 (proj1 (layout_placement _ _ _ (proj2 (proj2 Good))) Layout)) Add).
Qed.

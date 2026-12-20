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
  NativeKernelAllocationCoverage NativeKernelAllocationImage NativeKernelAllocationFrame NativeKernelAllocationSnapshot.
Import ListNotations.
Local Open Scope list_scope.

Theorem recorded_inventory : forall E low under owners events ids data im extra h,
  recorded_image E low under owners events ids data = Some (im,extra) ->
  audit_events events = Some h ->
  Permutation (allocations im ++ map snd extra) (inventory h).
Proof.
  intros * Accept Done.
  destruct (recorded_inversion _ _ _ _ _ _ _ _ _ Accept) as [g [sel [Replay [Get [-> _]]]]].
  rewrite Done in Replay. injection Replay as <-.
  destruct (gather_partition _ _ _ _ Get) as [_ Parts].
  cbn [allocations]. rewrite <- map_app. exact (Permutation_sym (Permutation_map snd Parts)).
Qed.

Definition enclosing_live pre im D (extra : grants) :=
  enclosing pre im D ++ map snd extra.

Theorem donor_preserves_inventory : forall E low under pre post im D y u M n b d h V m events ids data extra heap,
  recorded_image E low under (pre ++ enc_expression D y :: post) events ids data = Some (im,extra) ->
  audit_events events = Some heap ->
  forallb (accommodates E) (donor_blocks pre im D) = true ->
  table_holds index_domain index_less M b u -> below n M -> rows u = enc_terms D ->
  lookup d V = Some (Cell h (VMap None (RInt (KU 32)) (RInt (KI 128)) (enc_terms D))) ->
  let f := donor_map pre im D u in
  let bs := map f (cells u) ++ enclosing_live pre im D extra in
  table_rep E (RInt (KU 32)) (RInt (KI 128)) f index_domain index_less b d None h u
    (State M n) (State V m) /\ disjoint bs /\ Permutation bs (inventory heap).
Proof.
  intros * Image Trace Ready Table Bound Rows Lookup f bs.
  destruct (recorded_inversion _ _ _ _ _ _ _ _ _ Image) as [g [sel [_ [_ [_ [Read All]]]]]].
  destruct (image_table _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m Read Ready Table Bound Rows Lookup)
    as [Rep [_ Parts]].
  assert (Extend : Permutation bs (allocations im ++ map snd extra)).
  { unfold bs,enclosing_live. rewrite app_assoc. apply Permutation_app_tail. exact Parts. }
  split; [exact Rep|]. split.
  - exact (disjoint_transport _ _ All (Permutation_sym Extend)).
  - exact (Permutation_trans Extend (recorded_inventory _ _ _ _ _ _ _ _ _ _ Image Trace)).
Qed.

Definition arena_capacity E h count :=
  match place_nodes E (inventory h) count with
  | None => ~ exists ps, length ps = count /\ physical E (inventory h) ps
  | Some ps => length ps = count /\ physical E (inventory h) ps
  end.

Theorem capacity_exact : forall E events h, audit_events events = Some h ->
  forall count, arena_capacity E h count.
Proof.
  intros * Log count. destruct (audited_arena _ _ Log) as [_ [_ D]].
  exact (image_space E (inventory h) (Image [] (inventory h)) count D (Permutation_refl _)).
Qed.

Theorem unchanged_search : forall E low under owners events ids data im extra h,
  recorded_image E low under owners events ids data = Some (im,extra) ->
  audit_events events = Some h ->
  forall count, place_nodes E (allocations im ++ map snd extra) count =
    place_nodes E (inventory h) count.
Proof.
  intros * Image Log count. apply packing_permutation.
  exact (recorded_inventory _ _ _ _ _ _ _ _ _ _ Image Log).
Qed.

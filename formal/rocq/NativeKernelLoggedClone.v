(* Check every charge against the live pair at that donor position.
   External blocks can include the original source table and other
   objects. A repeated key needs no free space. *)
From Stdlib Require Import String List Sorting.Sorted ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeKernelProgram NativeKernelFrameBuffer
  NativeKernelOrderedTable NativeKernelOrderedTableEqual NativeKernelOrderedTableRotate
  NativeKernelOrderedTableRemovePure NativeKernelOrderedTableRemoveErase
  NativeKernelOrderedTableStorage NativeKernelOrderedTableInsert NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory NativeKernelOrderedTableKeys
  NativeKernelOrderedTableSurvivors NativeKernelOrderedTableBorrow NativeKernelSubscriptRows NativeKernelSubscriptStep NativeKernelSubscriptBorrow
  NativeKernelSubscriptWrite NativeKernelSubscriptReplay NativeKernelSubscriptPlacement NativeWideSource
  NativeCxxMaps NativeKernelOrderedTableOutside NativeKernelSubscriptSubtract
  NativeKernelOrderedTableHeights NativeKernelOrderedTableRemoveSuccessor
  NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelLinear NativeKernelSubscriptAllocation
  NativeKernelSubscriptOperands NativeKernelOrderedTableEnd NativeKernelSubtractEntry NativeKernelSubtractSchedule NativeKernelSubtractTraversal NativeKernelSubtractLoop
  NativeKernelInterface NativeKernelSubtractExits NativeKernelSubtractDiagnostic NativeKernelSubtractReporting NativeKernelSubtractAgreement
  NativeKernelOrderedTableCopy NativeKernelSubtractCopy.
From CppL Require Import NativeKernelSubtractResources NativeKernelSubtractOutcome.
From CppL Require Import NativeKernelNodeSearch NativeKernelNodePacking NativeKernelPhysicalNodes.
From CppL Require Import NativeKernelAutomaticSubtract NativeKernelImagePacking NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationRetirement NativeKernelAllocationLog NativeKernelAllocationFrame NativeKernelNodeReservations NativeKernelGrantOwnership NativeKernelGrantUnwind NativeKernelGrantPrefix NativeKernelCellTickets.
From CppL Require Import NativeKernelTableInventory NativeKernelCellGrants NativeKernelAllocationCoverage.
From CppL Require Import NativeKernelCloneInventory NativeKernelNodeAttempts NativeKernelAllocationPacking NativeKernelAllocationSnapshot NativeKernelAllocationImage NativeKernelAllocationReconcile NativeKernelImageNodes NativeKernelImageStorage NativeKernelExpressionImage NativeKernelImageSubtract NativeKernelNodeRetry.
From CppL Require Import NativeKernelCloneLog.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* Use one constructor witness for the source tree, physical nodes,
   allocation serials and initial copied pair. *)
Theorem copy_with_log : forall heap E reserve sc env f M n a b t u d h V m R D x y,
  table_holds index_domain index_less M a t ->
  table_rep E (RInt (KU 32)) (RInt (KI 128)) f index_domain index_less b d None h u
    (State M n) (State V m) ->
  arena_ok heap -> Permutation (map f (cells u) ++ reserve) (inventory heap) ->
  below m V -> rows t = enc_terms R -> rows_fit R -> rows u = enc_terms D ->
  rows_fit D -> fits_wide x -> fits_wide y ->
  wp (copy_local E a)
    (fun s r => exists t',
      r = RVal (VObj s_table [(s_root,owner_of t')]) /\ copy_of t t' /\ rows t' = enc_terms R /\
      NoDup (preorder t') /\ clone_booking E heap n f t' u reserve /\
      copy_result E reserve sc env n f b d h u V m R D x y t' s)
    (fun s e => memory s = M /\ only_allocation e) (State M n).
Proof.
  intros heap E reserve sc env f M n a b t u d h V m R D x y T U Ok Layout BV Rows Fit Donor Good X Y.
  pose proof (disjoint_transport _ _ (proj2 (proj2 Ok)) (Permutation_sym Layout)) as Together.
  pose proof U as [Held B Live _]. cbn [memory next] in Held,B.
  eapply wp_mono; [exact (table_copy_construct_spec E _ _ _ index_steady M n a t _ _
    T B (scalar_copyable _ _ Rows Fit))| |].
  - intros [W k] r (Time & Bound & t' & L & Return & Copy & Ext & Cells & Unique & Fresh & Nodes).
    cbn [memory next] in *.
    assert (NewRows : rows t' = enc_terms R) by (rewrite (proj1 (copy_rows _ _ Copy)); exact Rows).
    exists t'. split; [exact Return|]. split; [exact Copy|]. split; [exact NewRows|].
    assert (Old : Forall (fun i => i < n) (cells u)).
    { apply Forall_forall. intros i H. exact (nodes_cells_below _ _ _ _ _ (table_nodes _ _ _ _ _ Held) B H). }
    split;[exact Unique|]. split;[exact (booking_ready E heap n f t' u reserve Ok Layout Unique Fresh Old)|].
    unfold copy_result. cbn [memory next].
    destruct (place_nodes E (map f (cells u) ++ reserve) (length (cells t'))) as [ps|] eqn:Plan.
    2: { exact (proj1 (packing_exact _ _ _ Together) Plan). }
    destruct (constructor_placement E n f (cells t') (cells u) reserve ps
      (Permutation_NoDup (preorder_cells t') Unique) (Permutation_Forall (preorder_cells t') Fresh)
      Old Live Together Plan) as [Space [Ps Disjoint]].
    pose proof (copied_pair E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T U BV Time Bound Copy Ext Unique Fresh Nodes Space) as Pair.
    split; [exact Ps|]. split; [exact Disjoint|]. split; [exact Pair|].
    assert (Next : below (S m) (memory (install_map V m t'))).
    { apply below_cons; [eapply below_le; [exact BV|lia]|lia]. }
    exact (managed_report E (automatic E reserve) sc env _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Pair Next NewRows Fit Donor Good X Y).
  - intros s e [Store Bad]. exact (conj Store (scalar_copy_failure _ _ _ Rows Bad)).
Qed.

Theorem recorded_copy : forall E low under pre post im sc env M n a b t u d h V m R D x y log ids data extra heap,
  recorded_image E low under (pre ++ enc_expression D y :: post) log ids data = Some (im,extra) ->
  audit_events log = Some heap ->
  In (enc_expression R x) (pre ++ enc_expression D y :: post) ->
  forallb (accommodates E) (donor_blocks pre im D) = true ->
  table_holds index_domain index_less M a t -> table_holds index_domain index_less M b u ->
  below n M -> below m V -> rows t = enc_terms R -> rows u = enc_terms D ->
  lookup d V = Some (Cell h (VMap None (RInt (KU 32)) (RInt (KI 128)) (enc_terms D))) ->
  let f := donor_map pre im D u in
  let reserve := enclosing_live pre im D extra in
  wp (copy_local E a)
    (fun s r => exists t',
      r = RVal (VObj s_table [(s_root,owner_of t')]) /\ copy_of t t' /\ rows t' = enc_terms R /\
      NoDup (preorder t') /\ clone_booking E heap n f t' u reserve /\
      copy_result E reserve sc env n f b d h u V m R D x y t' s)
    (fun s e => memory s = M /\ only_allocation e) (State M n).
Proof.
  intros E low under pre post im sc env M n a b t u d h V m R D x y log ids data extra heap Recorded Trace Left Ready T U B BV Rows Donor Lookup f reserve.
  destruct (recorded_inversion _ _ _ _ _ _ _ _ _ Recorded) as [g [sel [_ [_ [_ [Read _]]]]]].
  destruct (donor_preserves_inventory E low under pre post im D y u M n b d h V m log ids data extra heap
    Recorded Trace Ready U B Donor Lookup) as [Rep [All P]].
  destruct (expression_image _ _ _ _ _ _ _ _ Read) as [Good [Y _]].
  destruct (image_storage _ _ _ _ _ Read) as [Written _].
  rewrite Forall_forall in Written.
  destruct (expression_written _ _ _ _ (Written _ Left)) as [Fit X].
  exact (copy_with_log heap E reserve sc env f M n a b t u d h V m R D x y
    T Rep (audited_arena _ _ Trace) P BV Rows Fit Donor Good X Y).
Qed.

Theorem live_during : forall E low under owners log ids data im extra initial trace full local,
  recorded_image E low under owners log ids data = Some (im,extra) ->
  audit_events log = Some initial -> replay_events initial trace = Some full ->
  owns_prefix full (active initial) local ->
  forall prefix suffix, trace = prefix ++ suffix ->
    exists more, recorded_image E low under owners (log ++ prefix) ids data = Some (im,more).
Proof.
  intros * Image Log Trace Frame prefix suffix ->.
  assert (Safe : Forall (keeps ids) (prefix ++ suffix)).
  { destruct (recorded_inversion _ _ _ _ _ _ _ _ _ Image) as (h & chosen & Audit & Pick & Rest).
    rewrite Log in Audit. injection Audit as ->.
    destruct (gather_partition _ _ _ _ Pick) as [Names Split].
    rewrite <- Names. eapply still_live_not_dropped;[exact (audited_arena _ _ Log)|exact Trace|].
    intros x Member. apply (prefix_member _ _ _ Frame).
    apply (Permutation_in _ (Permutation_sym Split)). apply in_or_app. now left. }
  apply replay_split in Trace as (mid & First & Last).
  assert (Cut : audit_events (log ++ prefix) = Some mid).
  { unfold audit_events in *. now rewrite replay_append,Log. }
  apply Forall_app in Safe as [Keep _].
  exact (proj1 (recorded_after _ _ _ _ _ _ _ _ _ _ _ Image Cut) Keep).
Qed.

Theorem live_after_unwind : forall E low under owners log ids data im extra initial trace full local,
  recorded_image E low under owners log ids data = Some (im,extra) ->
  audit_events log = Some initial -> replay_events initial trace = Some full ->
  owns_prefix full (active initial) local ->
  forall order, Permutation local order ->
    recorded_image E low under owners (log ++ trace ++ relinquish order) ids data = Some (im,extra).
Proof.
  intros * Image Log Trace Frame order Order.
  apply (same_live_image _ _ _ _ _ _ _ _ _ initial _ (Arena (serial full) (active initial)) Image Log);
    [|reflexivity]. rewrite replay_append,Trace. exact (release_all _ _ _ Frame order Order).
Qed.

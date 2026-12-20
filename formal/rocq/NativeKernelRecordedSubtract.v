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

Theorem subtract_recorded : forall E low under pre post im sc env M n a b t u d h V m R D x y log ids data extra heap,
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
      arena_capacity E heap (length (cells t')) /\
      place_nodes E (map f (cells u) ++ reserve) (length (cells t')) =
        place_nodes E (inventory heap) (length (cells t')) /\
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
  eapply wp_mono; [exact (copy_automatic E reserve sc env f M n a b t u d h V m R D x y
    T Rep All BV Rows Fit Donor Good X Y)| |].
  - intros s r (t' & Result & Copy & Terms & Managed). exists t'.
    split; [exact Result|]. split; [exact Copy|]. split; [exact Terms|].
    split; [exact (capacity_exact E _ _ Trace _)|].
    split; [exact (packing_permutation _ E _ _ P)|exact Managed].
  - intros s e Bad. exact Bad.
Qed.

Theorem subtract_after : forall E low under pre post im sc env M n a b t u d h V m R D x y log ids data extra tail heap,
  recorded_image E low under (pre ++ enc_expression D y :: post) log ids data = Some (im,extra) ->
  audit_events (log ++ tail) = Some heap -> Forall (keeps ids) tail ->
  In (enc_expression R x) (pre ++ enc_expression D y :: post) ->
  forallb (accommodates E) (donor_blocks pre im D) = true ->
  table_holds index_domain index_less M a t -> table_holds index_domain index_less M b u ->
  below n M -> below m V -> rows t = enc_terms R -> rows u = enc_terms D ->
  lookup d V = Some (Cell h (VMap None (RInt (KU 32)) (RInt (KI 128)) (enc_terms D))) ->
  exists other, recorded_image E low under (pre ++ enc_expression D y :: post) (log ++ tail) ids data = Some (im,other) /\
  let f := donor_map pre im D u in
  let reserve := enclosing_live pre im D other in
  wp (copy_local E a)
    (fun s r => exists t',
      r = RVal (VObj s_table [(s_root,owner_of t')]) /\ copy_of t t' /\ rows t' = enc_terms R /\
      arena_capacity E heap (length (cells t')) /\
      place_nodes E (map f (cells u) ++ reserve) (length (cells t')) =
        place_nodes E (inventory heap) (length (cells t')) /\
      copy_result E reserve sc env n f b d h u V m R D x y t' s)
    (fun s e => memory s = M /\ only_allocation e) (State M n).
Proof.
  intros * Before End Protected Left Ready T U B BV Rows Donor Lookup.
  destruct (proj1 (recorded_after _ _ _ _ _ _ _ _ _ _ _ Before End) Protected) as [other Checked].
  exists other. split; [exact Checked|].
  exact (subtract_recorded E low under pre post im sc env M n a b t u d h V m R D x y
    _ ids data other heap Checked End Left Ready T U B BV Rows Donor Lookup).
Qed.

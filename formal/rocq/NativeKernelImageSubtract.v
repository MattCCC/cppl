(* Supply the donor placement and the complete remaining reservation
   list to subtraction from one successful image read. The left input
   can be the donor itself. The fresh layout question on copy return
   is phrased against the original image, in the original order. *)
From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxRepresentation
  NativeKernelObjects NativeKernelLinearState NativeKernelOrderedTable
  NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory NativeKernelOrderedTableCopy
  NativeKernelSubscriptAllocation NativeKernelSubtractSchedule NativeKernelSubtractCopy
  NativeKernelNodeSearch NativeKernelNodePacking NativeKernelPhysicalNodes
  NativeKernelAutomaticSubtract NativeKernelImageStorage NativeKernelExpressionImage
  NativeKernelImageNodes NativeKernelImagePacking.
Import ListNotations.
Local Open Scope list_scope.

Theorem image_table : forall E low under pre post im D y u M n b d h V m,
  read_image E low under (pre ++ enc_expression D y :: post) im = true ->
  forallb (accommodates E) (donor_blocks pre im D) = true ->
  table_holds index_domain index_less M b u -> below n M -> rows u = enc_terms D ->
  lookup d V = Some (Cell h (VMap None (RInt (KU 32)) (RInt (KI 128)) (enc_terms D))) ->
  let f := donor_map pre im D u in
  let bs := map f (cells u) ++ enclosing pre im D in
  table_rep E (RInt (KU 32)) (RInt (KI 128)) f index_domain index_less b d None h u
    (State M n) (State V m) /\
  disjoint bs /\ Permutation bs (allocations im).
Proof.
  intros E low under pre post im D y u M n b d h V m Read Ready Table Bound Rows Lookup f bs.
  pose proof (table_owned _ _ _ _ _ Table) as Owned.
  apply NoDup_cons_iff in Owned as [_ Unique].
  destruct (donor_resident _ _ _ _ _ _ _ _ _ Read Ready Unique Rows) as [_ [Live [P All]]].
  split; [|exact (conj All P)]. constructor; [exact Table|exact Bound|exact Live|].
  now rewrite Rows.
Qed.

Definition copy_space E im count :=
  match place_nodes E (allocations im) count with
  | None => ~ exists ps, length ps = count /\ physical E (allocations im) ps
  | Some ps => length ps = count /\ physical E (allocations im) ps
  end.

Lemma image_space : forall E bs im count,
  disjoint bs -> Permutation bs (allocations im) -> copy_space E im count.
Proof.
  intros E bs im count Dis P. unfold copy_space. rewrite <- (packing_permutation _ _ _ _ P).
  destruct (place_nodes E bs count) as [ps|] eqn:Place.
  - destruct (place_nodes_sound _ _ _ _ Place) as [Len Layout]. split; [exact Len|].
    apply (physical_permutation E bs _ _ P). exact (proj1 (layout_placement _ _ _ Dis) Layout).
  - intros (ps & Len & Layout). apply (proj1 (packing_exact _ _ _ Dis) Place).
    exists ps. split; [exact Len|]. exact (physical_permutation _ _ _ _ (Permutation_sym P) Layout).
Qed.

Theorem subtract_image : forall E low under pre post im sc env M n a b t u d h V m R D x y,
  read_image E low under (pre ++ enc_expression D y :: post) im = true ->
  In (enc_expression R x) (pre ++ enc_expression D y :: post) ->
  forallb (accommodates E) (donor_blocks pre im D) = true ->
  table_holds index_domain index_less M a t -> table_holds index_domain index_less M b u ->
  below n M -> below m V -> rows t = enc_terms R -> rows u = enc_terms D ->
  lookup d V = Some (Cell h (VMap None (RInt (KU 32)) (RInt (KI 128)) (enc_terms D))) ->
  let f := donor_map pre im D u in
  let reserve := enclosing pre im D in
  wp (copy_local E a)
    (fun s r => exists t',
      r = RVal (VObj s_table [(s_root,owner_of t')]) /\ copy_of t t' /\ rows t' = enc_terms R /\
      copy_space E im (length (cells t')) /\
      place_nodes E (map f (cells u) ++ reserve) (length (cells t')) =
        place_nodes E (allocations im) (length (cells t')) /\
      copy_result E reserve sc env n f b d h u V m R D x y t' s)
    (fun s e => memory s = M /\ only_allocation e) (State M n).
Proof.
  intros E low under pre post im sc env M n a b t u d h V m R D x y Read Left Ready T U B BV Rows Donor Lookup f reserve.
  destruct (image_table _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m Read Ready U B Donor Lookup) as [Rep [All P]].
  destruct (expression_image _ _ _ _ _ _ _ _ Read) as [Good [Y _]].
  destruct (image_storage _ _ _ _ _ Read) as [Written _].
  rewrite Forall_forall in Written.
  destruct (expression_written _ _ _ _ (Written _ Left)) as [Fit X].
  eapply wp_mono; [exact (copy_automatic E reserve sc env f M n a b t u d h V m R D x y
    T Rep All BV Rows Fit Donor Good X Y)| |].
  - intros s r (t' & Result & Copy & Terms & Managed). exists t'.
    split; [exact Result|]. split; [exact Copy|]. split; [exact Terms|].
    split; [exact (image_space E _ im _ All P)|].
    split; [exact (packing_permutation _ E _ _ P)|exact Managed].
  - intros s e Bad. exact Bad.
Qed.

(* Cheap sufficient and necessary storage bounds before running the
   copy constructor. Holes may suffice when the aligned suffix does
   not. Only the exact packing search decides those cases. *)
From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxRepresentation NativeKernelOrderedTableStorage NativeKernelSubscriptReplay
  NativeKernelSubscriptAllocation NativeKernelNodeSearch NativeKernelNodePacking
  NativeKernelPhysicalNodes.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition high_water (bs : list block) :=
  fold_right (fun b n => Z.max (block_end b) n) 0 bs.

Lemma watermark_bounds : forall bs,
  0 <= high_water bs /\ forall b, In b bs -> block_end b <= high_water bs.
Proof.
  induction bs as [|a bs [Nonneg All]].
  - split; [apply Z.le_refl|intros b Empty; contradiction].
  - change (high_water (a :: bs)) with (Z.max (block_end a) (high_water bs)).
    split; [lia|]. intros b [<-|Member].
    + apply Z.le_max_l.
    + eapply Z.le_trans; [exact (All b Member)|apply Z.le_max_r].
Qed.

Definition node_size_ok E :=
  node_members E (RInt (KU 32)) (RInt (KI 128)) <= bytes (node_request E).

Lemma end_slot : forall E bs p,
  node_size_ok E -> high_water bs <= p -> (aligned (node_request E) | p) ->
  p + bytes (node_request E) <= size_max + 1 -> room_for E bs p = true.
Proof.
  intros E bs p Fit Past Align Hi. destruct (watermark_bounds bs) as [Lo All].
  unfold room_for, available. rewrite !andb_true_iff, !Z.leb_le, Z.eqb_eq.
  split.
  - split; [exact (conj (conj Fit (Z.le_trans _ _ _ Lo Past)) Hi)|].
    apply Z.mod_divide; [pose proof (node_alignment E); lia|exact Align].
  - rewrite forallb_forall. intros b Member. apply orb_true_iff. right.
    apply Z.leb_le. exact (Z.le_trans _ _ _ (All b Member) Past).
Qed.

Lemma suffix_slots : forall count E bs p,
  node_size_ok E -> high_water bs <= p -> (aligned (node_request E) | p) ->
  p + Z.of_nat count * bytes (node_request E) <= size_max + 1 ->
  space_for E bs count.
Proof.
  induction count as [|count IH]; intros E bs p Fit Past Align Limit; [exact I|].
  pose proof (node_bytes E (RInt (KU 32)) (RInt (KI 128))) as Minimum.
  unfold node_size_ok in Fit. rewrite Nat2Z.inj_succ in Limit.
  assert (More : 0 <= Z.of_nat count * bytes (node_request E)) by (apply Z.mul_nonneg_nonneg; lia).
  exists p. split; [apply end_slot; try assumption; nia|].
  apply (IH E _ (p + bytes (node_request E)) Fit).
  - change (Z.max (p + bytes (node_request E)) (high_water bs) <= p + bytes (node_request E)).
    apply Z.max_lub; lia.
  - apply Z.divide_add_r; [exact Align|apply object_multiple].
  - nia.
Qed.

Definition suffix_check E bs count :=
  match count with
  | O => true
  | S _ =>
      let r := node_request E in
      (node_members E (RInt (KU 32)) (RInt (KI 128)) <=? bytes r) &&
      (align_up (high_water bs) (aligned r) + Z.of_nat count * bytes r <=? size_max + 1)
  end.

Theorem suffix_capacity : forall E bs count, suffix_check E bs count = true ->
  exists ps, place_nodes E bs count = Some ps.
Proof.
  intros E bs [|count] Check; [now exists []|].
  apply andb_true_iff in Check as [Size End]. apply Z.leb_le in Size, End.
  destruct (align_up_spec (high_water bs) _ (node_alignment E)) as [High Aligned].
  apply place_nodes_complete. exact (suffix_slots _ _ _ _ Size High Aligned End).
Qed.

Lemma node_total : forall E ps bs,
  total (map (node_at E) ps ++ bs) =
    Z.of_nat (length ps) * bytes (node_request E) + total bs.
Proof.
  intros E ps bs. induction ps as [|p ps IH]; [reflexivity|].
  change (bytes (node_request E) + total (map (node_at E) ps ++ bs) =
    Z.of_nat (S (length ps)) * bytes (node_request E) + total bs).
  rewrite IH, Nat2Z.inj_succ. ring.
Qed.

Theorem capacity_exhausted : forall E bs count, disjoint bs ->
  size_max + 1 < Z.of_nat count * bytes (node_request E) + total bs ->
  place_nodes E bs count = None.
Proof.
  intros E bs count Dis Limit. apply (proj2 (packing_exact E bs count Dis)).
  intros (ps & Len & Together & _). pose proof (disjoint_total _ Together) as Room.
  rewrite node_total, Len in Room. lia.
Qed.

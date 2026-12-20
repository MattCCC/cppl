From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxPlatform NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeCxxRepresentation
  NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeWideSubtract.
From CppL Require Import NativeKernelBufferPointers.
From CppL Require Import NativeKernelImageStorage NativeKernelSubscriptAllocation NativeKernelBufferIndex.
From CppL Require Import NativeKernelBufferRange NativeKernelNodeSearch NativeKernelNodePacking.
Import ListNotations.
Local Open Scope Z_scope.

(* Include the end of the null byte when enumerating starts.  Zero
   alone is a valid boundary for generic blocks, but not a live array. *)
Definition array_starts E t bs :=
  map (fun x => align_up x (object_alignment E t)) (boundaries (Block 0 1 :: bs)).

Definition candidate_ok E t cap bs p :=
  (0 <? p) && (p mod object_alignment E t =? 0) &&
  (element_at E t p cap <=? size_max) && room_between (array_region E t p cap) bs.

Theorem candidate_check : forall E t p cap bs,
  array_check E t p cap bs = true <->
  candidate_ok E t cap bs p = true /\ disjoint bs.
Proof.
  intros. unfold array_check, candidate_ok. cbn [scan_blocks].
  rewrite !andb_true_iff, scan_exact. tauto.
Qed.

Theorem starts_count : forall E t bs, length (array_starts E t bs) = S (S (length bs)).
Proof. intros. unfold array_starts, boundaries. rewrite length_map. cbn [length map]. now rewrite length_map. Qed.

Theorem candidate_earlier : forall E t cap bs p,
  candidate_ok E t cap bs p = true ->
  exists q, In q (array_starts E t bs) /\ q <= p /\ candidate_ok E t cap bs q = true.
Proof.
  intros * Valid. unfold candidate_ok, room_between in Valid.
  rewrite !andb_true_iff, Z.ltb_lt, Z.eqb_eq, !Z.leb_le in Valid.
  destruct Valid as [[[P Align] End] [[[[Lo Small] Diff] Hi] Clear]].
  cbn [array_region base extent] in Lo, Small, Diff, Hi.
  destruct (object_aligned E t) as [k [K Eq]].
  assert (Pos : 0 < object_alignment E t) by (rewrite Eq;apply Z.pow_pos_nonneg;lia).
  apply Z.mod_divide in Align; [|lia].
  destruct (predecessor_boundary (Block 0 1 :: bs) p ltac:(lia)) as (x & X & Bounds & Last).
  assert (Nonzero : 1 <= x) by (exact (Last (Block 0 1) (or_introl eq_refl) ltac:(change (1 <= p);lia))).
  pose (q := align_up x (object_alignment E t)).
  assert (L : x <= q /\ (object_alignment E t | q)) by (apply align_up_spec;assumption).
  assert (U : q <= p) by (apply least_alignment;[exact Pos|lia|exact Align]).
  exists q. split;[unfold array_starts;apply in_map_iff;exists x;split;[reflexivity|exact X]|].
  split;[exact U|]. unfold candidate_ok, room_between, element_at.
  cbn [array_region base extent]. unfold element_at in End.
  rewrite !andb_true_iff, Z.ltb_lt, Z.eqb_eq, !Z.leb_le, Z.mod_divide by lia.
  split;[split;[split;[lia|exact (proj2 L)]|lia]|].
  split;[repeat split;lia|]. apply forallb_forall. intros b I.
  pose proof (proj1 (forallb_forall _ _) Clear b I) as G.
  unfold separate in *. cbn [array_region base extent] in G |- *.
  rewrite orb_true_iff, !Z.leb_le in G |- *.
  destruct G as [Earlier|Previous];[left;lia|right].
  pose proof (Last b (or_intror I) Previous) as Prior. unfold block_end in Prior. lia.
Qed.

Definition pick_array E t cap bs :=
  find (candidate_ok E t cap bs) (array_starts E t bs).

Theorem pick_valid : forall E t cap bs p, disjoint bs ->
  pick_array E t cap bs = Some p -> array_check E t p cap bs = true.
Proof.
  intros * D Pick. apply find_some in Pick as [_ C]. apply candidate_check. exact (conj C D).
Qed.

Theorem pick_exhausted : forall E t cap bs, disjoint bs ->
  (pick_array E t cap bs = None <->
   ~exists p, live_array E t p cap /\ disjoint (array_region E t p cap :: bs)).
Proof.
  intros * D. split.
  - intros Missing [p Good].
    pose proof (proj2 (array_check_exact _ _ _ _ _) Good) as A.
    destruct (candidate_earlier _ _ _ _ _ (proj1 (proj1 (candidate_check _ _ _ _ _) A)))
      as (q & I & _ & Valid).
    unfold pick_array in Missing. pose proof (find_none _ _ Missing q I) as Absent. congruence.
  - intro No. destruct (pick_array E t cap bs) as [p|] eqn:Pick;[|reflexivity].
    exfalso. apply No. exists p. apply array_check_exact. exact (pick_valid _ _ _ _ _ D Pick).
Qed.

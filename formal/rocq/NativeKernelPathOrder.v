(* Two reads into the same object either have an ancestor in
   common at one of their endpoints or select disjoint intervals.
   The same order argument applies between distinct live heap cells. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeCxxRepresentation NativeKernelMemoryImage NativeKernelInteriorLayout
  NativeKernelSiblingOrder NativeKernelStackOwners NativeKernelImageSlices NativeKernelBorrowedWindow.
Import ListNotations.
Local Open Scope nat_scope.

Definition apart_paths (p q : list step) :=
  (forall rest, p <> q ++ rest) /\ (forall rest, q <> p ++ rest).

Lemma apart_tail : forall st p q, apart_paths (st::p) (st::q) -> apart_paths p q.
Proof.
  intros * [L H]. split; intros rest Eq; subst.
  - exact (L rest eq_refl).
  - exact (H rest eq_refl).
Qed.

Section Intervals.
Variables (under : sym -> ikind) (blocks : bool).

Lemma path_bound : forall p v x, path_get p v = Some x ->
  span blocks (path_prefix under p v) + width_at under blocks x <= width_at under blocks v.
Proof. intros. eapply inside_layout. now apply locate_path. Qed.

Theorem path_order : forall p q v x y, path_get p v = Some x -> path_get q v = Some y ->
  apart_paths p q ->
  span blocks (path_prefix under p v) + width_at under blocks x <= span blocks (path_prefix under q v) \/
  span blocks (path_prefix under q v) + width_at under blocks y <= span blocks (path_prefix under p v).
Proof.
  induction p as [|s p IH]; intros q v x y L H Apart.
  - exact (False_rect _ (proj2 Apart q eq_refl)).
  - destruct q as [|t q]; [exact (False_rect _ (proj1 Apart (s::p) eq_refl))|].
    cbn [path_get path_prefix] in L,H |- *.
    destruct (step_get s v) as [a|] eqn:A; [|discriminate].
    destruct (step_get t v) as [b|] eqn:B; [|discriminate].
    rewrite !span_add.
    destruct (step_order under blocks _ _ _ _ _ A B) as [->|Separated].
    + rewrite A in B. injection B as <-. specialize (IH q a x y L H (apart_tail _ _ _ Apart)). lia.
    + pose proof (path_bound _ _ _ L). pose proof (path_bound _ _ _ H). lia.
Qed.

Definition owner_span vs :=
  if blocks then block_count vs else scalar_count under vs.

Lemma owner_cons : forall x vs,
  owner_span (x::vs) = width_at under blocks x + owner_span vs.
Proof.
  intros. unfold owner_span, width_at. destruct blocks;
    cbn [span layout_of fields_at needs_at scalar_count block_count flat_map]; apply length_app.
Qed.

Theorem root_order : forall M i j c d, lookup i M = Some c -> lookup j M = Some d -> i <> j ->
  owner_span (before_cell i M) + width_at under blocks (contents c) <= owner_span (before_cell j M) \/
  owner_span (before_cell j M) + width_at under blocks (contents d) <= owner_span (before_cell i M).
Proof.
  induction M as [|[a entry] M IH]; intros i j c d L H Ne; [discriminate|].
  cbn [lookup before_cell] in L,H |- *.
  destruct (i =? a) eqn:I, (j =? a) eqn:J.
  - apply Nat.eqb_eq in I,J. congruence.
  - injection L as <-. left. rewrite owner_cons. assert (owner_span [] = 0) by (unfold owner_span; destruct blocks; reflexivity). lia.
  - injection H as <-. right. rewrite owner_cons. assert (owner_span [] = 0) by (unfold owner_span; destruct blocks; reflexivity). lia.
  - rewrite !owner_cons. specialize (IH i j c d L H Ne). lia.
Qed.

Definition position (pos : nat * nat) := if blocks then snd pos else fst pos.

Lemma field_position : forall pre p v,
  position (field_offsets under pre p v) = owner_span pre + span blocks (path_prefix under p v).
Proof. unfold position, owner_span. destruct blocks; reflexivity. Qed.

Theorem borrowed_order : forall V p q x y l r,
  fetch V p = Some x -> fetch V q = Some y ->
  borrowed_offsets under V p = Some l -> borrowed_offsets under V q = Some r ->
  (root p = root q -> apart_paths (path p) (path q)) ->
  position l + width_at under blocks x <= position r \/
  position r + width_at under blocks y <= position l.
Proof.
  intros * L H A B Paths. unfold fetch in L,H. unfold borrowed_offsets in A,B.
  destruct (lookup (root p) V) as [c|] eqn:C; [|discriminate].
  destruct (lookup (root q) V) as [d|] eqn:D; [|discriminate].
  destruct (current p c), (current q d); try discriminate.
  rewrite L in A. rewrite H in B. injection A as <-. injection B as <-.
  rewrite !field_position. destruct (Nat.eq_dec (root p) (root q)) as [Eq|Ne].
  - specialize (Paths Eq). rewrite Eq in C |- *. rewrite C in D. injection D as <-.
    pose proof (path_order _ _ _ _ _ L H Paths). lia.
  - pose proof (root_order _ _ _ _ _ C D Ne).
    pose proof (path_bound _ _ _ L). pose proof (path_bound _ _ _ H). lia.
Qed.
End Intervals.

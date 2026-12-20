From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeKernelOrderedTable NativeWideSubtract NativeX86Wide NativeX86Linear
  NativeWideMemory NativeKernelWalkLinks NativeKernelWalkDispatch NativeKernelWalkFrame
  NativeKernelWalkRowFrame NativeKernelWalkDecode NativeKernelWalkReplies.
Import ListNotations.
Local Open Scope Z_scope.

(* Eight aligned words cover each live node, including links, flags and padding. *)
Definition word_slots : list Z := [0;8;16;24;32;40;48;56].

Theorem slots_exact : forall i, In i word_slots <-> 0 <= i < 64 /\ (8 | i).
Proof.
  intro i. unfold word_slots. simpl. split.
  - intros H. repeat destruct H as [<-|H]; try contradiction; split; try lia;
      apply Z.mod_divide; reflexivity || lia.
  - intros [B [k E]]. lia.
Qed.

Definition match_words (m n : bank) p :=
  forallb (fun i => Z.eqb (n (p+i)) (m (p+i))) word_slots.

Theorem match_words_exact : forall m n p,
  match_words m n p = true <-> same_node_words m n p.
Proof.
  intros. unfold match_words. rewrite forallb_forall. split.
  - intros F i B D. exact (proj1 (Z.eqb_eq _ _) (F i (proj2 (slots_exact i) (conj B D)))).
  - intros F i I. apply Z.eqb_eq. apply slots_exact in I. exact (F i (proj1 I) (proj2 I)).
Qed.

Definition check_extent p :=
  (0 <? p) && (p+64 <=? radix) && (p mod 16 =? 0).

Theorem check_extent_exact : forall p, check_extent p = true <-> node_extent p.
Proof.
  intro. unfold check_extent, node_extent.
  rewrite !andb_true_iff, Z.ltb_lt, Z.leb_le, Z.eqb_eq, Z.mod_divide by lia. tauto.
Qed.

Definition frame_check m n place t :=
  forallb (fun p => negb (check_extent p) || match_words m n p) (tree_order place t).

Theorem frame_check_exact : forall m n place t,
  frame_check m n place t = true <-> node_frame m n place t.
Proof.
  intros. unfold frame_check. rewrite forallb_forall. split.
  - intros F p I E. specialize (F p I). rewrite (proj2 (check_extent_exact p) E) in F.
    exact (proj1 (match_words_exact m n p) F).
  - intros F p I. destruct (check_extent p) eqn:E;[|reflexivity].
    exact (proj2 (match_words_exact m n p) (F p I (proj1 (check_extent_exact p) E))).
Qed.

Theorem checked_links : forall m n place t up,
  linked_tree m place up t -> frame_check m n place t = true ->
  linked_tree n place up t.
Proof.
  intros * T F. exact (links_frame _ _ _ _ _ T (proj1 (frame_check_exact _ _ _ _) F)).
Qed.

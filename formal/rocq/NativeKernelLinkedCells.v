(* The old cells are aligned by their positions in the surviving suffix. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxFrames NativeCxxOperands NativeKernelCallerLifetime NativeKernelCallerHistory.
From CppL Require Import NativeKernelCallerInstruction NativeKernelCallerReplay.
From CppL Require Import NativeKernelCallerStackEffect NativeKernelCallerGenerations.
From CppL Require Import NativeKernelStackOwners NativeKernelSubtractionInputs.
From CppL Require Import NativeKernelBoundaryKeys.
Import ListNotations.
Local Open Scope nat_scope.

Definition cell_advances (x y : nat * cell) :=
  fst x = fst y /\ generation (snd x) <= generation (snd y).

Definition linked_cells := Forall2 cell_advances.

Definition inherited s t := old_part (next s) (memory t).
Definition retiring s t := length (memory s) - length (inherited s t).
Definition kept_part s t := skipn (retiring s t) (memory s).
Definition removed_part s t := firstn (retiring s t) (memory s).

Lemma stack_member_lookup : forall M n a c, stacked n M -> In (a,c) M ->
  lookup a M = Some c.
Proof.
  induction M as [|[key d] tail IH];intros n a c Live Hit;[contradiction|].
  destruct Live as [Hi Below]. cbn [lookup]. destruct Hit as [Eq|Member].
  - injection Eq as -> ->. now rewrite Nat.eqb_refl.
  - pose proof (stacked_member _ _ _ _ Below Member) as Bound.
    rewrite (proj2 (Nat.eqb_neq a key) ltac:(lia)). exact (IH _ _ _ Below Member).
Qed.

Lemma linked_cells_keys : forall xs ys, linked_cells xs ys -> map fst xs = map fst ys.
Proof.
  intros * Linked. induction Linked as [|x y xs ys [Eq Gen] More IH];[reflexivity|].
  cbn [map]. now rewrite Eq,IH.
Qed.

Lemma linked_cells_size : forall xs ys, linked_cells xs ys -> length xs = length ys.
Proof.
  intros * Linked. pose proof (f_equal (@length nat) (linked_cells_keys _ _ Linked)) as Eq.
  now rewrite !length_map in Eq.
Qed.

Theorem linked_cells_intro : forall xs ys, map fst xs = map fst ys ->
  (forall a c d, In (a,c) xs -> In (a,d) ys -> generation c <= generation d) ->
  linked_cells xs ys.
Proof.
  induction xs as [|[a c] xs IH];intros [|[b d] ys] Eq Agree;try discriminate; [constructor|].
  cbn [map fst] in Eq. injection Eq as <- Tail. constructor.
  - split;[reflexivity|]. exact (Agree a c d (or_introl eq_refl) (or_introl eq_refl)).
  - apply IH;[exact Tail|]. intros k x y A B. exact (Agree k x y (or_intror A) (or_intror B)).
Qed.

Theorem boundary_old_keys : forall s t, live s -> history s t ->
  map fst (kept_part s t) = map fst (inherited s t).
Proof.
  intros * Live Run. destruct (history_suffix _ _ Live Run) as [removed Eq].
  change (map fst (memory s) = removed ++ map fst (inherited s t)) in Eq.
  assert (Len : retiring s t = length removed).
  { unfold retiring. pose proof (f_equal (@length nat) Eq) as Size.
    rewrite length_app,!length_map in Size. lia. }
  unfold kept_part. rewrite Len,<- skipn_map,Eq,skipn_app,skipn_all,Nat.sub_diag.
  reflexivity.
Qed.

Theorem kept_part_split : forall s t, memory s = removed_part s t ++ kept_part s t.
Proof. intros. symmetry. apply firstn_skipn. Qed.

Theorem inheritance_lookup : forall s t a c,
  live t -> In (a,c) (inherited s t) -> a < next s /\ lookup a (memory t) = Some c.
Proof.
  intros * Live Hit. apply filter_In in Hit as [Member Bound]. split.
  - now apply Nat.ltb_lt.
  - exact (stack_member_lookup _ _ _ _ Live Member).
Qed.

Theorem boundary_links : forall s t, live s -> history s t ->
  linked_cells (kept_part s t) (inherited s t).
Proof.
  intros * Live Run. apply linked_cells_intro;[exact (boundary_old_keys _ _ Live Run)|].
  intros a c d Kept New. destruct (history_progress _ _ Run Live) as (Clock & Now & Grow).
  destruct (inheritance_lookup _ _ _ _ Now New) as [Bound At].
  destruct (Grow _ _ Bound At) as (x & Before & Le).
  assert (Member : In (a,c) (memory s)).
  { rewrite (kept_part_split s t). apply in_or_app. now right. }
  rewrite (stack_member_lookup _ _ _ _ Live Member) in Before. now injection Before as <-.
Qed.

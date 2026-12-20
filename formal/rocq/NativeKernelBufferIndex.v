From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxPlatform NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeCxxRepresentation
  NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeWideSubtract.
From CppL Require Import NativeKernelBufferPointers.
Import ListNotations.
Local Open Scope Z_scope.

(* Machine addresses alone do not authorize a read.  A successful
   lookup also needs an exact element boundary in the live prefix. *)
Definition buffer_index E t p count a :=
  let width := object_size E t in
  if (p <=? a) && (a <? element_at E t p count) &&
     ((a-p) mod width =? 0) then Some (Z.to_nat ((a-p)/width)) else None.

Theorem index_exact : forall E t p count a i,
  buffer_index E t p count a = Some i <->
  (i < count)%nat /\ a = element_at E t p i.
Proof.
  intros. unfold buffer_index. pose proof (object_positive E t) as Positive.
  split.
  - destruct (_ && _) eqn:B;[|discriminate]. intros Eq. injection Eq as <-.
    rewrite !andb_true_iff, Z.leb_le, Z.ltb_lt, Z.eqb_eq in B.
    destruct B as [[Lo Hi] Mod].
    pose proof (Z.div_mod (a-p) (object_size E t) ltac:(lia)) as Div.
    assert (Q : 0 <= (a-p)/object_size E t) by (apply Z.div_pos;lia).
    split.
    + destruct (Nat.lt_ge_cases (Z.to_nat ((a-p)/object_size E t)) count) as [L|G];[exact L|].
      pose proof (proj2 (stride_index E t _ _) G) as Order.
      unfold element_at in Hi. unfold stride in Order, Hi. rewrite Z2Nat.id in Order by lia. nia.
    + unfold element_at, stride. rewrite Z2Nat.id by lia. nia.
  - intros [I ->]. assert (Span : p <= element_at E t p i < element_at E t p count).
    { pose proof (stride_nonnegative E t i). pose proof (stride_disjoint E t p i count I).
      unfold element_at in *. lia. }
    replace (element_at E t p i - p) with (Z.of_nat i * object_size E t)
      by (unfold element_at, stride;ring).
    rewrite Z.mod_mul, Z.div_mul by lia.
    rewrite (proj2 (Z.leb_le _ _) (proj1 Span)), (proj2 (Z.ltb_lt _ _) (proj2 Span)),
      Nat2Z.id. reflexivity.
Qed.

Definition read_live E t p (xs : list value) a :=
  match buffer_index E t p (length xs) a with
  | Some i => nth_error xs i
  | None => None
  end.

Theorem read_live_exact : forall E t p xs a v,
  read_live E t p xs a = Some v <->
  exists i, a = element_at E t p i /\ nth_error xs i = Some v.
Proof.
  intros. unfold read_live. split.
  - destruct (buffer_index _ _ _ _ _) as [i|] eqn:Index;[|discriminate].
    intros H. exact (ex_intro _ i (conj (proj2 (proj1 (index_exact _ _ _ _ _ _) Index)) H)).
  - intros (i & A & Item). assert (B : (i < length xs)%nat).
    { apply nth_error_Some. rewrite Item. discriminate. }
    rewrite (proj2 (index_exact _ _ _ _ _ _) (conj B A)). exact Item.
Qed.

Theorem read_at_slot : forall E t p xs i,
  read_live E t p xs (element_at E t p i) = nth_error xs i.
Proof.
  intros. unfold read_live. destruct (Nat.lt_ge_cases i (length xs)) as [L|G].
  - rewrite (proj2 (index_exact E t p (length xs) _ i) (conj L eq_refl)). reflexivity.
  - rewrite (proj2 (nth_error_None xs i) G).
    destruct (buffer_index _ _ _ _ _) as [j|] eqn:J;[|reflexivity].
    destruct (proj1 (index_exact _ _ _ _ _ _) J) as [B Eq].
    pose proof (stride_disjoint E t p j i ltac:(lia)). pose proof (object_positive E t). lia.
Qed.

Theorem spare_inaccessible : forall E t p xs a,
  element_at E t p (length xs) <= a -> read_live E t p xs a = None.
Proof.
  intros. unfold read_live, buffer_index. rewrite (proj2 (Z.ltb_ge _ _) H), andb_false_r. reflexivity.
Qed.

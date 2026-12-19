(* Check precisely the observed roots in argument order. Two distinct
   roots with equal contents retain two sets of allocations. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import Certificate NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeCxxPlatform NativeCxxRepresentation NativeKernelObjects NativeKernelLinearState
  NativeKernelOwnerStorage NativeKernelImageStorage NativeKernelExpressionRead
  NativeKernelExpressionImage NativeKernelExpressionOwners.
Import ListNotations.
Local Open Scope nat_scope.

Definition ordered_expression v :=
  match read_expression v with
  | Some (D,y) =>
      if Certificate.increasing (map fst D) then Some (D,y) else None
  | None => None
  end.

Lemma ordered_expression_exact : forall v D y,
  ordered_expression v = Some (D,y) <-> v = enc_expression D y /\ increasing D.
Proof.
  intros v D y. unfold ordered_expression. split.
  - destruct (read_expression v) as [[R x]|] eqn:Read; [|discriminate].
    destruct (Certificate.increasing _) eqn:Order; [|discriminate].
    intros H. injection H as -> ->. apply read_expression_exact in Read.
    exact (conj Read (proj1 (increasing_keys _) Order)).
  - intros [-> Sorted]. rewrite read_expression_complete, (proj2 (increasing_keys _) Sorted).
    reflexivity.
Qed.

Definition scan_operands E low under im M a b :=
  match inspect_root M a, inspect_root M b with
  | Some (v,left_value), Some (w,right_value) =>
      if read_image E low under (operand_owners a b v w) im then
        match ordered_expression left_value, ordered_expression right_value with
        | Some lhs, Some rhs => Some (lhs,rhs)
        | _, _ => None
        end
      else None
  | _, _ => None
  end.

Theorem scan_operands_exact : forall E low under im M a b R x D y,
  scan_operands E low under im M a b = Some ((R,x),(D,y)) <->
  increasing R /\ increasing D /\
  exists v w, inspect_root M a = Some (v,enc_expression R x) /\
              inspect_root M b = Some (w,enc_expression D y) /\
              read_image E low under (operand_owners a b v w) im = true.
Proof.
  intros E low under im M a b R x D y. unfold scan_operands. split.
  - destruct (inspect_root M a) as [[v l]|] eqn:L; [|discriminate].
    destruct (inspect_root M b) as [[w r]|] eqn:H; [|discriminate].
    destruct (read_image _ _ _ _ _) eqn:I; [|discriminate].
    destruct (ordered_expression l) as [[A i]|] eqn:Left; [|discriminate].
    destruct (ordered_expression r) as [[B j]|] eqn:Right; [|discriminate].
    intros Match. injection Match as -> -> -> ->.
    apply ordered_expression_exact in Left as [-> Sorted].
    apply ordered_expression_exact in Right as [-> Next].
    split; [exact Sorted|]. split; [exact Next|]. exists v,w. auto.
  - intros [Sorted [Next (v & w & -> & -> & I)]].
    rewrite I, (proj2 (ordered_expression_exact _ _ _) (conj eq_refl Sorted)),
      (proj2 (ordered_expression_exact _ _ _) (conj eq_refl Next)). reflexivity.
Qed.

Definition readable_operand M a R x :=
  inspect_expression M a = Some (R,x) /\ rows_fit R /\ increasing R /\ fits_wide x.

Lemma owner_operand : forall low under M a v R x,
  written low under v -> inspect_root M a = Some (v,enc_expression R x) ->
  increasing R -> readable_operand M a R x.
Proof.
  intros low under M a v R x W Read Order.
  destruct (root_value _ _ _ _ low under Read) as [G [Bytes _]].
  destruct (expression_written _ _ _ _ (Bytes W)) as [Fit X].
  split; [now apply inspect_expression_exact|auto].
Qed.

Theorem scan_operands_sound : forall E low under im M a b R x D y,
  scan_operands E low under im M a b = Some ((R,x),(D,y)) ->
  readable_operand M a R x /\ readable_operand M b D y /\ disjoint (allocations im).
Proof.
  intros E low under im M a b R x D y Scan.
  apply scan_operands_exact in Scan as (I & J & v & w & L & H & Image).
  destruct (image_storage _ _ _ _ _ Image) as [Bytes [Dis _]].
  destruct (root_members _ _ _ _ _ _ _ L H) as [Left Right]. rewrite Forall_forall in Bytes.
  split; [exact (owner_operand _ _ _ _ _ _ _ (Bytes _ Left) L I)|].
  exact (conj (owner_operand _ _ _ _ _ _ _ (Bytes _ Right) H J) Dis).
Qed.

Example distinct_roots_kept : forall p q v, root p <> root q ->
  operand_owners (RLoc p) (RLoc q) v v = [v;v].
Proof. intros. unfold operand_owners, common_root. now rewrite (proj2 (Nat.eqb_neq _ _) H). Qed.

Example moved_right_refused : forall E low under im M a p,
  scan_operands E low under im M a (RMove p) = None.
Proof. intros. unfold scan_operands. destruct (inspect_root M a) as [[v w]|]; reflexivity. Qed.

Example duplicate_row_refused : forall i x y k,
  ordered_expression (enc_expression [(i,x);(i,y)] k) = None.
Proof.
  intros. unfold ordered_expression. rewrite read_expression_complete.
  change ((if (i <? i) && true then Some ([(i,x);(i,y)],k) else None) = None).
  now rewrite Nat.ltb_irrefl.
Qed.

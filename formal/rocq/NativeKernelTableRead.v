(* Validate a tree against the rows already decoded from an expression.
   Its key domain and strict order follow from the operand scan. *)
From Stdlib Require Import List Arith Bool Sorting.Sorted ZArith Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic NativeCxxHeapLogic
  NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelOrderedTable
  NativeKernelOrderedTableHistory NativeKernelExpressionRead NativeKernelTreeRead.
Import ListNotations.
Local Open Scope nat_scope.

Fixpoint height_check t :=
  match t with
  | Leaf => true
  | Branch l _ _ _ h r =>
    (height_check l && height_check r &&
     (h =? 1 + Z.max (depth l) (depth r)) &&
     (-1 <=? depth l - depth r) && (depth l - depth r <=? 1) &&
     (h <? 2 ^ 31))%Z
  end.

Lemma height_check_exact : forall t, height_check t = true <-> balanced t.
Proof.
  induction t; cbn [height_check balanced]; [tauto|].
  rewrite !andb_true_iff, IHt1, IHt2, Z.eqb_eq, !Z.leb_le, Z.ltb_lt. tauto.
Qed.

Definition unique_cells xs :=
  if list_eq_dec Nat.eq_dec (nodup Nat.eq_dec xs) xs then true else false.

Lemma unique_cells_exact : forall xs, unique_cells xs = true <-> NoDup xs.
Proof.
  intros xs. unfold unique_cells. destruct (list_eq_dec _ _ _) as [Same|Bad].
  - split; [intros; rewrite <- Same; apply NoDup_nodup|reflexivity].
  - split; [discriminate|intros H; exfalso; apply Bad, nodup_fixed_point, H].
Qed.

Definition term_dec (x y : nat * Z) : {x = y} + {x <> y}.
Proof. decide equality; [apply Z.eq_dec|apply Nat.eq_dec]. Defined.

Definition same_terms t D :=
  match read_terms (rows t) with
  | Some R => if list_eq_dec term_dec R D then true else false
  | None => false
  end.

Lemma same_terms_exact : forall t D, same_terms t D = true <-> rows t = enc_terms D.
Proof.
  intros t D. unfold same_terms. split.
  - destruct (read_terms _) as [R|] eqn:Read; [|discriminate].
    destruct (list_eq_dec _ _ _) as [->|]; [intros; now apply read_terms_sound|discriminate].
  - intros ->. rewrite read_terms_complete. destruct (list_eq_dec _ _ _); congruence.
Qed.

Lemma scanned_keys : forall D, rows_fit D ->
  Forall (fun row => index_domain (fst row)) (enc_terms D).
Proof.
  induction D as [|[k x] tail IH]; [constructor|]. intros [[Fit _] Rest].
  constructor; [|now apply IH]. exists (Z.of_nat k). split; [reflexivity|].
  cbn [in_kind]. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. exact (conj (Nat2Z.is_nonneg k) Fit).
Qed.

Lemma scanned_order : forall D, increasing D ->
  StronglySorted (fun x y => index_less (fst x) (fst y) = true) (enc_terms D).
Proof.
  induction D as [|[k x] tail IH]; [constructor|]. intros Sorted.
  apply StronglySorted_inv in Sorted as [Rest Larger]. constructor; [exact (IH Rest)|].
  apply Forall_forall. intros row H.
  apply in_map_iff in H as [[i y] [<- Member]].
  apply Forall_forall with (x:=(i,y)) in Larger; [|exact Member].
  change ((Z.of_nat k <? Z.of_nat i)%Z = true).
  apply Z.ltb_lt, Nat2Z.inj_lt. exact Larger.
Qed.

Definition read_table M a D :=
  match read_tree M a (length D) with
  | Some t =>
    if unique_cells (a :: cells t) && height_check t && same_terms t D
    then Some t else None
  | None => None
  end.

Theorem read_table_exact : forall M a D t,
  rows_fit D -> increasing D ->
  (read_table M a D = Some t <->
   table_holds index_domain index_less M a t /\ rows t = enc_terms D).
Proof.
  intros M a D t Fit Order. unfold read_table. split.
  - destruct (read_tree _ _ _) as [u|] eqn:Tree; [|discriminate].
    destruct (_ && _)%bool eqn:Checks; [|discriminate]. intros Result. injection Result as ->.
    rewrite !andb_true_iff, unique_cells_exact, height_check_exact, same_terms_exact in Checks.
    destruct Checks as [[Owned Height] Rows]. apply read_tree_exact in Tree as [Obj [Nodes _]].
    split; [|exact Rows]. constructor; try assumption.
    + rewrite Rows. now apply scanned_keys.
    + rewrite Rows. now apply StronglySorted_Sorted, scanned_order.
  - intros [[Obj Nodes Owned Keys Sorted Balance] Rows].
    assert (Tree : read_tree M a (length D) = Some t).
    { apply read_tree_exact. split; [exact Obj|]. split; [exact Nodes|].
      rewrite cells_length, Rows. unfold enc_terms. apply length_map. }
    rewrite Tree, (proj2 (unique_cells_exact _) Owned),
      (proj2 (height_check_exact _) Balance), (proj2 (same_terms_exact _ _) Rows).
    reflexivity.
Qed.

Definition clock_check n (M : heap) := forallb (fun entry => fst entry <? n) M.

Lemma clock_check_exact : forall M n, clock_check n M = true <-> below n M.
Proof.
  induction M as [|[a c] M IH]; intros n.
  - split; [intros; apply below_nil|reflexivity].
  - unfold clock_check in *. cbn [forallb fst].
    rewrite andb_true_iff, Nat.ltb_lt, IH. split.
    + intros [H T]. now apply below_cons.
    + intros B. assert (Lt : a < n) by (apply (B a c); apply lookup_cons_eq).
      split; [exact Lt|]. intros i u L. destruct (Nat.eq_dec i a) as [->|Ne]; [exact Lt|].
      apply (B i u). now rewrite lookup_cons_ne.
Qed.

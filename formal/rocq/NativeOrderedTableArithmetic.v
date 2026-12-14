(* Bind the concrete table to Builder's existing checked coefficient loops.
   No new arithmetic, normalization, or certificate algorithm is introduced. *)
From Stdlib Require Import List Bool Arith ZArith Lia Sorting.Sorted.
From CppL Require Import NativeOrderedTable NativeContainers NativeMapOrder NativeBuilderMachine NativeBuilderArithmetic NativeLinearSafety.
Import ListNotations.
Local Open Scope Z_scope.
Definition coefficient_tree := ordered_tree (nat*Z).
Definition coefficient_ordered (t : coefficient_tree) := @table_ordered nat Z Nat.compare t.
Definition coefficient_lookup (v : nat) (t : coefficient_tree) :=
  match @tree_find nat Z Nat.compare v t with Some z => z | None => 0 end.
Definition coefficient_write (v : nat) z (t : coefficient_tree) := @tree_write nat Z Nat.compare v z t.
Definition coefficient_erase (v : nat) (t : coefficient_tree) := fst (@tree_remove nat Z Nat.compare v t).
Definition coefficient_subtract t v a : option coefficient_tree :=
  match checked_subtract (coefficient_lookup v t) a with
  | None => None
  | Some z => Some (if Z.eqb z 0 then coefficient_erase v t else coefficient_write v z t) end.
Lemma coefficient_lookup_rows : forall t v,
  coefficient_ordered t -> coefficient_lookup v t =
  match @ordered_find nat Nat.compare Z v (tree_rows t) with Some z => z | None => 0 end.
Proof. intros. unfold coefficient_lookup. now rewrite uint_tree_lookup. Qed.
Lemma coefficient_write_rows : forall t v z,
  coefficient_ordered t -> tree_rows (coefficient_write v z t) = @ordered_put nat Nat.compare Z v z (tree_rows t).
Proof. intros. unfold coefficient_write. eapply tree_write_rows; eauto using Nat.compare_eq_iff, natural_compare_reverse, natural_compare_transitive. Qed.
Lemma coefficient_erase_rows : forall t v,
  coefficient_ordered t -> tree_rows (coefficient_erase v t) = @ordered_erase nat Nat.compare Z v (tree_rows t).
Proof. intros. unfold coefficient_erase. eapply tree_remove_rows; eauto using Nat.compare_eq_iff, natural_compare_reverse, natural_compare_transitive. Qed.
Lemma coefficient_write_ordered : forall t v z,
  coefficient_ordered t -> coefficient_ordered (coefficient_write v z t).
Proof. intros. unfold coefficient_write, coefficient_ordered in *. eapply tree_write_ordered; eauto using Nat.compare_eq_iff, natural_compare_reverse, natural_compare_transitive. Qed.
Lemma coefficient_erase_ordered : forall t v,
  coefficient_ordered t -> coefficient_ordered (coefficient_erase v t).
Proof. intros. unfold coefficient_erase, coefficient_ordered in *. now apply uint_tree_remove. Qed.
Definition list_coefficient_subtract rows v a :=
  match checked_subtract (match @ordered_find nat Nat.compare Z v rows with Some z => z | None => 0 end) a with
  | None => None
  | Some z => Some (if Z.eqb z 0 then @ordered_erase nat Nat.compare Z v rows else @ordered_put nat Nat.compare Z v z rows) end.
Lemma coefficient_list_subtract_exact : forall rows v a,
  @key_ordered nat Nat.compare Z rows -> list_coefficient_subtract rows v a = map_sub_entry rows v a.
Proof.
  intros rows. induction rows as [|[u b] rows IH]; intros v a O; unfold list_coefficient_subtract.
  - cbn [ordered_find map_sub_entry]. destruct (checked_subtract 0 a) as [z|]; [|reflexivity].
    cbn [ordered_erase ordered_put option_map zero_or_entry]. unfold zero_or_entry. destruct (Z.eqb z 0); reflexivity.
  - unfold key_ordered, key_lt in O. cbn [map fst] in O. inversion O as [|? ? Tail All]; subst.
    assert (Right : Forall (fun p : nat*Z => Nat.compare u (fst p) = Lt) rows).
    { apply Forall_forall. intros p I. rewrite Forall_forall in All. apply All. apply in_map. exact I. }
    cbn [ordered_find map_sub_entry]. destruct (Nat.compare v u) eqn:C.
    + apply Nat.compare_eq_iff in C. subst u.
      destruct (checked_subtract b a) as [z|]; [|reflexivity]. cbn [option_map zero_or_entry ordered_put ordered_erase].
      unfold zero_or_entry. rewrite Nat.compare_refl. destruct (Z.eqb z 0); [|reflexivity].
      f_equal. eapply erase_right_absent; eauto using Nat.compare_eq_iff, natural_compare_transitive, Nat.compare_refl.
    + assert (Absent : @ordered_find nat Nat.compare Z v rows = None).
      { eapply right_keys_absent; eauto using Nat.compare_eq_iff, natural_compare_transitive. }
      rewrite Absent. destruct (checked_subtract 0 a) as [z|]; [|reflexivity].
      cbn [option_map zero_or_entry ordered_put ordered_erase]. unfold zero_or_entry. rewrite C. destruct (Z.eqb z 0); [|reflexivity].
      f_equal. f_equal. eapply erase_right_absent; eauto using Nat.compare_eq_iff, natural_compare_transitive.
    + specialize (IH v a Tail). unfold list_coefficient_subtract in IH. rewrite <- IH.
      destruct (checked_subtract (match @ordered_find nat Nat.compare Z v rows with Some z => z | None => 0 end) a) as [z|]; [|reflexivity].
      cbn [option_map ordered_erase ordered_put]. rewrite C. destruct (Z.eqb z 0); reflexivity.
Qed.
Theorem coefficient_subtract_exact : forall t v a,
  coefficient_ordered t -> option_map tree_rows (coefficient_subtract t v a) = map_sub_entry (tree_rows t) v a.
Proof.
  intros t v a O. rewrite <- coefficient_list_subtract_exact by exact O.
  unfold coefficient_subtract, list_coefficient_subtract. rewrite coefficient_lookup_rows by exact O.
  destruct (checked_subtract _ _) as [z|]; [|reflexivity]. cbn [option_map]. destruct (Z.eqb z 0).
  - now rewrite coefficient_erase_rows.
  - now rewrite coefficient_write_rows.
Qed.
Theorem coefficient_subtract_preserves : forall t v a out,
  coefficient_ordered t -> coefficient_subtract t v a = Some out -> coefficient_ordered out.
Proof.
  intros t v a out O E. unfold coefficient_subtract in E. destruct (checked_subtract _ _) as [z|]; [|discriminate].
  inversion E; subst out. destruct (Z.eqb z 0); eauto using coefficient_write_ordered, coefficient_erase_ordered.
Qed.
Fixpoint coefficient_subtract_rows (t : coefficient_tree) (rows : list (nat*Z)) : option coefficient_tree :=
  match rows with [] => Some t | (v,a)::rest =>
    match coefficient_subtract t v a with Some next => coefficient_subtract_rows next rest | None => None end end.
Theorem coefficient_subtract_loop_exact : forall rows t,
  coefficient_ordered t -> option_map tree_rows (coefficient_subtract_rows t rows) =
  run_rows subtract_step rows (tree_rows t).
Proof.
  induction rows as [|[v a] rows IH]; intros t O; [reflexivity|]. cbn [coefficient_subtract_rows run_rows]. unfold subtract_step at 1. cbn [fst snd].
  pose proof (coefficient_subtract_exact t v a O) as E. destruct (coefficient_subtract t v a) as [next|] eqn:N;
    cbn [option_map] in E; rewrite <- E; [|reflexivity].
  apply IH. eapply coefficient_subtract_preserves; eauto.
Qed.

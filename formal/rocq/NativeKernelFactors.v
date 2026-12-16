(* The factors of the polynomials Normalize reads terms into, and the product a
   list of them is rendered as, which names the list. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Normalize NativeKernelTrees NativeKernelPolynomials.
Import ListNotations.
(* A term read as a factor of its own is no product of its type. *)
Definition no_product (w : nat) (s : bool) (t : term) : Prop :=
  match t with Prim MulWrap w' s' [_; _] => same_int w s w' s' = false | _ => True end.
Lemma same_int_refl : forall w s, same_int w s w s = true.
Proof. intros. unfold same_int. rewrite Nat.eqb_refl, Bool.eqb_reflx. reflexivity. Qed.
Lemma rmul_app : forall w s l a t, rmul w s a (l ++ [t]) = Prim MulWrap w s [rmul w s a l; t].
Proof. intros w s l. induction l as [|x l IH]; intros a t; [reflexivity|]. cbn [app rmul]. apply IH. Qed.
Lemma rmul_injective : forall w s l l' a a', no_product w s a -> no_product w s a' ->
  rmul w s a l = rmul w s a' l' -> a = a' /\ l = l'.
Proof.
  intros w s l. induction l as [|t l IH] using rev_ind; intros l' a a' Na Na' E; destruct l' as [|t' l' _] using rev_ind.
  - split; [exact E | reflexivity].
  - rewrite rmul_app in E. cbn [rmul] in E. subst a. cbn in Na. rewrite same_int_refl in Na. discriminate.
  - rewrite rmul_app in E. cbn [rmul] in E. subst a'. cbn in Na'. rewrite same_int_refl in Na'. discriminate.
  - rewrite !rmul_app in E. injection E as E ->. destruct (IH l' a a' Na Na' E) as [-> ->]. split; reflexivity.
Qed.
Lemma rfactors_injective : forall w s k k', k <> [] -> k' <> [] -> Forall (no_product w s) k -> Forall (no_product w s) k' ->
  rfactors w s k = rfactors w s k' -> k = k'.
Proof.
  intros w s [|a l] [|a' l'] N N' F F' E; try contradiction. cbn [rfactors] in E.
  destruct (rmul_injective w s l l' a a' (Forall_inv F) (Forall_inv F') E) as [-> ->]. reflexivity.
Qed.

(* Every factor a term is read into is no product of the type. *)
Lemma accumulate_factors : forall (P : term -> Prop) m p k c, Forall (fun x => Forall P (fst x)) (fst p) -> Forall P k ->
  Forall (fun x => Forall P (fst x)) (fst (Normalize.accumulate m p k c)).
Proof.
  intros P m [l z] k c H K. unfold Normalize.accumulate. destruct (c mod m =? 0)%Z; [exact H|].
  destruct k as [|t k]; [exact H|]. cbn [fst] in *. rewrite Forall_forall in *. intros x Hx.
  destruct (ins_in _ _ _ _ _ Hx) as [->|Hx']; [apply Forall_forall; exact K | exact (H x Hx')].
Qed.
Lemma fmerge_all : forall (P : term -> Prop) a b, Forall P a -> Forall P b -> Forall P (fmerge a b).
Proof.
  intros P a b Ha Hb. rewrite Forall_forall in *. intros x Hx.
  apply (Permutation.Permutation_in _ (fmerge_perm a b)) in Hx. apply in_app_or in Hx as [Hx|Hx]; auto.
Qed.
Lemma read_factors : forall w s t, Forall (fun x => Forall (no_product w s) (fst x)) (fst (Normalize.read w s t)).
Proof.
  intros w s t.
  assert (Atom : forall u, no_product w s u -> Forall (fun x : mono => Forall (no_product w s) (fst x)) (fst (atom u)))
    by (intros u U; repeat constructor; exact U).
  assert (Sum : forall m a b z, Forall (fun x : mono => Forall (no_product w s) (fst x)) (fst a) ->
    Forall (fun x : mono => Forall (no_product w s) (fst x)) (fst b) -> Forall (fun x : mono => Forall (no_product w s) (fst x)) (fst (psum m a b z))).
  { intros m a b z Ha Hb. unfold psum. cbn [fst]. revert a Ha. induction Hb as [|x l Hx Hl IH]; intros a Ha; cbn [fold_left]; [exact Ha|].
    apply IH. apply accumulate_factors; assumption. }
  assert (Each : forall a : poly, Forall (fun x : mono => Forall (no_product w s) (fst x)) (fst a) -> Forall (fun x : mono => Forall (no_product w s) (fst x)) (each a)).
  { intros a Ha. unfold each. apply Forall_app. split; [exact Ha|]. destruct (snd a =? 0)%Z; repeat constructor. }
  assert (Prod : forall m a b, Forall (fun x : mono => Forall (no_product w s) (fst x)) (fst a) ->
    Forall (fun x : mono => Forall (no_product w s) (fst x)) (fst b) -> Forall (fun x : mono => Forall (no_product w s) (fst x)) (fst (pprod m a b))).
  { intros m a b Ha Hb. unfold pprod. apply Each in Ha. apply Each in Hb.
    assert (G : forall xs acc, Forall (fun x : mono => Forall (no_product w s) (fst x)) xs -> Forall (fun x : mono => Forall (no_product w s) (fst x)) (fst acc) ->
      Forall (fun x : mono => Forall (no_product w s) (fst x)) (fst (fold_left (fun acc lm =>
        fold_left (fun acc2 rm => Normalize.accumulate m acc2 (fmerge (fst lm) (fst rm)) (snd lm * snd rm)%Z) (each b) acc) xs acc))).
    { intros xs. induction xs as [|x xs IH]; intros acc Hxs Hacc; cbn [fold_left]; [exact Hacc|]. inversion Hxs as [|? ? Hx Hxs']; subst.
      apply IH; [exact Hxs'|]. clear IH Hxs Hxs'. revert acc Hacc. induction Hb as [|y l Hy Hl IH]; intros acc Hacc; cbn [fold_left]; [exact Hacc|].
      apply IH. apply accumulate_factors; [exact Hacc | apply fmerge_all; assumption]. }
    apply G; [exact Ha | constructor]. }
  induction t using term_ind'; cbn [Normalize.read]; try (apply Atom; exact I).
  - destruct (same_int w s w0 s0); [constructor | apply Atom; exact I].
  - destruct ts as [|a [|b [|c ts]]]; try (apply Atom; destruct o; exact I).
    destruct (is_arith o && same_int w s w0 s0) eqn:E.
    + inversion H as [|? ? Ha Hr]; subst. inversion Hr as [|? ? Hb _]; subst.
      destruct o; try (apply Prod; assumption); apply Sum; assumption.
    + apply Atom. destruct o; try exact I. cbn [is_arith andb] in E. exact E.
Qed.

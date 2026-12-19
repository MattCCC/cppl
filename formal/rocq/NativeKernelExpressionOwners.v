(* Read the initialized roots of const-reference arguments. References
   can select different fields of the same root. Inspect each generation
   before sharing its storage. A move is not a const-reference read. *)
From Stdlib Require Import List Bool Arith Lia ZArith Sorting.Sorted.
From CppL Require Import Certificate NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeKernelLinearState NativeKernelOwnerStorage NativeKernelObservedInputs
  NativeKernelExpressionRead NativeKernelCallerLifetime.
Import ListNotations.
Local Open Scope nat_scope.

Lemma increasing_keys : forall D,
  Certificate.increasing (map fst D) = true <-> LinearCanonical.increasing D.
Proof.
  induction D as [|a D IH].
  - split; [intros; constructor|reflexivity].
  - destruct D as [|b D].
    + split; [intros; repeat constructor|reflexivity].
    + change ((Nat.ltb (fst a) (fst b) && Certificate.increasing (map fst (b :: D))) = true <-> LinearCanonical.increasing (a :: b :: D)).
      rewrite andb_true_iff, Nat.ltb_lt, IH. split.
      * intros [Less Tail]. constructor; [exact Tail|]. constructor; [exact Less|].
        apply StronglySorted_inv in Tail as [_ Later].
        apply Forall_forall. intros x Member. apply Forall_forall with (x:=x) in Later; [lia|exact Member].
      * intros Sorted. apply StronglySorted_inv in Sorted as [Tail Bigger].
        exact (conj (Forall_inv Bigger) Tail).
Qed.

Definition inspect_root M r :=
  match r with
  | RMove _ => None
  | _ => inspect_argument M r 0
  end.

Definition common_root a b :=
  match a, b with
  | RLoc p, RLoc q => Nat.eqb (root p) (root q)
  | _, _ => false
  end.

Definition operand_owners a b (first second : value) :=
  if common_root a b then [first] else [first;second].

Lemma root_contents : forall M p v w, inspect_root M (RLoc p) = Some (v,w) ->
  exists c, lookup (root p) M = Some c /\ current p c = true /\
    v = contents c /\ path_get (path p) v = Some w.
Proof.
  intros M p v w H. unfold inspect_root, inspect_argument, inspect_place in H.
  destruct (lookup _ _) as [c|] eqn:Read; [|discriminate].
  destruct (current p c) eqn:Fresh; [|discriminate].
  change (option_map (fun u => (contents c,u)) (path_get (path p) (contents c)) = Some (v,w)) in H.
  destruct (path_get _ _) eqn:Field; [|discriminate]. injection H as <- <-.
  exists c. auto.
Qed.

Lemma root_equality : forall M a b v w x y,
  inspect_root M a = Some (v,x) -> inspect_root M b = Some (w,y) ->
  common_root a b = true -> v = w.
Proof.
  intros M [a|p|p] [b|q|q] v w x y A B Eq; try discriminate Eq.
  apply Nat.eqb_eq in Eq.
  destruct (root_contents _ _ _ _ A) as (c & L & _ & -> & _).
  destruct (root_contents _ _ _ _ B) as (d & R & _ & -> & _).
  rewrite Eq in L. congruence.
Qed.

Lemma root_members : forall M a b v w x y,
  inspect_root M a = Some (v,x) -> inspect_root M b = Some (w,y) ->
  In v (operand_owners a b v w) /\ In w (operand_owners a b v w).
Proof.
  intros M a b v w x y A B. unfold operand_owners. destruct (common_root a b) eqn:Eq.
  - rewrite (root_equality _ _ _ _ _ _ _ A B Eq). cbn. auto.
  - cbn. auto.
Qed.

Lemma root_value : forall M r v x low under,
  inspect_root M r = Some (v,x) ->
  gives M r x /\ embedded low under v x.
Proof.
  intros M [a|p|p] v x low under H.
  - injection H as <- <-. split; [reflexivity|apply embedded_refl].
  - split; [exact (inspect_fetch M p 0 v x H)|].
    destruct (root_contents _ _ _ _ H) as (c & _ & _ & _ & Field).
    exact (embedded_path _ _ _ _ _ Field).
  - discriminate.
Qed.

Lemma expired_root : forall s p, expired s p ->
  inspect_root (memory s) (RLoc p) = None.
Proof.
  intros s p Old. destruct (inspect_root _ _) as [[v x]|] eqn:Read; [|reflexivity].
  exfalso. exact (inspect_current s p 0 v x Read Old).
Qed.

Example same_owner_once : forall p q v w, root p = root q ->
  operand_owners (RLoc p) (RLoc q) v w = [v].
Proof. intros. unfold operand_owners, common_root. now rewrite H, Nat.eqb_refl. Qed.

Example reject_duplicate_key : forall i (j k z : Z),
  Certificate.increasing (map fst [(i,j);(i,k);(S i,z)] : list nat) = false.
Proof. intros. change ((i <? i) && ((i <? S i) && true) = false)%bool. now rewrite Nat.ltb_irrefl. Qed.

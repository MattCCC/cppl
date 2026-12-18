(* The comparison used in the tree proofs is a pure Boolean on values.
   Recover the model keys from the finite list of rows and the query.
   Repeated entries are harmless since encoding is injective on fitting
   keys. No bound on the number of keys or on term depth is used. *)
From Stdlib Require Import List ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeCxxDepth NativeCxxMaps NativeKernelProgram
  NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableRemovePure
  NativeKernelOrderedTableRemoveErase NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableStorage NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory
  NativeKernelPlatforms Syntax Linear NativeCxxSemantics NativeKernelObjects NativeKernelEncoding
  NativeKernelTrees NativeKernelValues NativeKernelLogic NativeKernelLinearState NativeKernelLinearValues.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.


Lemma key_compares : forall a b, key_fits a -> key_fits b ->
  decides (same_value (enc_key a) (enc_key b)) (a = b).
Proof.
  intros [[w s] t] [[w' s'] t'] [_ T] [_ U].
  unfold enc_key, enc_typed. apply decides_object.
  eapply decides_iff.
  - eapply decides_field; [apply int_compares|].
    eapply decides_field; [exact (tree_compares t t' T U)|apply decides_nil].
  - split.
    + intros [[-> Sign] [-> _]]. destruct s, s'; reflexivity || discriminate.
    + intros H. injection H as -> -> ->. auto.
Qed.

Definition recover_key ks x :=
  find (fun k => match same_value x (enc_key k) with Some r => r | None => false end) ks.

Lemma recover_member : forall ks a,
  Forall key_fits ks -> In a ks -> recover_key ks (enc_key a) = Some a.
Proof.
  intros ks a Fits Member. pose proof (proj1 (Forall_forall _ _) Fits a Member) as Fit.
  induction Fits as [|b ks B Rest IH]; [contradiction|].
  destruct (key_compares _ _ Fit B) as [r [Eq Same]].
  unfold recover_key. cbn [find]. rewrite Eq. destruct r.
  - now rewrite (proj1 Same eq_refl).
  - apply IH. destruct Member as [->|H]; [specialize (proj2 Same eq_refl); discriminate|exact H].
Qed.

Definition typed_domain ks x := exists a, In a ks /\ x = enc_key a.

Definition typed_lt ks x y :=
  match recover_key ks x, recover_key ks y with
  | Some a, Some b => key_ltb a b
  | _, _ => false
  end.

Definition tree_order ks : precedes := fun x y => ret (typed_lt ks x y).

Lemma typed_lt_keys : forall ks a b, Forall key_fits ks -> In a ks -> In b ks ->
  typed_lt ks (enc_key a) (enc_key b) = key_ltb a b.
Proof.
  intros ks a b F A B. unfold typed_lt. now rewrite (recover_member _ _ F A), (recover_member _ _ F B).
Qed.

Lemma native_member : forall ks x, typed_domain ks x -> native_key (RClass C_TypedTerm) x.
Proof. intros ks x [[[w s] t] [_ ->]]. constructor. Qed.

Lemma tree_order_steady : forall ks, steady (tree_order ks).
Proof. intros ks near far Le a b s. reflexivity. Qed.

Lemma equivalent_keys : forall a b, key_ltb a b = false -> key_ltb b a = false -> a = b.
Proof.
  intros a b H G. apply key_ltb_false in H, G.
  destruct (key_lt_total a b) as [L|[Eq|R]]; contradiction || exact Eq.
Qed.

Theorem typed_strict_weak : forall ks, Forall key_fits ks ->
  strict_weak (typed_domain ks) (tree_order ks) (typed_lt ks).
Proof.
  intros ks F. constructor.
  - intros x [[[w s] t] [_ ->]]. reflexivity.
  - intros x y s X Y. exists 0. intros. reflexivity.
  - intros x [a [A ->]]. rewrite (typed_lt_keys _ _ _ F A A). apply key_ltb_false, key_lt_irrefl.
  - intros x y z [a [A ->]] [b [B ->]] [c [C ->]].
    rewrite !typed_lt_keys by assumption. rewrite !key_ltb_lt. apply key_lt_trans.
  - intros x y z [a [A ->]] [b [B ->]] [c [C ->]].
    rewrite !typed_lt_keys by assumption. intros AB BA BC CB.
    rewrite (equivalent_keys a b AB BA). now split.
Qed.

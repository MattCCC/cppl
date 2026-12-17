(* A type or term encoded from the model contains neither a moved object
   nor an empty box. This structural fact says nothing about whether the
   allocator can supply the storage that a copy needs. *)
From Stdlib Require Import List.
From CppL Require Import Syntax NativeCxxValue NativeKernelEncoding NativeKernelValues NativeKernelTrees.
Import ListNotations.

Lemma intact_vector : forall A (enc : A -> value) t l,
  Forall (fun a => copying (enc a) = CopyOk) l -> copying (VVec t (map enc l)) = CopyOk.
Proof. intros A enc t l H. induction H; [reflexivity | apply copies_cons; assumption]. Qed.

Lemma intact_type : forall T, copying (enc_ty T) = CopyOk.
Proof.
  induction T using ty_ind'; try reflexivity;
    rewrite ?enc_ty_value, ?enc_ty_indexed;
    copy_with ltac:(first [assumption | apply copies_cons | apply intact_vector; assumption]).
Qed.

Lemma intact_term : forall t, copying (enc_of_term t) = CopyOk.
Proof.
  induction t using term_ind'; try reflexivity;
    rewrite ?enc_term_call, ?enc_term_prim, ?enc_term_proj, ?enc_term_elem, ?enc_term_fprim;
    copy_with ltac:(first [assumption | apply intact_type | apply copies_cons | apply intact_vector; assumption]).
Qed.

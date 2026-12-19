(* Recognize the actual table and node shapes. No other fields,
   interior pointers or versioned pointers are accepted as links. *)
From Stdlib Require Import List Bool Arith ZArith.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxHeap NativeKernelOrderedTable.
Import ListNotations.

Definition owner_link v : option (option nat) :=
  match v with
  | VUniq None => Some None
  | VUniq (Some (VPtr (Some (Place a None [])))) => Some (Some a)
  | _ => None
  end.

Definition link_value (p : option nat) :=
  match p with None => VUniq None | Some a => owner a end.

Lemma owner_link_exact : forall v p, owner_link v = Some p <-> v = link_value p.
Proof.
  intros v p. split.
  - unfold owner_link. intros H.
    repeat match type of H with
    | context [match ?u with _ => _ end] => destruct u; try discriminate H
    end; now injection H as <-.
  - intros ->. now destruct p.
Qed.

Definition parent_link (p : option nat) v :=
  match p,v with
  | None,VPtr None => true
  | Some a,VPtr (Some (Place b None [])) => Nat.eqb a b
  | _,_ => false
  end.

Lemma parent_link_exact : forall p v,
  parent_link p v = true <-> v = VPtr (option_map at_cell p).
Proof.
  intros p v. split.
  - unfold parent_link. intros H.
    repeat match type of H with
    | context [match ?u with _ => _ end] => destruct u; try discriminate H
    end; [now apply Nat.eqb_eq in H as ->|reflexivity].
  - intros ->. destruct p; [apply Nat.eqb_refl|reflexivity].
Qed.

Definition root_field v :=
  match v with
  | VObj c [(f,o)] => if Pos.eqb c s_table && Pos.eqb f s_root then Some o else None
  | _ => None
  end.

Lemma root_field_exact : forall v o,
  root_field v = Some o <-> v = VObj s_table [(s_root,o)].
Proof.
  intros v o. split; [|intros ->; reflexivity].
  unfold root_field. intros H.
  repeat match type of H with
  | context [match ?u with _ => _ end] => destruct u eqn:?; try discriminate H
  end.
  match goal with Eq : (_ && _)%bool = true |- _ =>
    rewrite andb_true_iff, !Pos.eqb_eq in Eq; destruct Eq as [-> ->] end.
  now injection H as ->.
Qed.

Definition raw_node k v l r p h :=
  VObj s_node [(s_row,VPair k v); (s_left,l); (s_right,r);
               (s_parent,VPtr (option_map at_cell p)); (s_height,VInt (KI 32) h)].

Definition node_fields p x :=
  match x with
  | VObj c [(a,VObj tag [(first,k); (second,v)]); (b,l); (d,r); (f,q); (g,VInt (KI 32) h)] =>
      if Pos.eqb c s_node && Pos.eqb a s_row && Pos.eqb b s_left &&
         Pos.eqb d s_right && Pos.eqb f s_parent && Pos.eqb g s_height &&
         Pos.eqb tag s_pair && Pos.eqb first s_first && Pos.eqb second s_second && parent_link p q
      then Some (k,v,l,r,h) else None
  | _ => None
  end.

Lemma node_fields_exact : forall p x k v l r h,
  node_fields p x = Some (k,v,l,r,h) <-> x = raw_node k v l r p h.
Proof.
  intros p x k v l r h. split.
  - unfold node_fields. intros H.
    repeat match type of H with
    | context [match ?u with _ => _ end] => destruct u eqn:?; try discriminate H
    end.
    match goal with Eq : (_ && _)%bool = true |- _ =>
      rewrite !andb_true_iff, !Pos.eqb_eq, parent_link_exact in Eq;
      destruct Eq as [[[[[[[[[-> ->] ->] ->] ->] ->] ->] ->] ->] ->] end.
    now injection H as -> -> -> -> ->.
  - intros ->. unfold raw_node, VPair, node_fields.
    rewrite !Pos.eqb_refl, (proj2 (parent_link_exact _ _) eq_refl). reflexivity.
Qed.

Lemma read_node : forall p k v l r h,
  node_fields p (node k v l r p h) = Some (k,v,owner_of l,owner_of r,h).
Proof. intros. apply node_fields_exact. reflexivity. Qed.

Example stale_child_link : forall a g,
  owner_link (VUniq (Some (VPtr (Some (Place a (Some g) []))))) = None.
Proof. reflexivity. Qed.

Example subobject_parent : forall a b s rest,
  parent_link (Some a) (VPtr (Some (Place b None (s::rest)))) = false.
Proof. reflexivity. Qed.

(* detail::OrderedTable::const_iterator::operator==, declared `= default`: it compares the node_ pointers, so two
   iterators are equal when both are at the same node or both past the end. *)
From Stdlib Require Import ZArith List String Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeCxxLogic NativeCxxHeap NativeKernelFrameBuffer
  NativeKernelOrderedTable.
Import ListNotations.
Local Open Scope exec_scope.

(* The const_iterator at the node in cell c, or past the end. *)
Definition iterator_at (o : option nat) : value := VObj s_iterator [(s_position, VPtr (option_map at_cell o))].

(* The declaration, found by name among all functions: kernel_named lists only defined ones. *)
Definition tb_iterator_equal := Eval vm_compute in
  match find (fun f => String.eqb (fn_name (snd f)) "detail::OrderedTable::const_iterator::operator==") kernel_functions with
  | Some (i, _) => i | None => 1%positive end.

(* The operator is declared = default: it has no body of its own, so the machine compares the objects itself. *)
Lemma iterator_equal_defaulted : fn_name (function_of tb_iterator_equal) = "detail::OrderedTable::const_iterator::operator=="%string /\
  fn_file (function_of tb_iterator_equal) = table_file /\ fn_body (function_of tb_iterator_equal) = None /\
  defined (function_of tb_iterator_equal) = false.
Proof. vm_compute. repeat split. Qed.

(* Two positions are the same: the same node, or both the end. *)
Definition same_position (o1 o2 : option nat) : bool :=
  match o1, o2 with Some a, Some b => Nat.eqb a b | None, None => true | _, _ => false end.
Lemma same_position_decides : forall o1 o2, same_position o1 o2 = true <-> o1 = o2.
Proof.
  intros [a|] [b|]; cbn; split; intros H; try discriminate; try reflexivity.
  - apply Nat.eqb_eq in H. congruence.
  - injection H as ->. apply Nat.eqb_refl.
Qed.
Lemma same_value_pointers : forall o1 o2,
  same_value (VPtr (option_map at_cell o1)) (VPtr (option_map at_cell o2)) = Some (same_position o1 o2).
Proof. intros [a|] [b|]; cbn; unfold same_place; cbn; rewrite ?andb_true_r; reflexivity. Qed.
Lemma same_value_iterators : forall o1 o2, same_value (iterator_at o1) (iterator_at o2) = Some (same_position o1 o2).
Proof.
  intros [a|] [b|]; cbn; unfold same_place; cbn; rewrite ?andb_true_r; try destruct (Nat.eqb a b); reflexivity.
Qed.

(* it1 == it2 and it1 != it2, as an expression evaluates them (combine is binary for == and !=): no effect, no failure. *)
Theorem iterator_equal_spec : forall refuse o1 o2 s,
  wp (combine refuse BEq (iterator_at o1) (iterator_at o2)) (fun s' r => s' = s /\ r = VBool (same_position o1 o2)) (fun _ _ => False) s.
Proof.
  intros refuse o1 o2 s. apply (wp_now _ _ s (VBool (same_position o1 o2))); [| split; reflexivity]. intros d.
  unfold combine, binary, equality, chain, of_option. change (iterator_at o1) with (VObj s_iterator [(s_position, VPtr (option_map at_cell o1))]).
  change (iterator_at o2) with (VObj s_iterator [(s_position, VPtr (option_map at_cell o2))]). cbv beta iota.
  pose proof (same_value_iterators o1 o2) as H. unfold iterator_at in H. rewrite H. reflexivity.
Qed.
Theorem iterator_unequal_spec : forall refuse o1 o2 s,
  wp (combine refuse BNe (iterator_at o1) (iterator_at o2)) (fun s' r => s' = s /\ r = VBool (negb (same_position o1 o2))) (fun _ _ => False) s.
Proof.
  intros refuse o1 o2 s. apply (wp_now _ _ s (VBool (negb (same_position o1 o2)))); [| split; reflexivity]. intros d.
  unfold combine, binary, equality, chain, of_option. change (iterator_at o1) with (VObj s_iterator [(s_position, VPtr (option_map at_cell o1))]).
  change (iterator_at o2) with (VObj s_iterator [(s_position, VPtr (option_map at_cell o2))]). cbv beta iota.
  pose proof (same_value_iterators o1 o2) as H. unfold iterator_at in H. rewrite H. reflexivity.
Qed.

(* The same of the bare pointers, which is what memberwise means for the one member node_. *)
Theorem position_equal_spec : forall refuse o1 o2 s,
  wp (binary refuse BEq (VPtr (option_map at_cell o1)) (VPtr (option_map at_cell o2)))
     (fun s' r => s' = s /\ r = VBool (same_position o1 o2)) (fun _ _ => False) s.
Proof.
  intros refuse o1 o2 s. apply (wp_now _ _ s (VBool (same_position o1 o2))); [| split; reflexivity]. intros d.
  destruct o1 as [a|], o2 as [b|]; unfold binary, equality, chain, ret, same_place, at_cell; cbn; rewrite ?andb_true_r; reflexivity.
Qed.

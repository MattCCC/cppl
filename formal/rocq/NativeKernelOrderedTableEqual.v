(* detail::OrderedTable::const_iterator::operator==, declared `= default`: in C++ it compares the node_ pointers.
   The machine runs a defaulted == through equality and same_value, and same_value has no case for pointers, so the
   comparison of two iterators is undefined there for every pair of positions. This is a defect of the model, shown
   here; the comparison C++ requires, of the two node_ pointers, is shown to be what the machine does on pointers. *)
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

(* same_value, which the machine uses for a defaulted ==, does not decide two pointers. *)
Lemma same_value_pointers : forall o1 o2, same_value (VPtr o1) (VPtr o2) = None.
Proof. reflexivity. Qed.
Lemma same_value_iterators : forall o1 o2, same_value (iterator_at o1) (iterator_at o2) = None.
Proof. intros o1 o2. unfold iterator_at. cbn. reflexivity. Qed.

(* it1 == it2 and it1 != it2, as an expression evaluates them (combine is binary for == and !=), end undefined. *)
Theorem iterator_equal_undefined : forall refuse o1 o2 s,
  ends (binary refuse BEq (iterator_at o1) (iterator_at o2)) s Undefined.
Proof.
  intros refuse o1 o2 s. exists 0. intros d _. unfold binary, equality, chain, of_option.
  rewrite same_value_iterators. reflexivity.
Qed.
Theorem iterator_unequal_undefined : forall refuse o1 o2 s,
  ends (binary refuse BNe (iterator_at o1) (iterator_at o2)) s Undefined.
Proof.
  intros refuse o1 o2 s. exists 0. intros d _. unfold binary, equality, chain, of_option.
  rewrite same_value_iterators. reflexivity.
Qed.
Lemma ends_unique : forall A (m : exec A) s o1 o2, ends m s o1 -> ends m s o2 -> o1 = o2.
Proof.
  intros A m s o1 o2 [n1 R1] [n2 R2]. specialize (R1 (Nat.max n1 n2) (Nat.le_max_l _ _)). specialize (R2 (Nat.max n1 n2) (Nat.le_max_r _ _)).
  rewrite R1 in R2. injection R2 as E. exact E.
Qed.
(* So no specification of the comparison holds in the machine, whatever the iterators. *)
Corollary iterator_equal_no_spec : forall refuse o1 o2 s Q E,
  ~ wp (binary refuse BEq (iterator_at o1) (iterator_at o2)) Q E s.
Proof.
  intros refuse o1 o2 s Q E [o [H K]].
  rewrite (ends_unique _ _ _ _ _ H (iterator_equal_undefined refuse o1 o2 s)) in K. exact K.
Qed.
Corollary iterator_unequal_no_spec : forall refuse o1 o2 s Q E,
  ~ wp (binary refuse BNe (iterator_at o1) (iterator_at o2)) Q E s.
Proof.
  intros refuse o1 o2 s Q E [o [H K]].
  rewrite (ends_unique _ _ _ _ _ H (iterator_unequal_undefined refuse o1 o2 s)) in K. exact K.
Qed.

(* What C++ requires of the defaulted ==: memberwise, that is node_ == node_. On the pointers the machine gives
   exactly that, without effects: two iterators at nodes are equal when the nodes are, and end() equals only end(). *)
Definition same_position (o1 o2 : option nat) : bool :=
  match o1, o2 with Some a, Some b => Nat.eqb a b | None, None => true | _, _ => false end.
Theorem position_equal_spec : forall refuse o1 o2 s,
  wp (binary refuse BEq (VPtr (option_map at_cell o1)) (VPtr (option_map at_cell o2)))
     (fun s' r => s' = s /\ r = VBool (same_position o1 o2)) (fun _ _ => False) s.
Proof.
  intros refuse o1 o2 s. apply (wp_now _ _ s (VBool (same_position o1 o2))); [| split; reflexivity]. intros d.
  destruct o1 as [a|], o2 as [b|]; unfold binary, equality, chain, ret, same_place, at_cell; cbn; rewrite ?andb_true_r; reflexivity.
Qed.

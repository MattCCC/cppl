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
  | Some (i, _) => i | None => missing_function end.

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
(* A past-the-end iterator names no storage. A node obtained from a
   represented table does name a cell in that table's store. *)
Definition present (s : state) (o : option nat) : Prop :=
  match o with Some a => cell_present s a | None => True end.
Lemma table_position_present : forall dom ltb s a t i,
  table_holds dom ltb (memory s) a t -> present s (nth_error (cells t) i).
Proof.
  intros dom ltb s a t i T. destruct (nth_error (cells t) i) as [c|] eqn:C; [|exact I].
  destruct (node_row _ _ _ _ _ (table_nodes _ _ _ _ _ T) C) as (g & row & _ & _ & k & v & l & r & p & h & L & _).
  eexists. exact L.
Qed.

Lemma compare_positions : forall o1 o2 s d, present s o1 -> present s o2 ->
  same_pointer (option_map at_cell o1) (option_map at_cell o2) d s = Some (Returned s (same_position o1 o2)).
Proof. intros [a|] [b|] s d A B; try reflexivity. apply compare_cells; assumption. Qed.

(* Equality and inequality compare the sole pointer field in the same store. *)
Theorem iterator_equal_spec : forall refuse o1 o2 s, present s o1 -> present s o2 ->
  wp (combine refuse BEq (iterator_at o1) (iterator_at o2)) (fun s' r => s' = s /\ r = VBool (same_position o1 o2)) (fun _ _ => False) s.
Proof.
  intros refuse o1 o2 s A B. apply (wp_now _ _ s (VBool (same_position o1 o2))); [| split; reflexivity]. intros d.
  change (chain (same_pointer (option_map at_cell o1) (option_map at_cell o2)) (fun x => ret (VBool x)) d s =
    Some (Returned s (VBool (same_position o1 o2)))).
  unfold chain. rewrite (compare_positions _ _ _ d A B). reflexivity.
Qed.
Theorem iterator_unequal_spec : forall refuse o1 o2 s, present s o1 -> present s o2 ->
  wp (combine refuse BNe (iterator_at o1) (iterator_at o2)) (fun s' r => s' = s /\ r = VBool (negb (same_position o1 o2))) (fun _ _ => False) s.
Proof.
  intros refuse o1 o2 s A B. apply (wp_now _ _ s (VBool (negb (same_position o1 o2)))); [| split; reflexivity]. intros d.
  change (chain (same_pointer (option_map at_cell o1) (option_map at_cell o2)) (fun x => ret (VBool (negb x))) d s =
    Some (Returned s (VBool (negb (same_position o1 o2))))).
  unfold chain. rewrite (compare_positions _ _ _ d A B). reflexivity.
Qed.

Theorem position_equal_spec : forall refuse o1 o2 s, present s o1 -> present s o2 ->
  wp (binary refuse BEq (VPtr (option_map at_cell o1)) (VPtr (option_map at_cell o2)))
     (fun s' r => s' = s /\ r = VBool (same_position o1 o2)) (fun _ _ => False) s.
Proof. intros. exact (iterator_equal_spec refuse o1 o2 s H H0). Qed.

Theorem table_position_equality : forall refuse dom ltb s a t i j,
  table_holds dom ltb (memory s) a t ->
  let x := nth_error (cells t) i in let y := nth_error (cells t) j in
  wp (combine refuse BEq (iterator_at x) (iterator_at y))
    (fun s' r => s' = s /\ r = VBool (same_position x y)) (fun _ _ => False) s /\
  wp (combine refuse BNe (iterator_at x) (iterator_at y))
    (fun s' r => s' = s /\ r = VBool (negb (same_position x y))) (fun _ _ => False) s.
Proof.
  intros refuse dom ltb s a t i j T x y. split; [apply iterator_equal_spec | apply iterator_unequal_spec];
    unfold x, y; eapply table_position_present; exact T.
Qed.

(* Even the same address twice cannot stand for a deleted node. *)
Lemma erased_position_undefined : forall refuse s a d, lookup a (memory s) = None ->
  combine refuse BEq (iterator_at (Some a)) (iterator_at (Some a)) d s = Some Undefined.
Proof.
  intros refuse s a d L.
  change (chain (same_pointer (Some (at_cell a)) (Some (at_cell a))) (fun x => ret (VBool x)) d s = Some Undefined).
  unfold same_pointer, chain, peek, fetch. cbn [root at_cell]. rewrite L. reflexivity.
Qed.
Lemma generation_mismatch_undefined : forall s a g v d, lookup a (memory s) = Some (Cell (S g) v) ->
  same_pointer (Some (Place a (Some g) [])) (Some (at_cell a)) d s = Some Undefined.
Proof.
  intros s a g v d L. unfold same_pointer, chain, peek, fetch. cbn [root at_cell]. rewrite L.
  cbn [current version generation]. rewrite (proj2 (Nat.eqb_neq g (S g))) by lia. reflexivity.
Qed.

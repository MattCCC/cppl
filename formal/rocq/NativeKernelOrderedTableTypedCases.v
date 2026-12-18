(* The same variable occurs at two signednesses. The missing key sorts
   first, so position zero would be the insertion point. Returning the
   first node for this query would make find report a false hit. *)
From Stdlib Require Import List ZArith Lia Permutation Sorting.Sorted.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeCxxDepth NativeCxxMaps NativeKernelProgram
  NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableRemovePure
  NativeKernelOrderedTableRemoveErase NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableStorage NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory
  NativeKernelPlatforms Syntax Linear NativeCxxSemantics NativeKernelObjects NativeKernelEncoding
  NativeKernelTrees NativeKernelValues NativeKernelLogic NativeKernelLinearState NativeKernelLinearValues
  NativeKernelComparison NativeKernelDescriptions NativeKernelOrderedTableTyped
  NativeKernelOrderedTablePosition NativeKernelOrderedTableEqual NativeKernelOrderedTableFind
  NativeKernelOrderedTableRank NativeKernelLinear NativeKernelOrderedTableMember.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Definition stored_key := (32, false, Var 0).
Definition other_key := (32, true, Var 0).
Definition variable_tree := Branch Leaf 0 (enc_key stored_key) (V_index 7) 1 Leaf.
Definition variable_map := typed_rows (RInt (KU 32)) (rows variable_tree).
Definition variable_store := [(0, Cell 2 (VObj C_Builder [(F_variables_, variable_map)]))].
Definition variable_path := member (at_cell 0) F_variables_.
Definition variable_receiver k :=
  [(2, Cell 0 (enc_key k));
   (1, Cell 0 (VObj s_table [(s_root, owner_of variable_tree)]));
   (0, Cell 0 (node (enc_key stored_key) (V_index 7) Leaf Leaf None 1))].

Example signedness_changes_position :
  builder_index stored_key [stored_key] = 0 /\
  keys_below other_key [stored_key] = 0 /\ builder_index other_key [stored_key] = 1.
Proof. split; [reflexivity|now split]. Qed.

Example one_variable : forall k, k = stored_key \/ k = other_key ->
  let i := if same_key k stored_key then 0 else 1 in
  pure (find_member gnu_example variable_path (enc_key k)) variable_store 1
    (refers_to variable_store variable_path (RInt (KU 32)) (rows variable_tree) i) only_allocation /\
  wp (table_run gnu_example (RClass C_TypedTerm) (RInt (KU 32)) (tree_order [k; stored_key]) tb_find
    [RLoc (at_cell 1); RLoc (at_cell 2)])
    (fun s r => memory s = variable_receiver k /\
      i <= 1 /\ r = RVal (iterator_at (nth_error [0] i)))
    (fun _ _ => False) (State (variable_receiver k) 3).
Proof.
  intros k H.
  assert (B : below 1 variable_store) by (intros [|z] v L; [lia|discriminate]).
  assert (K : key_fits stored_key) by (split; vm_compute; reflexivity).
  assert (Keys : StronglySorted key_lt [stored_key]) by (repeat constructor).
  assert (Fits : every key_fits [stored_key]) by (split; [exact K|exact I]).
  assert (Match : matches_lookup variable_store 1 variable_path (RInt (KU 32))
    (rows variable_tree) [stored_key]) by (apply matches_member; auto; reflexivity).
  assert (Query : key_fits k) by (destruct H as [->| ->]; split; vm_compute; reflexivity).
  assert (Root : rooted_tree (variable_receiver k) 1 variable_tree).
  { constructor.
    - exists 0. reflexivity.
    - split; [exists 0; reflexivity|split; exact I].
    - repeat constructor; cbn; intuition discriminate.
    - vm_compute; intuition discriminate. }
  assert (Bound : below 3 (variable_receiver k)).
  { intros [|[|[|z]]] v L; try lia; discriminate. }
  destruct (Match gnu_example k Query) as [Check Source].
  specialize (Source _ _ _ (at_cell 2) _ Root eq_refl Bound eq_refl).
  destruct H as [->| ->]; split; [exact Check|exact Source|exact Check|exact Source].
Qed.

Example stale_variable_map :
  forall E d, find_member E (Place 0 (Some 1) [PField F_variables_]) (enc_key stored_key)
    d (State variable_store 1) = Some Undefined.
Proof. reflexivity. Qed.

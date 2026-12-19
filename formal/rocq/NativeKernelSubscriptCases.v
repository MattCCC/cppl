(* The two nodes and the two maps use different representations. *)
From Stdlib Require Import List ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeKernelProgram NativeKernelFrameBuffer
  NativeKernelOrderedTable NativeKernelOrderedTableEqual NativeKernelOrderedTableRotate
  NativeKernelOrderedTableRemovePure NativeKernelOrderedTableRemoveErase
  NativeKernelOrderedTableStorage NativeKernelOrderedTableInsert NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory NativeKernelOrderedTableKeys
  NativeKernelOrderedTableBorrow NativeKernelSubscriptRows NativeKernelSubscriptStep NativeKernelSubscriptBorrow
  NativeKernelPlatforms NativeKernelOrderedTableBorrowCases NativeKernelContainerCases.
Import ListNotations.
Local Open Scope nat_scope.


Example lookup_needs_no_row :
  map_subscript (mixed_platform true) kernel_layout natural_order (at_cell 0) (key32 9) 0 (State pair_map 1) =
  Some (Returned (State pair_map 1) (RLoc (mapped_place 0 0 1))).
Proof. vm_compute. reflexivity. Qed.

Example refused_row_keeps_reference :
  map_subscript (mixed_platform true) kernel_layout natural_order (at_cell 0) (key32 5) 0 (State pair_map 1) =
  Some (Raised (State pair_map 2) AllocationFailure) /\
  fetch pair_map (mapped_place 0 0 1) = Some (wide 90).
Proof. vm_compute. split; reflexivity. Qed.

Example insert_invalidates_shifted_reference :
  let rs := [(key32 3, wide 30); (key32 5, wide 0); (key32 9, wide 90)] in
  let V := [(0, Cell 1 (VMap None (RInt (KU 32)) (RInt (KI 128)) rs))] in
  map_subscript gnu_example kernel_layout natural_order (at_cell 0) (key32 5) 0 (State pair_map 1) =
    Some (Returned (State V 2) (RLoc (mapped_place 0 1 1))) /\
  fetch V (mapped_place 0 1 1) = Some (wide 0) /\
  fetch V (mapped_place 0 0 1) = None /\
  assign false V (mapped_place 0 0 1) (wide 22) = None /\
  fetch V (mapped_place 0 1 2) = Some (wide 90).
Proof. vm_compute. repeat split; reflexivity. Qed.

Example borrow_entry :
  wp (table_run gnu_example (RInt (KU 32)) (RInt (KI 128)) natural_order
    tb_subscript [RLoc (at_cell 2); RLoc (node_key 1)])
    (fun s r => exists p, r = RLoc p /\ fetch (memory s) p = Some (wide 30) /\
      fetch (memory s) (node_mapped 1) = Some (wide 50))
    (fun s e => memory s = twin_heap /\ only_allocation e) (State twin_heap 4).
Proof.
  destruct twin_tables as [f Pair].
  pose proof (subscript_borrowed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (node_key 1) (key32 3) (wide 0) index_steady index_order
    ltac:(intros x [z [-> I]]; constructor; exact I) Pair (or_introl eq_refl) eq_refl) as Step.
  eapply wp_mono; [exact Step| |auto].
  intros s r [_ Run].
  assert (Hit : forall j,
    map_subscript gnu_example kernel_layout natural_order (at_cell 0) (key32 3) j (State twin_map 2) =
    Some (Returned (State twin_map 2) (RLoc (mapped_place 0 0 0)))) by (intros; reflexivity).
  destruct Run as [o [[j End] Post]].
  specialize (End j (Nat.le_refl j)). rewrite Hit in End. injection End as <-.
  destruct Post as [[i [found [t' [b [k [v [_ [_ [_ [-> [W [Get [Val _]]]]]]]]]]]]] [U _ _ _]].
  assert (P : mapped_place 0 0 0 = mapped_place 0 (subscript_generation found 0) i)
    by exact (f_equal (fun a => match a with RLoc p => p | _ => at_cell 0 end) W).
  rewrite <- P in Val.
  change (Some (wide 30) = Some v) in Val. injection Val as <-.
  exists (node_mapped b). split; [reflexivity|]. split; [exact Get|].
  destruct (node_row _ _ _ 0 1 (table_nodes _ _ _ _ _ U) eq_refl) as (h & row & R & Read & _).
  change (Some (key32 3, wide 50) = Some row) in R. injection R as <-.
  unfold node_mapped. eapply fetch_member; [exact Read|reflexivity].
Qed.

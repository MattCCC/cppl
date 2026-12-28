(* The successful expression reply moves a table into the caller.
   Locate its owner in operand.value()
   before calling the reduced-expression copy constructor. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableTree NativeUnrTableSites NativeUnrTableStored
  NativeUnrTableRegistrationOwnership NativeUnrTableSubtractCopy NativeUnrTableSubtractRelease
  NativeUnrTablePathConverted NativeUnrTablePathConvertText.
From CppL Require NativeCxxLogic NativeCxxHeapLogic NativeKernelOrderedTableRemovePure
  NativeKernelOrderedTableCopy NativeUnrSpecialValues.
Import ListNotations.
Local Open Scope nat_scope.

Definition operand_handoff E h q t rs z :=
  transferred E h q t rs z /\ NativeCxxLogic.below (next (blocks h)) (memory (blocks h)).

(* On a hit, the real copy constructor supplied this header. *)
Lemma copied_handoff : forall E h q t keys rs z,
  natural_table T_terms h q 0 t keys -> rows t = enc_terms rs -> rows_fit rs ->
  operand_handoff E h q t rs z.
Proof.
  intros * Table Rows Fit. split.
  - exact (transfer_result E _ _ _ _ _ z Table (held_table _ _ _ _ _ _ Table Rows Fit)).
  - exact (proj2 (proj2 (proj2 (proj2 Table)))).
Qed.

(* On a miss, write_cache returns save_storage with this temporary
   header above the entire cache. *)
Lemma saved_handoff : forall E h t rs z,
  let donor := placed (table_object t) h in let q := next (blocks h) in
  NativeCxxLogic.below q (memory (blocks h)) -> transferred E donor q t rs z ->
  operand_handoff E donor q t rs z.
Proof.
  intros * Below Transfer. split; [exact Transfer|].
  cbn [donor q placed blocks next memory]. apply NativeCxxLogic.below_cons.
  - exact (NativeCxxLogic.below_later _ _ _ Below (Nat.le_succ_diag_r _)).
  - apply Nat.lt_succ_diag_r.
Qed.

Definition operand_store_at M d c h q t z :=
  let prior := shed_header q h in
  let value := delivered_at z (owner_of t) in
  HStore (State [] c) (State (update d (Cell 0 value) M) c) (blocks prior)
    (operation prior) (asked prior).

Definition copy_argument (M : NativeCxxLogic.heap) d c rs z
    (use : hstore -> spot -> tree -> Prop) E :=
  lookup d M = Some (Cell 0 (operand_box true (enc_expression rs z))) /\
  (forall store vs tree,
     spot_fetch store vs = Some (expression_at tree z) -> next (client store) = c ->
     holds_terms (memory (blocks store)) tree rs ->
     NativeCxxLogic.below (next (blocks store)) (memory (blocks store)) ->
     use store vs tree) /\
  forall h q t,
    operand_handoff E h q t rs z ->
    let store := operand_store_at M d c h q t z in
    let bits := delivered_at z (owner_of t) in
    lookup d (memory (autos store)) = Some (Cell 0 bits) /\
    NativeUnrSpecialValues.lies eq (memory (blocks store)) (operand_box true (enc_expression rs z))
      bits (NativeKernelOrderedTableCopy.preorder t) /\
    spot_fetch store (Auto (payload d)) = Some (expression_at t z) /\
    use store (Auto (payload d)) t.

Theorem use_operand : forall M d c rs z (use : hstore -> spot -> tree -> Prop) E,
  lookup d M = Some (Cell 0 (operand_box true (enc_expression rs z))) ->
  (forall store vs tree,
     spot_fetch store vs = Some (expression_at tree z) -> next (client store) = c ->
     holds_terms (memory (blocks store)) tree rs ->
     NativeCxxLogic.below (next (blocks store)) (memory (blocks store)) ->
     use store vs tree) ->
  copy_argument M d c rs z use E.
Proof.
  intros * Lookup Run. split; [exact Lookup|]. split; [exact Run|].
  intros h q t [(_ & _ & Ownership & Held & Free) Below] store bits.
  assert (Stored : lookup d (memory (autos store)) = Some (Cell 0 bits))
    by exact (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Lookup).
  assert (Get : spot_fetch store (Auto (payload d)) = Some (expression_at t z)).
  { change (fetch (memory (autos store)) (payload d) = Some (expression_at t z)). unfold fetch.
    change (root (payload d)) with d. rewrite Stored. reflexivity. }
  split; [exact Stored|]. split; [exact Ownership|]. split; [exact Get|].
  exact (Run store _ t Get eq_refl Held (NativeKernelOrderedTableRemovePure.below_dropped _ q _ Below)).
Qed.

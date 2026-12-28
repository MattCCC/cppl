(* The successful #440 reply identifies the donor.  A hit copies the
   selected node.  A miss moves the local expression after write_cache.
   The caller reads the payload of that return, including for empty maps. *)
From Stdlib Require Import List ZArith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLogic NativeUnrTableTree NativeUnrTableSites
  NativeUnrTableStored NativeUnrTableRegistrationOwnership NativeUnrTableSubtractText
  NativeUnrTableSubtractCopy NativeUnrTableSubtractRelease NativeUnrTableCache
  NativeUnrTableSave NativeUnrTablePathConverted NativeUnrTablePathConvertText NativeUnrTablePathWrapDonor.
From CppL Require NativeCxxLogic NativeKernelLinear NativeKernelOrderedTableCopy
  NativeUnrTableSubtractResult NativeUnrSpecialValues NativeUnrTableStaticProductHeader.
Import ListNotations.
Local Open Scope nat_scope.

Definition active_payload M d c rs z (use : hstore -> spot -> tree -> Prop) E h q t :=
  let store := operand_store_at M d c h q t z in
  let bits := delivered_at z (owner_of t) in
  transferred E h q t rs z /\
  lookup d (memory (autos store)) = Some (Cell 0 bits) /\
  NativeUnrSpecialValues.lies eq (memory (blocks store)) (operand_box true (enc_expression rs z))
    bits (NativeKernelOrderedTableCopy.preorder t) /\
  spot_fetch store (Auto (payload d)) = Some (expression_at t z) /\
  use store (Auto (payload d)) t.

Definition copy_sources M d c rs z use E :=
  copy_argument M d c rs z use E /\
  (forall L a ds limits G r St g B m op j t v res f,
    NativeKernelLinear.builder_at L a ds limits G r St ->
    decision E L a g B m op j t v res f (Normal (CReturn (successful rs z))) ->
    exists full q fresh ix node,
      res = Normal (ix,true) /\ nth_error (cells t) ix = Some node /\
      (exists te, copied_to E (cache_store L v a g ix B m op j) (mapped node) te rs z (ready_header full q)) /\
      active_payload M d c rs z use E full q fresh) /\
  forall h te ys x answer,
    NativeCxxLogic.below (next (blocks h)) (memory (blocks h)) ->
    saved_return ys x answer = Normal (CReturn (successful rs z)) ->
    save_storage E h te ys x answer ->
    active_payload M d c rs z use E (placed (table_object te) h) (next (blocks h)) te.

Theorem returned_copy : forall M d c rs z use E,
  copy_argument M d c rs z use E -> copy_sources M d c rs z use E.
Proof.
  intros * Run. split; [exact Run|]. destruct Run as (_ & _ & Run).
  split.
  - intros L a ds limits G r St g B m op j t v res f Builder Decision.
    destruct (NativeUnrTableStaticProductHeader.copied_operand _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Builder Decision)
      as (ys & x & full & q & fresh & ix & node & Hit & At & Read & Eq & Table & Rows & Fit & Wide).
    injection Eq as RowsEq ZEq. apply NativeUnrTableSubtractResult.terms_inj in RowsEq. subst ys x.
    pose proof (copied_handoff E _ _ _ _ _ z Table Rows Fit) as Move.
    exists full,q,fresh,ix,node. split; [exact Hit|]. split; [exact At|]. split; [exact Read|].
    exact (conj (proj1 Move) (Run _ _ _ Move)).
  - intros h te ys x [out|e] Low Eq Storage; [|discriminate].
    injection Eq as RowsEq ZEq. apply NativeUnrTableSubtractResult.terms_inj in RowsEq. subst ys x.
    pose proof (saved_handoff E h te rs z Low Storage) as Move.
    exact (conj (proj1 Move) (Run _ _ _ Move)).
Qed.

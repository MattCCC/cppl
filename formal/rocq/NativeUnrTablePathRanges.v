(* The range header is a member of Builder. Its row order and its
   numeric bounds follow from the existing linear evaluator invariant. *)
From Stdlib Require Import List ZArith Arith Lia Sorting.Sorted.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeKernelObjects
  NativeKernelEncoding NativeKernelLinearState NativeKernelOrderedTable NativeUnrTarget NativeUnrMachine
  NativeUnrKernelMembers NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLogic
  NativeUnrTableTree NativeUnrTableSites NativeUnrTableStored NativeUnrTableAgreement
  NativeUnrSpecialSource NativeUnrTableBuilder.
From CppL Require NativeCxxLogic NativeKernelLinear NativeKernelLinearValues.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition ranges a := NativeCxxValue.member (at_cell a) F_ranges_.
Definition range_link a M B m cq gq t :=
  table_in B cq gq t /\ NativeCxxLogic.below m B /\
  fetch M (ranges a) = Some (map_value T_ranges (rows t)).

Lemma ranges_owner : forall a, own_object (ranges a).
Proof.
  intros. split; [reflexivity|]. constructor; [exists F_ranges_; reflexivity|constructor].
Qed.

Lemma ranges_map : forall M a g pc pl lv r vars st vt xt dt rt n,
  lookup a M = Some (Cell g (enc_builder pc pl lv r vars st vt xt dt rt)) ->
  map_at T_ranges (map range_row rt) g (State M n) (ranges a).
Proof.
  intros. eexists. split; [exact H|]. split; [left; reflexivity|reflexivity].
Qed.

Theorem ranges_birth : forall E h M a pc pl q first count,
  let c := next (blocks h) in
  let B := blocks (placed (table_object Leaf) h) in
  let vars := empty_builder pc pl q first count in
  NativeCxxLogic.below c (memory (blocks h)) ->
  truns E kernel_special (TRunning (TCall false T_ranges 127 [] TReturn) [] h)
    [Action Control; Action Control] [] (TRunning (TReturn (HVal (table_object Leaf))) [] h) /\
  range_link a (memory (born vars (State M a))) (memory B) (next B) c 0 Leaf.
Proof.
  intros * Below. split; [apply default_member_run|].
  destruct (divisions_header h Below) as [Table Bound].
  split; [exact Table|]. split; [exact Bound|].
  unfold fetch. change (root (ranges a)) with a.
  cbn [born memory next lookup]. now rewrite Nat.eqb_refl.
Qed.

Theorem range_ready : forall M a ds limits G r St B m cq gq t,
  NativeKernelLinear.builder_at M a ds limits G r St ->
  range_link a M B m cq gq t ->
  exists g rt,
    (forall c, map_at T_ranges (map range_row rt) g (State M c) (ranges a)) /\
    range_table rt St /\ rows t = map range_row rt /\ keyed_by t (map fst rt) /\
    every (fun row => fits_index (fst row) /\ fits_wide (fst (snd row)) /\ fits_wide (snd (snd row))) rt.
Proof.
  intros * Builder (_ & _ & Field).
  destruct (NativeKernelLinearValues.builder_at_parts _ _ _ _ _ _ _ Builder)
    as (g & pc & pl & lv & hints & vt & xt & dt & rt & Look &
        (_ & _ & _ & _ & Ranges & _ & (_ & _ & _ & Fit) & _) & _).
  assert (Map : forall c, map_at T_ranges (map range_row rt) g (State M c) (ranges a)).
  { intros c. eapply ranges_map. exact Look. }
  assert (Rows : rows t = map range_row rt).
  { pose proof (map_fetch _ _ _ _ _ (Map 0)) as Old.
    cbn [memory] in Old. rewrite Field in Old. now injection Old. }
  exists g,rt. split; [exact Map|]. split; [exact Ranges|]. split; [exact Rows|]. split; [|exact Fit].
  split; [exact (ranges_indexed _ _ Rows)|]. split.
  - apply (proj1 (sorted_mapped _ _ fst (fun a b => fst a < fst b) lt rt ltac:(intros; reflexivity))).
    exact (proj1 Ranges).
  - rewrite Forall_map. apply every_forall in Fit.
    eapply Forall_impl; [|exact Fit]. intros row Ready. exact (proj1 Ready).
Qed.

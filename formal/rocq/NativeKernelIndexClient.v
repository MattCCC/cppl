From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax CheckedSubstitution NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes NativeKernelBoxes NativeKernelInterface NativeKernelReturnCallOrder NativeKernelIndexParameterOrder NativeKernelIndexOrderExact NativeKernelIndexOrderClock NativeKernelDepth NativeKernelIndexOrderAgreement.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.

Local Abbreviation index_id := ltac:(function_number "kernel/src/substitution.cpp" "checked_index_add" 0) (only parsing).
Local Open Scope nat_scope.

Definition route_add (add : rv -> rv -> exec rv) refuse i args :=
  if Pos.eqb i index_id then
    match args with [a;b] => add a b | _ => undefined end
  else kernel refuse i args.

Definition with_index_order order refuse :=
  route_add (ordered_add order refuse) refuse.

Theorem route_index : forall order refuse a b,
  with_index_order order refuse index_id [a;b] = ordered_add order refuse a b.
Proof. reflexivity. Qed.

Theorem route_other : forall order refuse i args, i <> index_id ->
  with_index_order order refuse i args = kernel refuse i args.
Proof.
  intros * Diff. unfold with_index_order,route_add. now rewrite (proj2 (Pos.eqb_neq _ _) Diff).
Qed.

Theorem index_client : forall order refuse a b i n k l M m,
  below m M -> gives M a (VInt k (Z.of_nat i)) -> gives M b (VInt l (Z.of_nat n)) -> fits_index i -> fits_index n ->
  k = KU 32 -> l = KU 32 \/ l = KI 32 ->
  pure (ordered_add order refuse a b) M m
    (computes (checked_index_add index_bound i n) (fun j => V_index j) fits_index)
    (overflows (checked_index_add index_bound i n)).
Proof.
  intros * Below A B I N -> L.
  assert (Args : index_arguments M a b i n) by (split; [exact A|split; [exists l; auto|auto]]).
  exists (index_outcome M m i n). split; [now apply index_stabilizes|].
  unfold index_outcome,checked_index_add. destruct (Nat.ltb_spec (i+n) index_bound).
  - leave. exists (i+n). split; [reflexivity|]. split; [reflexivity|].
    pose proof index_bound_value. numerals. lia.
  - leave. right. auto.
Qed.

Theorem index_next_binder : forall order refuse a i M m,
  below m M -> gives M a (V_index i) -> fits_index i ->
  pure (ordered_add order refuse a (RVal (VInt (KI 32) 1))) M m
    (computes (checked_index_add index_bound i 1) (fun j => V_index j) fits_index)
    (overflows (checked_index_add index_bound i 1)).
Proof.
  intros. eapply (index_client order refuse a _ i 1); eauto; [reflexivity|unfold fits_index; lia].
Qed.

Theorem index_call_then : forall A order refuse M m a b i n (k : rv -> exec A) Q (E : state -> exception_kind -> Prop),
  below m M -> index_arguments M a b i n ->
  (i+n < index_bound -> wp (k (RVal (V_index (i+n)))) Q E (State M (S (S (S (S m)))))) ->
  (index_bound <= i+n -> E (State M (S (S (S (S m))))) SubstitutionFailure) ->
  wp (chain (ordered_add order refuse a b) k) Q E (State M m).
Proof.
  intros * Below Args Ok Fail. apply wp_chain.
  exists (index_outcome M m i n). split; [now apply index_stabilizes|].
  unfold index_outcome. destruct (Nat.ltb_spec (i+n) index_bound); auto.
Qed.

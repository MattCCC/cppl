From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder KernelEntry NativeKernelCallSites NativeKernelLogic NativeKernelInterface NativeKernelIndexSyntax NativeKernelObjects NativeKernelEncoding
  NativeKernelBinaryParameterOrder NativeKernelSlotExchange NativeKernelIndexClient NativeKernelIndexOrderAgreement NativeKernelIndexOperands
  NativeKernelValues NativeKernelSizes NativeKernelBoxes NativeKernelIndexSiteValues NativeKernelIndexSiteOrder NativeCxxParameterCell
  NativeKernelIndexParameterOrder NativeKernelIndexOrderExact NativeKernelImmediateCall.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Abbreviation index_id := ltac:(function_number "kernel/src/substitution.cpp" "checked_index_add" 0) (only parsing).

Definition index_finish E call px py :=
  match kernel_function index_id with
  | Some f =>
    match fn_body f with
    | Some stmt =>
      continue_body kernel_names kernel_global kernel_layout E kernel_tables call (scope_of f)
        (ByValue index_type) stmt [("amount",BObj index_type py);("index",BObj index_type px)]
    | None => undefined
    end
  | None => undefined
  end.

Definition bind_two E a b (k : place -> place -> exec rv) :=
  chain (into E kernel_layout index_type a) (fun x =>
    with_cell x (fun p =>
      chain (into E kernel_layout index_type b) (fun y =>
        with_cell y (k p)))).

Lemma index_ordered_cells : forall E call a b,
  index_ordered false E call a b = bind_two E a b (index_finish E call).
Proof. reflexivity. Qed.

Lemma index_reversed_cells : forall E call a b,
  index_ordered true E call a b = bind_two E b a (fun q p => index_finish E call p q).
Proof. reflexivity. Qed.

Definition enter_operand E u (k : place -> exec rv) :=
  chain (act u) (fun r => chain (into E kernel_layout index_type r) (fun x => with_cell x k)).

Definition grouped_operands E u v (k : place -> place -> exec rv) :=
  enter_operand E u (fun p => enter_operand E v (k p)).

Definition unchanged_operand M u r :=
  forall d t, extends M (memory t) -> act u d t = Some (Returned t r).

Lemma index_conversion : forall E M n r k z, gives M r (VInt k z) ->
  forall d, into E kernel_layout index_type r d (State M n) =
    Some (Returned (State M n) (VInt (KU 32) (convert (KU 32) z))).
Proof.
  intros E M n [v|p|p] k z Given d; [cbn [gives] in Given; now subst v| |contradiction].
  pose proof (loaded_at (VInt k z) (State M n) p d eq_refl Given) as Hit.
  unfold index_type,into. cbn [obtain]. unfold chain. now rewrite Hit.
Qed.

Lemma parameter_extends : forall M n x, below n M -> extends M (memory (extended (State M n) x)).
Proof.
  intros * Below. cbn [extended memory next]. eapply extends_cons; [apply extends_refl|exact Below|lia].
Qed.

Theorem group_conversion : forall M n E u v a b k z finish, below n M ->
  unchanged_operand M u a -> unchanged_operand M v b -> gives M a (VInt k z) ->
  forall d, grouped_operands E u v finish d (State M n) = bind_two E a b finish d (State M n).
Proof.
  intros * Below U V Value d. unfold grouped_operands,enter_operand,bind_two,chain.
  rewrite (U d (State M n) (extends_refl M)).
  rewrite (index_conversion E M n a k z Value d).
  rewrite <- !opened_value. unfold close_value.
  now rewrite (V d _ (parameter_extends M n _ Below)).
Qed.

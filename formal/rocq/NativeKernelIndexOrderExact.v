From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax CheckedSubstitution NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes NativeKernelBoxes NativeKernelInterface NativeKernelReturnCallOrder NativeKernelIndexParameterOrder.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.

Local Abbreviation index_id := ltac:(function_number "kernel/src/substitution.cpp" "checked_index_add" 0) (only parsing).
Definition index_ordered (reverse : bool) refuse call a b :=
  if reverse then index_reversed refuse call a b
  else kernel_body refuse call index_id [a;b].

Theorem index_order_exact : forall (reverse : bool) refuse call a b i n k l M m,
  below m M -> gives M a (VInt k (Z.of_nat i)) -> gives M b (VInt l (Z.of_nat n)) -> fits_index i -> fits_index n ->
  k = KU 32 -> l = KU 32 \/ l = KI 32 ->
  pure (index_ordered reverse refuse call a b) M m
    (computes (checked_index_add index_bound i n) (fun j => V_index j) fits_index) (fun e => e = SubstitutionFailure /\ checked_index_add index_bound i n = None).
Proof.
  intros reverse refuse call a b i n k l M m B A1 A2 I N -> L. pose proof index_bound_value as IB. numerals. unfold checked_index_add.
  destruct reverse; unfold index_ordered.
  1: let f := constr:(fun x y => index_reversed refuse call x y) in
  let r := eval residual in f in let e := eval cbv beta in (r a b) in
    change (index_reversed refuse call a b) with e.
  2: enter.
  all: destruct L as [-> | ->]; repeat bind; run.
  all: try (leave; split; [reflexivity|]; destruct (Nat.ltb_spec (i + n) index_bound); [lia | reflexivity]).
  all: leave; destruct (Nat.ltb_spec (i + n) index_bound); try lia; eexists; split; [reflexivity|]; split; [do 2 f_equal; lia | numerals; lia].
Qed.

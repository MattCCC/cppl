From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax CheckedSubstitution NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes NativeKernelBoxes NativeKernelInterface NativeKernelReturnCallOrder NativeKernelIndexParameterOrder NativeKernelIndexOrderExact.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.

Local Abbreviation index_id := ltac:(function_number "kernel/src/substitution.cpp" "checked_index_add" 0) (only parsing).
Local Open Scope nat_scope.

Theorem index_order_clock : forall (reverse : bool) refuse call a b i n k l M m,
  below m M -> gives M a (VInt k (Z.of_nat i)) -> gives M b (VInt l (Z.of_nat n)) -> fits_index i -> fits_index n ->
  k = KU 32 -> l = KU 32 \/ l = KI 32 ->
  wp (index_ordered reverse refuse call a b)
    (fun t r => t = State M (S (S (S (S m)))) /\ r = RVal (V_index (i+n)) /\ i+n < index_bound)
    (fun t e => t = State M (S (S (S (S m)))) /\ e = SubstitutionFailure /\ index_bound <= i+n)
    (State M m).
Proof.
  intros reverse refuse call a b i n k l M m B A1 A2 I N -> L. pose proof index_bound_value as IB. numerals.
  destruct reverse; unfold index_ordered.
  1: let f := constr:(fun x y => index_reversed refuse call x y) in
  let r := eval residual in f in let e := eval cbv beta in (r a b) in
    change (index_reversed refuse call a b) with e.
  2: enter.
  all: destruct L as [-> | ->]; run.
  all: first [lia | split; [do 2 f_equal; lia | lia]].
Qed.

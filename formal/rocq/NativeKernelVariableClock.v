(* The variable factories use local cells and do not request storage.
   Keep the exact cost, as the next argument runs at this counter. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelIntFactTerms NativeKernelFloatFactTerms NativeKernelDepth.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Local Ltac run_variable :=
  intros refuse a k i M n B A I; numerals; enter; inline_terms;
  repeat first [lazymatch goal with |- wp (copy _ ?v) _ _ _ =>
      eapply (wp_now _ _ _ v); [intros; reflexivity|] end | step];
  split; reflexivity.

Lemma int_var_clock : forall refuse a k i M n,
  below n M -> gives M a (VInt k (Z.of_nat i)) -> fits_index i ->
  wp (kernel refuse (ints "var" 0) [a])
    (fun s r => s = State M (S (S n)) /\ yields (enc_of_term (Var i)) r)
    (fun _ _ => False) (State M n).
Proof.
  run_variable.
Qed.

Lemma float_var_clock : forall refuse a k i M n,
  below n M -> gives M a (VInt k (Z.of_nat i)) -> fits_index i ->
  wp (kernel refuse (floats "var" 0) [a])
    (fun s r => s = State M (S (S n)) /\ yields (enc_of_term (Var i)) r)
    (fun _ _ => False) (State M n).
Proof.
  run_variable.
Qed.

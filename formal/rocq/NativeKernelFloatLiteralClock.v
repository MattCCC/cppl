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

Local Ltac run_constant :=
  intros refuse a F M n B A; enter; inline_terms;
  repeat (repeat first [lazymatch goal with |- wp (copy _ ?v) _ _ _ =>
      eapply (wp_now _ _ _ v); [intros; reflexivity|] end | step];
    try (split_if; try excluded));
  (split; [reflexivity | unfold yields; destruct F; cbn [fmt_number] in *;
    first [reflexivity | exfalso; lia]]).

Lemma float_zero_clock : forall refuse a F M n,
  below n M -> gives M a (V_fmt F) ->
  wp (kernel refuse (floats "zero" 0) [a])
    (fun s r => s = State M (3+n) /\ yields (enc_of_term (FLit F 0)) r)
    (fun _ _ => False) (State M n).
Proof. run_constant. Qed.

Lemma float_negative_zero_clock : forall refuse a F M n,
  below n M -> gives M a (V_fmt F) ->
  wp (kernel refuse (floats "negative_zero" 0) [a])
    (fun s r => s = State M (4+n) /\ yields (enc_of_term (FLit F (nzero_bits F))) r)
    (fun _ _ => False) (State M n).
Proof. run_constant. Qed.

Lemma float_one_clock : forall refuse a F M n,
  below n M -> gives M a (V_fmt F) ->
  wp (kernel refuse (floats "one" 0) [a])
    (fun s r => s = State M (4+n) /\ yields (enc_of_term (FLit F (one_bits F))) r)
    (fun _ _ => False) (State M n).
Proof. run_constant. Qed.

Lemma float_precision_clock : forall refuse a F M n,
  below n M -> gives M a (V_fmt F) ->
  wp (kernel refuse (floats "precision" 0) [a])
    (fun s r => s = State M (1+n) /\ yields (VInt (KU 16) (Z.of_nat (prec_nat F))) r)
    (fun _ _ => False) (State M n).
Proof. run_constant. Qed.

(* The successful machine trace with no rows needs an actual normal
   return of the interpreter, even on a platform refusing all allocation.
   Neither empty map owns storage. Evaluate its copy without the general
   allocation alternative of wp_copy. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeCxxMaps NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelInterface NativeKernelLinearState
  NativeKernelLinear NativeWideEmpty NativeWideCaller NativeWideFrame.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.

Definition success_value z :=
  RVal (VExp (RClass C_Expression) (RClass C_CoreError) true (enc_expression [] z)).

Theorem no_storage_return : forall refuse a b x y M n,
  below n M -> gives M a (enc_expression [] x) -> gives M b (enc_expression [] y) ->
  in_kind (KI 128) x = true -> in_kind (KI 128) y = true ->
  in_kind (KI 128) (x - y) = true ->
  pure (builder_call refuse a b) M n (fun v => v = success_value (x - y)) nothing.
Proof.
  intros refuse a b x y M n B A C X Y Fit.
  apply wide_in_kind in X, Y. numerals. unfold builder_call. enter. repeat bind. shapes.
  repeat (lazymatch goal with |- wp (copy _ _) _ _ _ => fail | _ => step end).
  unfold copy at 1. rewrite expression_copies.
  change (owns_storage (enc_expression [] x)) with false. cbv iota. go.
  lazymatch goal with
  | |- wp _ _ _ (State ?Mc ?m) =>
    eapply (wp_each_row (fun _ s => s = State Mc m) M1)
  end.
  - eapply fetch_member; [exact F0 | reflexivity].
  - cbn [memory]. extends_tac.
  - reflexivity.
  - intros i r q s Hi. destruct i; discriminate.
  - intros s ->.
    repeat (lazymatch goal with |- wp (overflowing _ _ _ _) _ _ _ => fail | _ => step end).
    unfold overflowing. do 4 step.
    rewrite (convert_in_kind _ _ Fit). destruct (in_kind (KI 128) (x - y)) eqn:Ok;
      [|discriminate Fit].
    go. leave. reflexivity.
Qed.

Corollary exact_local_return : forall refuse x y,
  in_kind (KI 128) x = true -> in_kind (KI 128) y = true ->
  in_kind (KI 128) (x - y) = true ->
  pure (local_call refuse x y) [] 0 (fun v => v = success_value (x - y)) nothing.
Proof.
  intros. apply no_storage_return; first [apply below_nil | reflexivity | assumption].
Qed.

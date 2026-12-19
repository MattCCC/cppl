(* In Builder::subtract an empty right table leaves just the constant.
   Distinguish the two normal returns exactly. Storage failure is separate. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeCxxMaps NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelInterface NativeKernelLinearState
  NativeKernelLinear.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.

Abbreviation builder_subtract := ltac:(function_number "kernel/src/linear.cpp" "Builder::subtract" 0) (only parsing).

Definition empty_result rows z (ok : bool) (r : rv) : Prop :=
  if ok then r = RVal (VExp (RClass C_Expression) (RClass C_CoreError) true (enc_expression rows z))
  else exists e, r = RVal (VExp (RClass C_Expression) (RClass C_CoreError) false e) /\ core_error e.

Theorem subtract_empty : forall refuse a b rows x y M n,
  below n M -> gives M a (enc_expression rows x) -> gives M b (enc_expression [] y) ->
  in_kind (KI 128) x = true -> in_kind (KI 128) y = true ->
  pure (kernel refuse builder_subtract [a; b]) M n
    (empty_result rows (convert (KI 128) (x - y)) (in_kind (KI 128) (x - y))) only_allocation.
Proof.
  intros refuse a b rows x y M n B A C X Y.
  apply wide_in_kind in X, Y. numerals. enter. repeat bind. shapes.
  repeat (lazymatch goal with |- wp (copy _ _) _ _ _ => fail | _ => step end).
  lazymatch goal with |- wp (copy _ ?v) ?Q _ (State ?Mc ?m) =>
    assert (Hc : forall m', m <= m' -> Q (State Mc m') v);
    [|apply wp_copy; [copying_tac | apply Hc; lia | apply Hc; lia | failing; go]] end.
  intros m' Lm. cbv beta. go.
  eapply (wp_each_row (fun _ s => s = State ((m', Cell 0 (enc_expression rows x)) :: M1) (S m')) M1).
  - eapply fetch_member; [exact F0 | reflexivity].
  - cbn [memory]. extends_tac.
  - reflexivity.
  - intros i r q s Hi. destruct i; discriminate.
  - intros s ->.
    repeat (lazymatch goal with |- wp (overflowing _ _ _ _) _ _ _ => fail | _ => step end).
    unfold overflowing. do 4 step.
    destruct (in_kind (KI 128) (x - y)) eqn:Fit; go.
    + leave. unfold empty_result. rewrite ?Fit, convert_centers by lia. reflexivity.
    + leave. unfold empty_result. rewrite ?Fit. eexists. split; [reflexivity | eexists _, _; split; [|reflexivity]; lia].
Qed.

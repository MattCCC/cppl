From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelClockEffects NativeKernelBinaryEffects NativeKernelSlotExchange NativeKernelShiftedParameters
  NativeCxxHeapLogic NativeCxxParser NativeCxxEquations NativeKernelFunctionBindings NativeKernelValueExchange NativeKernelBinaryParameterOrder NativeKernelImmediateCall.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma blind_after : forall A B (m : exec A) (k : A -> exec B),
  heap_blind m ->
  (forall d s t v, m d s = Some (Returned t v) -> heap_blind (k v)) ->
  heap_blind (chain m k).
Proof.
  intros * Step Next d n. destruct (Step d n) as [[[j x|j e| |]|] Run].
  - destruct (Next d (State [] n) (State [] j) x (Run []) d j) as [o Hit].
    exists o. intros M. unfold chain. rewrite Run. apply Hit.
  - exists (Some (Raised j e)). intros M. unfold chain. now rewrite Run.
  - exists (Some Undefined). intros M. unfold chain. now rewrite Run.
  - exists (Some Terminated). intros M. unfold chain. now rewrite Run.
  - exists None. intros M. unfold chain. now rewrite Run.
Qed.

Definition cast_exit E layout ty v :=
  chain (into E layout ty (RVal v)) (fun w => NativeCxxMachine.ret (RVal w)).

Definition compute_return E layout ty op x y :=
  chain (binary E op x y) (cast_exit E layout ty).

Definition flat_target ty := match ty with RStr | RVec _ => false | _ => true end.

Lemma cast_flat : forall E layout ty v,
  flat_target ty = true -> heap_blind (cast_exit E layout ty v).
Proof.
  intros * T. unfold cast_exit. apply blind_chain; [|intros; apply blind_return].
  assert (Cast : into E layout ty (RVal v) = of_option (coerce layout conversion_depth ty v)).
  { destruct ty; try discriminate; reflexivity. }
  rewrite Cast. apply blind_optional.
Qed.

Theorem blind_direct_result : forall E layout ty op x y,
  flat_target ty = true -> heap_blind (binary E op x y) ->
  heap_blind (compute_return E layout ty op x y).
Proof. intros. apply blind_chain; [assumption|intros; now apply cast_flat]. Qed.

Theorem integer_return : forall E layout ty op k a l b,
  flat_target ty = true -> heap_blind (compute_return E layout ty op (VInt k a) (VInt l b)).
Proof. intros. apply blind_direct_result; [assumption|apply blind_binary_int]. Qed.

Theorem enum_return : forall E layout ty op k a l b,
  flat_target ty = true -> heap_blind (compute_return E layout ty op (VEnum k a) (VEnum l b)).
Proof. intros. apply blind_direct_result; [assumption|apply blind_binary_enum]. Qed.

Lemma concat_success : forall E x y d s t v,
  binary E BAdd (VStr x) (VStr y) d s = Some (Returned t v) ->
  v = VStr (String.append x y).
Proof.
  intros * Run. cbn [binary] in Run. unfold chain in Run.
  match type of Run with context [acquire E ?ds d s] =>
    destruct (acquire E ds d s) as [[| | |]|] end; try discriminate.
  now injection Run as _ <-.
Qed.

Theorem concat_return : forall E layout x y,
  heap_blind (compute_return E layout RStr BAdd (VStr x) (VStr y)).
Proof.
  intros. apply blind_after; [apply blind_binary_text|].
  intros * Run. rewrite (concat_success _ _ _ _ _ _ _ Run).
  apply blind_chain; [|intros; apply blind_return].
  change (heap_blind (of_option (coerce layout conversion_depth RStr (VStr (String.append x y))))).
  apply blind_optional.
Qed.

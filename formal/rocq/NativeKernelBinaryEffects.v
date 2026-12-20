From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelClockEffects.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma blind_integer : forall z, heap_blind (integer z).
Proof. intros [[k z]|]; [apply blind_return|apply blind_bad]. Qed.

Lemma blind_compare : forall k x l y, heap_blind (order_int k x l y).
Proof. intros. unfold order_int. destruct (both k l); [apply blind_return|apply blind_bad]. Qed.

Lemma blind_equality_int : forall k x l y,
  heap_blind (equality (VInt k x) (VInt l y)).
Proof.
  intros. cbn [equality]. destruct (arith BEq k x l y) as [[m z]|];
    [apply blind_return|apply blind_bad].
Qed.

Theorem blind_binary_int : forall E op k x l y,
  heap_blind (binary E op (VInt k x) (VInt l y)).
Proof.
  intros. destruct op; cbn [binary];
    first [apply blind_integer|apply blind_compare|
      apply blind_chain; [apply blind_equality_int|intros; apply blind_return]].
Qed.

Lemma blind_equality_text : forall a b, heap_blind (equality (VStr a) (VStr b)).
Proof. intros. cbn [equality]. apply blind_optional. Qed.

(* Concatenation can request storage. Its successful result and its
   exceptions are insensitive to the order of the parameter cells. *)
Theorem blind_binary_text : forall E op a b,
  heap_blind (binary E op (VStr a) (VStr b)).
Proof.
  intros. destruct op; cbn [binary];
    first [apply blind_return|apply blind_bad|
      apply blind_chain; [first [apply blind_equality_text|apply blind_acquire]|
        intros; apply blind_return]].
Qed.

Theorem blind_binary_enum : forall E op e a f b,
  heap_blind (binary E op (VEnum e a) (VEnum f b)).
Proof.
  intros. destruct op; cbn [binary equality];
    first [apply blind_chain; [apply blind_optional|intros; apply blind_return]|
      destruct (Pos.eqb e f); first [apply blind_bad|apply blind_return]].
Qed.

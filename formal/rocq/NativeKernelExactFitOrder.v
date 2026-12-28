From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeExecution NativeCxxValue NativeCxxInteger NativeCxxMachine
  NativeCxxLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees
  NativeKernelLogic NativeKernelTypes NativeKernelInterface NativeKernelArithmetic NativeKernelDescriptions NativeKernelListOrder
  NativeKernelHelperSelection NativeKernelNumericResults NativeKernelRepresentCases.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.
#[local] Ltac whole v ::= lazymatch v with enc_ty _ => idtac | enc_of_term _ => idtac | enc_of_prop _ => idtac | VVec _ _ => idtac | VObj _ _ => idtac end.

#[local] Hint Resolve inlined_term_literal inlined_term_primitive inlined_is_arithmetic inlined_arity : inlined_functions.
#[local] Hint Resolve describe_type_spec : kernel_specs.
Lemma selected_exact_fit : forall pick refuse a b o w s x y M n vx vy,
  lit_value w s x = Some vx -> lit_value w s y = Some vy ->
  represent_case pick refuse a b o w s x y M n.
Proof.
  intros pick refuse a b o w s x y M n vx vy Lx Ly B A1 A2 S W X Y O.
  destruct (supported_cases w s S) as [[-> ->] | Wr];
    [| assert (Nat.eqb w 0 = false) by (apply Nat.eqb_neq; lia); assert (int_ok w = true) by (apply machine_ok; lia)].
  all: represent_steps.
  Optimize Proof. Optimize Heap.
  all: abstract represent_close.
Qed.

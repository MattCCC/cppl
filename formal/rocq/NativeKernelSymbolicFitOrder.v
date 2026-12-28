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
Lemma selected_symbolic_fit : forall pick refuse a b o w s x y M n,
  lit_value w s x = None \/ lit_value w s y = None ->
  represent_case pick refuse a b o w s x y M n.
Proof.
  intros pick refuse a b o w s x y M n Symbolic B A1 A2 S W X Y O.
  destruct (lit_value w s x) as [vx|] eqn:Lx.
  1: assert (Ly : lit_value w s y = None) by (destruct Symbolic; congruence).
  all: represent_steps.
  all: abstract represent_close.
Qed.

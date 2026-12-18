(* Abstract exactly the unsequenced operand groups from the reduced
   checker body. Instantiating them with the interpreter recovers the
   original body by conversion. The alternative evaluator selects a
   permutation at seven-argument calls, leaving recursive callees alone. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder
  NativeCxxOperandProducts NativeCxxOperandSelection NativeCxxSemantics NativeKernelProgram NativeKernelInterface NativeKernelLogic.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition execution_of_guard :
    (platform -> bool -> list operand -> (list rv -> exec rv) -> exec rv) ->
    platform -> rv -> rv -> rv -> rv -> rv -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun E a b c d e f g =>
          kernel_body E (kernel E) (check_function "check_under" 0) [a; b; c; d; e; f; g]) in
        let body := eval residual in src in
        let grouped := eval pattern (@among rv) in body in
        lazymatch grouped with
        | ?h _ => exact h
        end).

Lemma original_guard : forall E a b c d e f g,
  execution_of_guard (@among rv) E a b c d e f g =
    kernel_body E (kernel E) (check_function "check_under" 0) [a; b; c; d; e; f; g].
Proof.
  intros E a b c d e f g.
  let t := eval unfold execution_of_guard in (execution_of_guard (@among rv) E a b c d e f g) in
  let t := eval cbv beta in t in exact (@eq_refl (exec rv) t).
Qed.

Definition guard_group (pick : selection) E fixed (us : list operand) (k : list rv -> exec rv) :=
  match fixed, us with
  | false, [_; _; _; _; _; _; _] => selected pick us k
  | _, _ => among E fixed us k
  end.

Definition reordered_guard pick := execution_of_guard (guard_group pick).

Lemma seven_selected : forall pick E a b c d e f g k,
  guard_group pick E false [a; b; c; d; e; f; g] k =
    selected pick [a; b; c; d; e; f; g] k.
Proof. reflexivity. Qed.

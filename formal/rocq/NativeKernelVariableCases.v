(* The same operand is present twice. Moving the middle operand first
   must preserve both its argument slot and both charges for the repeat. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Example repeated_variables : forall E sc env M n, below n M ->
  let u := fact_arg E sc env (variable_call (ints "var" 0) 1) in
  let v := fact_arg E sc env (variable_call (floats "var" 0) 0) in
  exists run, arranged (list rv) [u;v;u] [v;u;u] run /\
    ends (run (@NativeCxxMachine.ret (list rv))) (State M n)
      (Returned (State M (n + 6)) [index_value 1;index_value 0;index_value 1]).
Proof.
  intros E sc env M n B u v.
  assert (U : timed_operand M n u (index_value 1, 2)) by (apply timed_variable; auto; reflexivity).
  assert (V : timed_operand M n v (index_value 0, 2)) by (apply timed_variable; auto; reflexivity).
  assert (Steps : Forall2 (timed_operand M n) [u;v;u]
    [(index_value 1,2);(index_value 0,2);(index_value 1,2)]) by (repeat constructor; assumption).
  pose proof (choose_argument (list rv) [u] v [u] [u;u] _ (source_order _ [u;u])) as Plan.
  eexists. split; [exact Plan|].
  destruct (timed_evaluation _ _ _ _ Plan M n _ Steps n (@NativeCxxMachine.ret (list rv)) (le_n n))
    as [d0 Run]. exists d0. exact Run.
Qed.

Example cannot_skip_cells : forall E sc env M n, below n M ->
  ~ timed_operand M n (fact_arg E sc env (variable_call (ints "var" 0) 0)) (index_value 0, 0).
Proof.
  intros E sc env M n B Free.
  destruct (Free n (le_n n)) as [d FreeAt].
  destruct (timed_variable E sc env M n (ints "var" 0) 0 B eq_refl n (le_n n)) as [j Cost].
  specialize (FreeAt (d+j) ltac:(lia)). rewrite Cost in FreeAt by lia.
  cbn [snd] in FreeAt. injection FreeAt. lia.
Qed.

(* The falsity-elimination case has a nullary argument call. Inspect
   the captured factory body, including parameter and result handling. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelInterface.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Abbreviation make_falsity := ltac:(function_number "kernel/include/cppl/kernel/proposition.hpp"
  "Proposition::falsity" 0) (only parsing).

Lemma falsity_observes : forall E call,
  observes (kernel_body E call make_falsity []).
Proof.
  intros E call. lazymatch goal with |- observes (kernel_body ?r ?k ?i ?args) =>
    let body := residual_body r k i args in change (observes body) end.
  leaf_observation.
Qed.

Definition guard_read sc e :=
  arithmetic_read sc e ||
  match e with ECall (EFunction i) [] => Pos.eqb i make_falsity | _ => false end.

Lemma guard_observation : forall E sc env e,
  guard_read sc e = true -> observes (act (fact_arg E sc env e)).
Proof.
  intros E sc env e Test. apply Bool.orb_true_iff in Test as [Read|Factory].
  - exact (numeric_observation E sc env e Read).
  - destruct e; try discriminate Factory. destruct e; try discriminate Factory.
    destruct l; try discriminate Factory. apply Pos.eqb_eq in Factory. subst.
    unfold fact_arg, argument_role. cbn [operand_of act]. rewrite eval_function.
    intros [|d] s t r Run; [discriminate|].
    exact (falsity_observes E (kernel_at E d) (S d) s t r Run).
Qed.

Lemma guard_roles : forall E f env es,
  forallb (guard_read (scope_of f)) es = true ->
  Forall (fun u => observes (act u)) (entry_roles E (kernel E) f env es).
Proof.
  intros E f env es. unfold entry_roles, call_roles.
  induction es as [|e es IH]; [constructor|].
  intros Test. apply Bool.andb_true_iff in Test as [First Rest].
  cbn [roles_in]. destruct (drops_self env e); [now apply IH|].
  constructor; [exact (guard_observation _ _ _ _ First)|now apply IH].
Qed.

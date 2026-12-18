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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelGuardOrder NativeKernelOrderScope
  NativeKernelTableSites NativeKernelWalkOrder NativeCxxOperandSelection.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition substitution_callers :=
  filter (fun fn => String.eqb (fn_file (snd fn)) "kernel/src/substitution.cpp") remaining_callers.

Definition walks_here (fn : positive * func) :=
  match walk_for never (fst fn) with
  | Some _ => Nat.eqb (length (fn_params (snd fn))) 3
  | None => false
  end.

Example substitution_sites :
  (length substitution_callers, forallb walks_here substitution_callers,
   length (in_builder (substitution_function "shift" 0)), length (in_builder (substitution_function "shift" 1)),
   length (in_builder (substitution_function "instantiate" 0)), length (in_builder (substitution_function "instantiate" 1))) =
  (4, true, 2, 8, 2, 8).
Proof. vm_compute. reflexivity. Qed.

Theorem substitution_caller_covered : forall E i f, In (i,f) kernel_functions ->
  at_heap_level f = false -> fn_file f = "kernel/src/substitution.cpp" -> effect_calls f <> [] ->
  length (fn_params f) = 3 /\ exists body, walk_for E i = Some body.
Proof.
  intros E i f Member Body File Nonempty.
  assert (All : forallb walks_here substitution_callers = true).
  { vm_compute. reflexivity. }
  apply forallb_forall with (x := (i,f)) in All.
  - unfold walks_here in All. cbn [fst snd] in All. unfold walk_for in *.
    repeat match goal with
    | H : context [if Pos.eqb i ?x then _ else _] |- _ => destruct (Pos.eqb i x)
    end; try discriminate.
    all: split; [now apply Nat.eqb_eq | eexists; reflexivity].
  - apply filter_In. split.
    + apply filter_In. split.
      * apply filter_In. split; [exact Member|]. cbn [snd]. now rewrite Body.
      * cbn [snd]. destruct (effect_calls f); [contradiction|reflexivity].
    + cbn [snd]. now rewrite File, String.eqb_refl.
Qed.

Example exhausted_walk : forall E pick i args Q X s,
  ~ wp (walks E pick 0 i args) Q X s.
Proof.
  intros E pick i args Q X s [o [[d Run] _]].
  specialize (Run d (le_n d)). discriminate.
Qed.

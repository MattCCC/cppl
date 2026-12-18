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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Section Cases.
Variable sc : scope.
Local Abbreviation run_arg := (eval kernel_names kernel_global kernel_layout plain_platform kernel_tables
  (kernel plain_platform) sc []).
Local Abbreviation lit z := (EInt z SufNone).

Example nested_arithmetic :
  let e := EBin BAdd (EBin BMul (lit 2) (lit 3)) (lit 1) in
  arithmetic_read sc e = true /\
  forall d s, run_arg e d s = Some (Returned s (RVal (VInt (KI 32) 7))).
Proof. split; reflexivity. Qed.

Example undefined_results : forall d s,
  run_arg (EBin BAdd (lit 2147483647) (lit 1)) d s = Some Undefined /\
  run_arg (EBin BShl (lit 1) (lit 32)) d s = Some Undefined /\
  run_arg (EBin BDiv (lit 3) (lit 0)) d s = Some Undefined.
Proof. intros. repeat split; reflexivity. Qed.

Example unsigned_wrap : forall d s,
  run_arg (EBin BAdd (EInt 4294967295 SufU) (lit 1)) d s =
    Some (Returned s (RVal (VInt (KU 32) 0))).
Proof. reflexivity. Qed.

Example exclude_side_effects :
  guard_read sc (EBin BAdd (EUn UPreInc (EId "depth" [])) (lit 1)) = false /\
  guard_read sc (EBin BAdd (EId "x" []) (EId "y" [])) = false /\
  guard_read sc (EBin BAdd (EStr "a") (EStr "b")) = false /\
  guard_read sc (EList [EId "x" []]) = false.
Proof. repeat split; reflexivity. Qed.

Example factory_identity :
  guard_read sc (ECall (EFunction make_falsity) []) = true /\
  guard_read sc (ECall (EFunction make_falsity) [lit 1]) = false /\
  guard_read sc (ECall (EId "Proposition::falsity" []) []) = false /\
  guard_read sc (ECall (EFunction (check_function "check_under" 0)) []) = false.
Proof. repeat split; reflexivity. Qed.
End Cases.

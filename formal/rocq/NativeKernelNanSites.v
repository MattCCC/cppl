From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
From CppL Require Import NativeKernelFloatFactoryStrategy NativeKernelFactoryRoutes NativeKernelFloatFactoryResults NativeKernelIntegerFactoryParts NativeKernelPremiseHeap NativeKernelPremisePlaces NativeKernelPredicateLiteral.
From CppL Require Import NativeKernelDynamicSchedule.
From CppL Require Import NativeKernelDynamicParts.
From CppL Require Import NativeKernelNanLocals NativeKernelScaleSites NativeKernelRowOwners.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition nan_test x e := ECall (EFunction (floats "f1" 0)) [EId x [];EId "f" [];e].
Definition tested_value (truth : bool) x e :=
  ECall (EFunction (if truth then floats "is1" 0 else floats "is0" 0)) [nan_test x e].
Definition is_nan e := tested_value true "FloatOp::IsNan" e.
Definition finite_input z := tested_value true "FloatOp::IsFinite" (row_index z).
Definition nan_id := floats "implies" 0.
Definition nan_args := [is_nan nan_index;is_nan nan_binary].
Definition finite_inner := [finite_input 0;tested_value false "FloatOp::IsNan" nan_binary].
Definition finite_args := [finite_input 1;ECall (EFunction nan_id) finite_inner].
Definition nan_test_site id p :=
  (Pos.eqb id (floats "nan_operand" 0) || Pos.eqb id (floats "finite_not_nan" 0)) &&
  calling nan_id p.
Definition nan_sites id f := filter (nan_test_site id) (after_scale id f).
Definition after_nan id f := filter (fun p => negb (nan_test_site id p)) (after_scale id f).

Lemma nan_split_sites : forall id f, Permutation (after_scale id f)
  (nan_sites id f ++ after_nan id f).
Proof. intros. exact (separate_sites (nan_test_site id) (after_scale id f)). Qed.

Theorem nan_code : by_function nan_sites =
  [(nan_id,nan_args);(nan_id,finite_args);(nan_id,finite_inner)].
Proof. vm_compute. reflexivity. Qed.

Theorem nan_owners : owner_sizes (fun _ => nan_sites) =
  [("nan_operand",1);("finite_not_nan",2)].
Proof. vm_compute. reflexivity. Qed.

Definition nan_signature sc :=
  (recognize_op sc "FloatOp::IsNan",recognize_op sc "FloatOp::IsFinite").
Definition nan_scopes (fn : positive * func) :=
  map (fun _ => nan_signature (scope_of (snd fn))) (nan_sites (fst fn) (snd fn)).
Theorem nan_lookup : flat_map nan_scopes kernel_functions =
  List.repeat (Some IsNan,Some IsFinite) 3.
Proof. vm_compute. reflexivity. Qed.

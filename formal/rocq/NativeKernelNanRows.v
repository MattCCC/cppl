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
From CppL Require Import NativeKernelNanSites.
From CppL Require Import NativeKernelNanTests.
From CppL Require Import NativeKernelNanPlans NativeKernelNestedRowResults.
From CppL Require Import NativeKernelNanCases.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Correspondence of the two helper expressions to the eight rows of
   FloatFacts that use their parameters. *)
Inductive nan_row : nat -> fop -> option nat -> Prop :=
| NanAddLeft  : nan_row 2 FAdd (Some 1)
| NanAddRight : nan_row 3 FAdd (Some 0)
| NanMulLeft  : nan_row 4 FMul (Some 1)
| NanMulRight : nan_row 5 FMul (Some 0)
| NanDivLeft  : nan_row 6 FDiv (Some 1)
| NanDivRight : nan_row 7 FDiv (Some 0)
| FiniteAdd   : nan_row 8 FAdd None
| FiniteMul   : nan_row 9 FMul None.

Definition helper_prop F o operand := FloatFacts.all2 F
  (match operand with
   | Some j => nan_conclusion o F j
   | None => finite_conclusion o F
   end).
Definition helper_args (operand : option nat) :=
  match operand with Some _ => nan_args | None => finite_args end.
Definition helper_code operand := bind_two (nan_call (helper_args operand)).
Definition helper_fn (operand : option nat) :=
  match operand with Some _ => floats "nan_operand" 0 | None => floats "finite_not_nan" 0 end.

Lemma nan_row_range : forall i, (exists o operand, nan_row i o operand) <-> 2 <= i < 10.
Proof.
  intros i. split.
  - intros (o & operand & Row). destruct Row;lia.
  - intros Range. do 10 (destruct i as [|i];[first [lia|eexists;eexists;constructor]|]). lia.
Qed.

Lemma nan_row_unique : forall i o k o' k', nan_row i o k -> nan_row i o' k' -> o = o' /\ k = k'.
Proof. intros * A B. destruct A;inversion B;now split. Qed.

Theorem nan_row_meaning : forall F i o arg, nan_row i o arg ->
  FloatFacts.float_row i [TFloat F] = Some (helper_prop F o arg).
Proof. intros * Row. destruct Row;reflexivity. Qed.

Definition helper_body arg :=
  match kernel_function (helper_fn arg) with
  | Some f => fn_body f
  | None => None end.

Theorem nan_return_code : forall arg,
  helper_body arg = Some (SBlock (SReturn (Some (helper_code arg)))).
Proof. intros [i|];vm_compute;reflexivity. Qed.

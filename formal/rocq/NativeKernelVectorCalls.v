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
From CppL Require Import NativeKernelGuardOrder NativeKernelOrderScope.
From CppL Require Import NativeKernelIndexedRead.
From CppL Require Import NativeKernelConditionalReturn NativeKernelRowOwners
  NativeKernelExtendedPartition NativeKernelMagnitudeSites NativeKernelMagnitudePartition
  NativeKernelStaticMovePartition NativeKernelIntegerFactoryParts NativeKernelPremisePlaces.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Select from the residual occurrences only. Check both the owners
   and the complete argument syntax against the parsed program. *)
Definition compare_input : site := (307%positive, [EIndex (EId "operands" []) (EInt 1%Z SufNone); EIndex (EId "operands" []) (EInt 0%Z SufNone)]).
Definition type_input : site := (333%positive, [EId "context_" []; EId "locals_" []; EIndex (EMember (EId "primitive" []) "arguments") (EInt 0%Z SufNone); EId "limits_" []]).
Definition bound_input : site := (425%positive, [ECall (EFunction 431%positive) [EId "type" []]; EUn UNeg (EInt 1%Z SufNone); EId "top" []]).
Definition vector_call (p : site) :=
  calling (fst compare_input) p || calling (fst type_input) p || calling (fst bound_input) p.
Definition vector_calls id f := filter vector_call (after_division id f).
Definition after_vectors id f := filter (fun p => negb (vector_call p)) (after_division id f).

Lemma split_vector_calls : forall id f, Permutation (after_division id f)
  (vector_calls id f ++ after_vectors id f).
Proof. intros. exact (separate_sites vector_call (after_division id f)). Qed.

Theorem vector_owners : owner_sizes (fun _ => vector_calls) =
  [("representability",1);("Builder::define_conversion",1);("Builder::bound",1)].
Proof. vm_compute. reflexivity. Qed.

Theorem vector_code : by_function vector_calls = [compare_input;type_input;bound_input].
Proof. vm_compute. reflexivity. Qed.

Lemma vector_alternatives : forall id f p, In (id,f) kernel_functions ->
  In p (vector_calls id f) -> p = compare_input \/ p = type_input \/ p = bound_input.
Proof.
  intros * Owner Site. assert (Member : In p (by_function vector_calls)).
  { unfold by_function. apply in_flat_map. exists (id,f). now split. }
  rewrite vector_code in Member. destruct Member as [<-|[<-|[<-|[]]]];auto.
Qed.

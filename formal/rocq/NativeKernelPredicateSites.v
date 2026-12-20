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
From CppL Require Import NativeKernelOutsideCall NativeKernelLimitsPartition NativeKernelBracedInteger NativeKernelIntegerFactoryNames NativeKernelIntegerFactoryLiterals NativeKernelBoxedField NativeKernelPremiseHeap NativeKernelTypes NativeKernelValues NativeKernelTrees NativeKernelFactSteps NativeKernelFactorySupply NativeKernelFactoryLeaves NativeKernelFactoryTypeCalls NativeKernelRecursiveExits.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition comparison_id := prop_header "Proposition::equality" 0.
Definition term_compare_id := term_header "Term::primitive" 0.
Definition prim_field field := EArrow (EId "primitive" []) field.
Definition bool_name := EId "kBoolean" [].
Definition equal_name := EId "PrimOp::Equal" [].
Definition bool_lit e := ECall (EFunction literal_id) [bool_name;e].
Definition positive_choice := ECond (EId "positive" []) (EInt 1 SufNone) (EInt 0 SufNone).
Definition pred_direct :=
  [type_expr (prim_field "type");EIndex (prim_field "arguments") (EInt 0 SufNone);
    EIndex (prim_field "arguments") (EInt 1 SufNone)].
Definition pred_negative :=
  [type_expr bool_name;
   ECall (EFunction term_compare_id) [equal_name;prim_field "type";prim_field "arguments"];
   bool_lit (EInt 0 SufNone)].
Definition pred_general :=
  [type_expr bool_name;EUn UDeref (EId "term" []);bool_lit positive_choice].

Definition predicate_test (p : site) :=
  calling comparison_id p &&
  match snd p with
  | EBraced _ [EId "kBoolean" []] :: _ | EBraced _ [EArrow _ _] :: _ => true
  | _ => false end.
Definition pred_sites id f := filter predicate_test (after_outside id f).
Definition after_predicate id f := filter (fun p => negb (predicate_test p)) (after_outside id f).

Lemma split_predicate : forall id f, Permutation (after_outside id f)
  (pred_sites id f ++ after_predicate id f).
Proof. intros. exact (separate_sites predicate_test (after_outside id f)). Qed.

Theorem predicate_code : by_function pred_sites =
  [(comparison_id,pred_direct);(comparison_id,pred_negative);(comparison_id,pred_general)].
Proof. vm_compute. reflexivity. Qed.

Theorem predicate_owner : owner_sizes (fun _ => pred_sites) = [("predicate",3)].
Proof. vm_compute. reflexivity. Qed.

Definition pred_signature sc :=
  (resolved kernel_names sc (TyName "Type" []), fields_of_class kernel_names (sc_class sc),
   enumerator kernel_names sc "kBoolean", scoped_lookup kernel_global sc "kBoolean",
   recognize_primitive sc "PrimOp::Equal").
Definition pred_bindings := (Some (RClass C_Type), @nil field, @None value, Some (enc_int 1 1), Some OEq).
Definition pred_scopes (fn : positive * func) :=
  map (fun _ => pred_signature (scope_of (snd fn))) (pred_sites (fst fn) (snd fn)).

Theorem predicate_lookup : flat_map pred_scopes kernel_functions = List.repeat pred_bindings 3.
Proof. vm_compute. reflexivity. Qed.

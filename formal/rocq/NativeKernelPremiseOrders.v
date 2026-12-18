(* No induction hypotheses or helper specifications at the interface.
   Calls below the current frame use the original interpreter and its
   closed checker theorem. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes Derived FloatFacts IntFacts NativeKernelUnder
  NativeCxxPlatform NativeCxxOperands NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelGuardSelection NativeKernelGuardProducts
  NativeKernelOrderedOpening NativeKernelOrderedInduction NativeKernelCheckRefinement.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Theorem premise_orders : forall pick E,
  (forall T base step, guard_case pick E (NEInd T base step)) /\
  (forall A evidence consequence, guard_case pick E (NEExE A evidence consequence)).
Proof.
  intros pick E.
  assert (Smaller : forall j, under_below E j).
  { intros j ds L G H pc pl pa b c pd depth P e N n _.
    exact (check_under_holds E ds L G H pc pl pa b c pd depth P e N n). }
  split.
  - intros T base step. exact (induction_order type_of_ok describe_kind_holds describe_in_context_holds
      pick E _ (Smaller _) T base step (le_n _)).
  - intros A evidence consequence. exact (opening_order type_of_ok describe_kind_holds describe_in_context_holds
      pick E _ (Smaller _) A evidence consequence (le_n _)).
Qed.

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
From CppL Require Import NativeKernelQuantifierPartition NativeKernelQuantifierSites NativeKernelPropositions NativeKernelSubstitution NativeKernelConnectiveConstructors NativeKernelFactoryTypeCalls NativeKernelBoxedField NativeKernelSpendingOrders NativeKernelCleanActions NativeKernelCleanInterleave NativeKernelTwoEvaluations NativeKernelRecursiveExits NativeKernelRowOwners.
From CppL Require Import CheckedSubstitution.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition existential_owner := goal_function "existential_premise" 0.
Definition premise_imp := prop_header "Proposition::implication" 0.
Definition premise_shift := substitution_function "shift" 1.
Definition existential_field name := EMember (EId "existential" []) name.
Definition premise_left := EUn UDeref (existential_field "body").
Definition shift_args := [EId "goal" [];EInt 1 SufNone;EInt 0 SufNone].
Definition premise_right := ECall (EFunction premise_shift) shift_args.
Definition existential_args := [premise_left;premise_right].
Definition existential_call := ECall (EFunction premise_imp) existential_args.
Definition existential_return := ECall (EFunction universal_id) [existential_field "binder";existential_call].

Definition existential_sites id f :=
  filter (fun p => Pos.eqb id existential_owner && calling premise_imp p) (after_quant_moves id f).
Definition after_existential id f :=
  filter (fun p => negb (Pos.eqb id existential_owner && calling premise_imp p)) (after_quant_moves id f).

Lemma existential_divide : forall id f, Permutation (after_quant_moves id f)
  (existential_sites id f ++ after_existential id f).
Proof. intros. exact (separate_sites (fun p => Pos.eqb id existential_owner && calling premise_imp p) (after_quant_moves id f)). Qed.

Theorem existential_code : by_function existential_sites = [(premise_imp,existential_args)].
Proof. vm_compute. reflexivity. Qed.

Theorem existential_count : owner_sizes (fun _ => existential_sites) = [("existential_premise",1)].
Proof. vm_compute. reflexivity. Qed.

Theorem existential_body :
  match kernel_function existential_owner with
  | Some f => fn_body f
  | None => None end = Some (SBlock (SReturn (Some existential_return))).
Proof. vm_compute. reflexivity. Qed.

Lemma existential_shape : forall id f i es, In (id,f) kernel_functions ->
  In (i,es) (existential_sites id f) -> i = premise_imp /\ es = existential_args.
Proof.
  intros * Owner Site.
  assert (Member : In (i,es) (by_function existential_sites)).
  { unfold by_function. apply in_flat_map. exists (id,f). now split. }
  rewrite existential_code in Member.
  destruct Member as [H|[]]. injection H as <- <-. now split.
Qed.

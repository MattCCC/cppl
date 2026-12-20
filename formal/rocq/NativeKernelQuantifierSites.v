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
From CppL Require Import NativeKernelPredicatePartition NativeKernelScalePartition NativeKernelPredicateSelection NativeKernelCheckPartition.
From CppL Require Import NativeKernelNanPartition NativeKernelPairReplay NativeKernelTwoEvaluations NativeKernelBracedInteger NativeKernelRecursiveExits NativeKernelQuantifierMove.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition universal_id := prop_header "Proposition::for_all" 0.
Definition quant_type := type_expr (EId "t" []).
Definition moved_p := ECall (EId "std::move" []) [EId "p" []].
Definition quant_inner (triple : bool) := if triple then ints "all2" 0 else universal_id.
Definition quant_first (triple : bool) := if triple then EId "t" [] else quant_type.
Definition quant_tail triple := [quant_first triple;moved_p].
Definition quant_action triple := ECall (EFunction (quant_inner triple)) (quant_tail triple).
Definition quant_args triple := [quant_type;quant_action triple].
Definition quant_test id x :=
  (Pos.eqb id (ints "all2" 0) || Pos.eqb id (ints "all3" 0)) && calling universal_id x.
Definition quant_sites id f := filter (quant_test id) (after_nan id f).
Definition after_quant_moves id f := filter (fun x => negb (quant_test id x)) (after_nan id f).

Lemma quant_split_sites : forall id f, Permutation (after_nan id f)
  (quant_sites id f ++ after_quant_moves id f).
Proof. intros. exact (separate_sites (quant_test id) (after_nan id f)). Qed.

Theorem quant_code : by_function quant_sites =
  [(universal_id,quant_args false);(universal_id,quant_args true)].
Proof. vm_compute. reflexivity. Qed.

Definition quant_scopes (fn : positive * func) :=
  map (fun _ => resolved kernel_names (scope_of (snd fn)) (TyName "Type" []))
    (quant_sites (fst fn) (snd fn)).

Theorem quant_resolutions : flat_map quant_scopes kernel_functions =
  List.repeat (Some (RClass C_Type)) 2.
Proof. vm_compute. reflexivity. Qed.

Theorem quant_owners : owner_sizes (fun _ => quant_sites) = [("all2",1);("all3",1)].
Proof. vm_compute. reflexivity. Qed.

Lemma quant_shape : forall id f i es, In (id,f) kernel_functions ->
  In (i,es) (quant_sites id f) ->
  i = universal_id /\ (exists triple, es = quant_args triple) /\ type_resolves (scope_of f).
Proof.
  intros * Owner Site.
  assert (Member : In (i,es) (by_function quant_sites)).
  { unfold by_function. apply in_flat_map. exists (id,f). now split. }
  assert (TypeName : In (resolved kernel_names (scope_of f) (TyName "Type" []))
                      (flat_map quant_scopes kernel_functions)).
  { apply in_flat_map. exists (id,f). split;[exact Owner|]. unfold quant_scopes.
    apply in_map_iff. exists (i,es). now split. }
  rewrite quant_resolutions in TypeName. apply repeat_spec in TypeName.
  rewrite quant_code in Member.
  destruct Member as [H|[H|[]]]; injection H as <- <-;split;[reflexivity| |reflexivity|];
    split;[now exists false|exact TypeName|now exists true|exact TypeName].
Qed.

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
From CppL Require Import NativeKernelStaticMoveSites NativeKernelStaticMovePartition.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition universal_id := prop_header "Proposition::for_all" 0.
Definition quant_type := type_expr (EId "t" []).
Definition moving_expr x := ECall (EId "std::move" []) [EId x []].
Definition moved_p := moving_expr "p".
Definition moved_inner := moving_expr "inner".
Definition quant_inner (triple : bool) := if triple then ints "all2" 0 else universal_id.
Definition quant_first (triple : bool) := if triple then EId "t" [] else quant_type.
Definition quant_tail triple := [quant_first triple;moved_p].
Definition quant_action triple := ECall (EFunction (quant_inner triple)) (quant_tail triple).
(* all2 and all3 name the statement under the outer binder, `Proposition inner =
   ..;`, before the call that binds it: the call makes a type and moves what the
   name stands for. *)
Definition quant_args := [quant_type;moved_inner].

Definition quant_test id x :=
  (Pos.eqb id (ints "all2" 0) || Pos.eqb id (ints "all3" 0)) && calling universal_id x.
Definition quant_sites id f := filter (quant_test id) (after_nan id f).
Definition after_quant_moves id f := filter (fun x => negb (quant_test id x)) (after_nan id f).

Lemma quant_split_sites : forall id f, Permutation (after_nan id f)
  (quant_sites id f ++ after_quant_moves id f).
Proof. intros. exact (separate_sites (quant_test id) (after_nan id f)). Qed.

(* In every call of the two functions one operand at most acts, beside names.
   Such a call is a static move site, so no site is left for the class above. *)
Theorem quant_sites_code : by_function quant_sites = [].
Proof. vm_compute. reflexivity. Qed.

Lemma quant_sites_none : forall id f p, In (id,f) kernel_functions -> ~ In p (quant_sites id f).
Proof.
  intros id f p Owner Site.
  assert (Member : In p (by_function quant_sites)).
  { unfold by_function. apply in_flat_map. exists (id,f). split;[exact Owner|exact Site]. }
  rewrite quant_sites_code in Member. exact Member.
Qed.

(* All calls that the bodies of all2 and all3 make, as the classes up to the
   static move sites hold them. *)
Definition quant_owner id := Pos.eqb id (ints "all2" 0) || Pos.eqb id (ints "all3" 0).
Definition quant_calls id f := if quant_owner id then cast_body id f else [].

Theorem quant_code : by_function quant_calls =
  [(universal_id,quant_tail false);(universal_id,quant_args);
   (ints "all2" 0,quant_tail true);(universal_id,quant_args)].
Proof. vm_compute. reflexivity. Qed.

(* These are the calls of the two bodies in the order of the text. *)
Theorem quant_calls_all :
  by_function (fun id f => if quant_owner id then body_sites f else []) = by_function quant_calls.
Proof. vm_compute. reflexivity. Qed.

Definition quant_scopes (fn : positive * func) :=
  map (fun _ => resolved kernel_names (scope_of (snd fn)) (TyName "Type" []))
    (quant_calls (fst fn) (snd fn)).

Theorem quant_resolutions : flat_map quant_scopes kernel_functions =
  List.repeat (Some (RClass C_Type)) 4.
Proof. vm_compute. reflexivity. Qed.

Theorem quant_owners : owner_sizes (fun _ => quant_calls) = [("all2",2);("all3",2)].
Proof. vm_compute. reflexivity. Qed.

Lemma quant_shape : forall id f i es, In (id,f) kernel_functions ->
  In (i,es) (quant_calls id f) ->
  ((i = universal_id /\ es = quant_args) \/
   (exists triple, i = quant_inner triple /\ es = quant_tail triple)) /\
  In (i,es) (cast_body id f) /\ type_resolves (scope_of f).
Proof.
  intros * Owner Site.
  assert (Member : In (i,es) (by_function quant_calls)).
  { unfold by_function. apply in_flat_map. exists (id,f). now split. }
  assert (TypeName : In (resolved kernel_names (scope_of f) (TyName "Type" []))
                      (flat_map quant_scopes kernel_functions)).
  { apply in_flat_map. exists (id,f). split;[exact Owner|]. unfold quant_scopes.
    apply in_map_iff. exists (i,es). now split. }
  rewrite quant_resolutions in TypeName. apply repeat_spec in TypeName.
  assert (Covered : In (i,es) (cast_body id f)).
  { unfold quant_calls in Site. destruct (quant_owner id);[exact Site|contradiction]. }
  rewrite quant_code in Member. split;[|split;[exact Covered|exact TypeName]].
  destruct Member as [H|[H|[H|[H|[]]]]];injection H as <- <-.
  - right. exists false. split;reflexivity.
  - left. split;reflexivity.
  - right. exists true. split;reflexivity.
  - left. split;reflexivity.
Qed.

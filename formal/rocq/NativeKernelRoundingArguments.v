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
From CppL Require Import NativeKernelVectorCalls.
From CppL Require Import NativeKernelBoundReader NativeKernelVectorReaders.
From CppL Require Import NativeKernelVectorReplay NativeKernelValues NativeKernelTypes NativeKernelFloatingFields NativeKernelFloatingCells.
From CppL Require FloatCell.
Import FloatingHints ListNotations.
#[local] Unset Lia Cache.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition rne_target := here "floating::Evaluator::rne_j".
Definition low_target := here "floating::low_bits".
Definition unsigned_expr := TyName "unsigned" [].
Definition half_spacing :=
  EBin BShr (EId "n" []) (ECast unsigned_expr (EId "k" [])).
Definition sticky_test := EBin BLogAnd (EUn UNot (EId "s" []))
  (EBin BEq (ECall (EFunction low_target) [EId "n" [];EId "k" []]) (EInt 0 SufNone)).
Definition rne_args := [half_spacing;sticky_test].
Definition rounding_site id f := filter (calling rne_target) (after_vectors id f).
Definition after_rounding id f := filter (fun p => negb (calling rne_target p)) (after_vectors id f).

Lemma split_rounding : forall id f, Permutation (after_vectors id f)
  (rounding_site id f ++ after_rounding id f).
Proof. intros. exact (separate_sites (calling rne_target) (after_vectors id f)). Qed.

Theorem rounding_owner : owner_sizes (fun _ => rounding_site) =
  [("floating::Evaluator::round_cell",1)].
Proof. vm_compute. reflexivity. Qed.

Definition rounding_unit (fn : positive * func) :=
  map (fun p => (p,resolved kernel_names (scope_of (snd fn)) unsigned_expr))
    (rounding_site (fst fn) (snd fn)).

Theorem rounding_code : flat_map rounding_unit kernel_functions =
  [((rne_target,rne_args),Some (RInt (KU 32)))].
Proof. vm_compute. reflexivity. Qed.

Lemma rounding_match : forall id f i es, In (id,f) kernel_functions ->
  In (i,es) (rounding_site id f) ->
  i = rne_target /\ es = rne_args /\
  resolved kernel_names (scope_of f) unsigned_expr = Some (RInt (KU 32)).
Proof.
  intros * Owner Site.
  assert (Member : In ((i,es),resolved kernel_names (scope_of f) unsigned_expr)
    (flat_map rounding_unit kernel_functions)).
  { apply in_flat_map. exists (id,f). split;[exact Owner|].
    unfold rounding_unit. apply in_map_iff. exists (i,es). now split. }
  rewrite rounding_code in Member. destruct Member as [Eq|[]]. injection Eq as <- <- <-. auto.
Qed.

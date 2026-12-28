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
From CppL Require Import Semantics NativeKernelConditionalReturn NativeKernelRowOwners
  NativeKernelExtendedPartition NativeKernelMagnitudeSites NativeKernelMagnitudePartition
  NativeKernelStaticMovePartition NativeKernelIntegerFactoryParts NativeKernelPremisePlaces.
From CppL Require Import NativeKernelVectorCalls.
From CppL Require Import NativeKernelBoundReader NativeKernelVectorReaders.
From CppL Require Import NativeKernelRnePartition NativeKernelRoundingArguments NativeKernelModulusClock NativeKernelLinear NativeKernelLinearWrap NativeKernelConversionBounds NativeKernelConversionWitness NativeKernelValues NativeKernelTypes NativeKernelRecursiveExits.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition limit_call i x := ECall (EFunction i) [EId x []].
Definition span_expr x y :=
  EBin BSub (limit_call high_id x) (limit_call low_id y).
Definition floor_args x y := [span_expr x y;limit_call mod_id "target"].
Definition floor_sites id f := filter (calling floor_id) (after_rounding id f).
Definition after_floor id f := filter (fun p => negb (calling floor_id p)) (after_rounding id f).

Lemma split_floor : forall id f, Permutation (after_rounding id f)
  (floor_sites id f ++ after_floor id f).
Proof. intros. exact (separate_sites (calling floor_id) (after_rounding id f)). Qed.

Theorem floor_sites_exact : by_function floor_sites =
  [(floor_id,floor_args "target" "from"); (floor_id,floor_args "from" "target")].
Proof. vm_compute. reflexivity. Qed.

Theorem floor_owners : owner_sizes (fun _ => floor_sites) = [("Builder::define_conversion",2)].
Proof. vm_compute. reflexivity. Qed.

Lemma floor_shape : forall id f i es, In (id,f) kernel_functions ->
  In (i,es) (floor_sites id f) ->
  i = floor_id /\ (es = floor_args "target" "from" \/ es = floor_args "from" "target").
Proof.
  intros * Owner Site.
  assert (Member : In (i,es) (by_function floor_sites)).
  { unfold by_function. apply in_flat_map. exists (id,f). now split. }
  rewrite floor_sites_exact in Member. destruct Member as [H|[H|[]]]; injection H as <- <-;auto.
Qed.

Definition limit_at env M x w s :=
  machine_width w /\ exists a, cell_named env x a /\
    fetch M a = Some (enc_int w (sign_number s)).
Definition conversion_types env M w s t u :=
  limit_at env M "from" w s /\ limit_at env M "target" t u.

Lemma limit_invoked : forall E sc env (M : heap) x p, x <> "std::is_same_v" ->
  cell_named env x p -> forall i d j, act (fact_arg E sc env (limit_call i x)) d (State M j) =
    kernel E i [RLoc p] d (State M j).
Proof.
  intros * Ne Name i d j. destruct (named_cell E sc env M x p Ne Name) as [Keep Read].
  unfold limit_call,fact_arg,argument_role in *; cbn [operand_of act] in *.
  rewrite eval_function. cbn [filter roles_in]. rewrite Keep.
  cbn [negb modes_for argument_units].
  cbn [NativeCxxOperands.operands interfere concerned kind role_of names_object operand_of in_turn act].
  unfold chain at 1. rewrite Read. reflexivity.
Qed.

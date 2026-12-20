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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelIndexFrame
  NativeKernelPlatforms NativeKernelMemberWrite NativeKernelOrderedTableHistory
  NativeKernelSubtractCases NativeKernelLinearState NativeKernelTableReadCases
  NativeKernelFieldSubscript NativeKernelMapExecCases.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* The binding tag alone cannot exclude insertion in an arbitrary
   interpreter environment. No claim is made that this forged binding is
   reachable from a well-formed caller. *)
Definition vector_tag := RVec (RInt (KU 64)).
Definition bits_env p := [("bits",BRef vector_tag p)].
Definition index_bits lib sc p z :=
  eval kernel_names kernel_global kernel_layout (with_nodes lib) kernel_tables
    (kernel (with_nodes lib)) sc (bits_env p) (EIndex (EId "bits" []) (EInt z SufU)).

Example mismatched_tag_hit : forall lib sc,
  index_bits lib sc target 9 1 before =
    Some (Returned before (RLoc (field_mapped 7 4 F_terms 1))).
Proof.
  intros lib sc. unfold index_bits. rewrite eval_index, eval_name.
  destruct lib; vm_compute; reflexivity.
Qed.

Example mismatched_tag_insert : forall lib sc,
  index_bits lib sc target 6 1 before =
    Some (Returned after_zero (RLoc (field_mapped 7 5 F_terms 1))).
Proof.
  intros lib sc. unfold index_bits. rewrite eval_index, eval_name.
  destruct lib; vm_compute; reflexivity.
Qed.

Example tag_cannot_guarantee_read : forall lib sc,
  ~ reads_here before (index_bits lib sc target 6).
Proof.
  intros lib sc Reader. pose proof (Reader _ _ _ (mismatched_tag_insert lib sc)) as Same.
  discriminate Same.
Qed.

Example original_map_excluded : ~ no_map before target.
Proof.
  intros Safe. apply (Safe None (RInt (KU 32)) (RInt (KI 128)) (enc_terms terms_39)).
  vm_compute. reflexivity.
Qed.

Example expired_index_has_no_return : forall lib sc,
  index_bits lib sc (field_place 7 (Some 3) F_terms) 6 1 before = Some Undefined.
Proof.
  intros lib sc. unfold index_bits. rewrite eval_index, eval_name.
  destruct lib; vm_compute; reflexivity.
Qed.

Example expired_resident_frame : framed_base caller_39 (field_place 7 (Some 3) F_terms).
Proof.
  apply (resident_base _ 11 _ (Cell 4 (enc_expression terms_39 0))).
  - vm_compute. reflexivity.
  - apply expired_no_map. vm_compute. reflexivity.
Qed.

Example vacant_base_changes :
  no_map (State [] 0) target /\ ~ framed_base [] target.
Proof.
  split; [apply expired_no_map; reflexivity|]. intros All. apply original_map_excluded.
  apply All. intros a c Read. discriminate.
Qed.

Example fresh_generation_not_an_old_frame :
  ~ extends caller_39 (memory after_zero).
Proof.
  intros Ext.
  assert (Old : lookup 7 caller_39 = Some (Cell 4 (enc_expression terms_39 0))) by reflexivity.
  specialize (Ext _ _ Old). discriminate.
Qed.

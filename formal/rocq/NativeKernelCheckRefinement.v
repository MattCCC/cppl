(* check.cpp as a whole: the guarantee of the public check, from the guarantees
   of the components it calls. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic NativeKernelProgram NativeKernelLogic CheckedSubstitution NativeTypeAdmission
  NativeKernelObjects NativeKernelEncoding NativeKernelInterface NativeKernelContext NativeKernelDefinitions NativeKernelTypeOf
  NativeKernelEvidence NativeKernelChecker NativeKernelUnder NativeKernelRefutes NativeKernelCheckUnder KernelEntry NativeObligations
  NativeKernelSoundness NativeKernelAcceptance NativeKernelFacts NativeKernelUndecodedRows
  NativeKernelFloatTypes NativeKernelFloatTerms NativeKernelPrimitive NativeKernelNormalization
  NativeKernelLinear NativeKernelLinearMembers NativeKernelLinearLevels NativeKernelLinearTruth NativeKernelLinearSystemMain.
Import ListNotations.
Local Open Scope nat_scope.

Lemma describe_kind_holds : describe_kind_refines.
Proof. intros refuse a k M n B G _. exact (describe_kind_spec refuse a k M n B G). Qed.
Lemma describe_in_context_holds : describe_in_context_refines.
Proof. intros refuse a b ds t M n B [Fds [r Ga]] Gb Ft. exact (describe_context_spec refuse a b ds r t M n B Ga Fds Gb Ft). Qed.

(* A table without a row at the types the model has not (NativeKernelUndecodedRows). *)
Lemma undecoded_from : forall i, (forall refuse a b k ts M n,
    below n M -> gives M a (V_index k) -> shows M b (map enc_type ts) ->
    fits_index k -> fits_size (List.length ts) -> every fits_type ts ->
    CheckedSubstitution.collect (map type_of_native ts) = None ->
    pure (kernel refuse i [a; b]) M n (yields (VOpt (RClass C_Proposition) None)) only_allocation) ->
  undecoded_row_refines i.
Proof.
  intros i H refuse a b k ts M n B A Sh K S W C. eapply pure_weaken; [eapply H; eassumption | | auto].
  intros r ->. exists None. split; [reflexivity | exact Logic.I].
Qed.

(* Each of the premises of the generic checker and linear system
   constructions has a closed instance for the parsed kernel. *)
Theorem type_of_ok : type_of_refines.
Proof. exact (type_of_holds float_literal_type_refines_proof float_primitive_type_refines_proof). Qed.

Theorem normalizer : normalize_refines.
Proof.
  exact (NativeKernelNormalization.normalize_ok
    normalize_primitive_refines_proof normalize_float_primitive_refines_proof).
Qed.

Theorem values_at_all_levels : forall ds L G refuse r, value_at_level ds L G refuse r.
Proof. intros ds L G refuse. exact (value_at ds L G refuse type_of_ok normalizer). Qed.

Theorem truth_holds : forall ds L G, truth_refines ds L G.
Proof. intros ds L G refuse. exact (truth_at ds L G refuse (values_at_all_levels ds L G refuse)). Qed.

Theorem arithmetic_system_ok : arithmetic_system_refines.
Proof. exact (arithmetic_system_holds type_of_ok normalizer values_at_all_levels truth_holds). Qed.

Theorem float_undecoded_ok : float_undecoded_refines.
Proof. exact (undecoded_from _ float_rows_undecoded). Qed.
Theorem int_undecoded_ok : int_undecoded_refines.
Proof. exact (undecoded_from _ int_rows_undecoded). Qed.

Lemma check_under_holds : forall refuse, check_under_at refuse.
Proof.
  exact (check_under_spec type_of_ok normalizer describe_kind_holds describe_in_context_holds
    float_row_refines_proof float_undecoded_ok int_row_refines_proof int_undecoded_ok
    arithmetic_system_ok refutes_spec).
Qed.

(* The run of check ends, has no undefined behaviour, leaves the caller's
   objects as they were, raises only storage failures, and returns a
   rejection or an Acceptance the model agrees with. *)
Theorem check_holds : check_refines.
Proof. exact (check_decides type_of_ok describe_kind_holds check_under_holds). Qed.

(* Supply the closed checker proof to the general result for calls through
   the source entry point. The statements and non-vacuity witnesses live
   separately in the obligation audit. *)
Theorem source_refinement : native_kernel_refinement.
Proof. exact (NativeKernelSoundness.kernel_refines check_holds). Qed.

Theorem source_termination : native_kernel_terminates.
Proof. exact (NativeKernelSoundness.kernel_terminates check_holds). Qed.

Theorem source_soundness : native_kernel_soundness.
Proof. exact (NativeKernelSoundness.kernel_sound check_holds). Qed.

Theorem source_consistency : native_kernel_consistent.
Proof. exact (NativeKernelSoundness.kernel_consistent check_holds). Qed.

Theorem source_preserves_storage : forall c, callable c ->
  match run c with
  | None => True
  | Some (Returned t _) | Some (Raised t _) => caller_intact c t
  | Some Undefined | Some Terminated => False
  end.
Proof. exact (storage_kept check_holds). Qed.

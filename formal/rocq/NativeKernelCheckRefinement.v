(* check.cpp as a whole: the guarantee of the public check, from the guarantees
   of the components it calls. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic NativeKernelProgram NativeKernelLogic CheckedSubstitution NativeTypeAdmission
  NativeKernelObjects NativeKernelEncoding NativeKernelInterface NativeKernelContext NativeKernelDefinitions NativeKernelTypeOf
  NativeKernelEvidence NativeKernelChecker NativeKernelUnder NativeKernelRefutes NativeKernelCheckUnder KernelEntry NativeObligations
  NativeKernelSoundness NativeKernelAcceptance.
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

Section Components.
Hypothesis float_literal_type_ok : float_literal_type_refines.
Hypothesis float_primitive_type_ok : float_primitive_type_refines.
Hypothesis normalize_ok : normalize_refines.
Hypothesis arithmetic_system_ok : arithmetic_system_refines.
Hypothesis float_row_ok : float_row_refines.
Hypothesis int_row_ok : int_row_refines.
Hypothesis float_undecoded_ok : float_undecoded_refines.
Hypothesis int_undecoded_ok : int_undecoded_refines.

Let type_of_ok : type_of_refines := type_of_holds float_literal_type_ok float_primitive_type_ok.

Lemma check_under_holds : forall refuse, check_under_at refuse.
Proof. apply check_under_spec; first [assumption | exact describe_kind_holds | exact describe_in_context_holds | exact refutes_spec]. Qed.

(* The run of check ends, has no undefined behaviour, leaves the caller's
   objects as they were, throws nothing but std::bad_alloc, and returns a
   rejection or an Acceptance the model agrees with. *)
Theorem check_holds : forall refuse a b c d ds revision P e L M n,
  below n M -> context_fits ds -> fits_prop P -> fits_evid e -> limits_fit L ->
  argument_is (State M n) (enc_context ds revision) a -> argument_is (State M n) (enc_prop P) b ->
  argument_is (State M n) (enc_evid e) c -> argument_is (State M n) (enc_limits L) d ->
  pure (kernel refuse entry_point [a; b; c; d]) M n (decided ds revision L P e) only_allocation.
Proof. exact (check_decides type_of_ok describe_kind_holds check_under_holds). Qed.
End Components.

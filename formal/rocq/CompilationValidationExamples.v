From Stdlib Require Import List String Bool Arith NArith ZArith Lia.
From CppL Require Import RefinementWire CompilationTypedData CompilationTypedAdmission
  CompilationValidationEntry CompilationGoalEncoding Syntax.
Import ListNotations RefinementWire CompilationTypedData CompilationTypedAdmission.
Local Open Scope string_scope.
Local Open Scope list_scope.
Module CompilationValidationExamples.
Definition bound_index :=
  DRecord "BoundIndex" [DNat 0; DNat 2; DNat 32; DBool false; DBool false; DNat 0; DInt 0; DList []].
Definition computed_index op args :=
  DRecord "BoundIndex" [DNat 0; DNat 0; DNat 32; DBool false; DBool false; DNat op; DInt 0; DList args].
Definition index_admission index :=
  admit_VRefinement 32 (DRecord "VRefinement" [DBytes []; DList []; DBytes []; DList [index]]).
Example computed_index_roundtrip :
  index_admission (computed_index 7 [bound_index;bound_index]) =
  Some (make_VRefinement EmptyString [] EmptyString
    [make_BoundIndex 0 0 32 false false 7 0
       [make_BoundIndex 0 2 32 false false 0 0 [];make_BoundIndex 0 2 32 false false 0 0 []]]).
Proof. reflexivity. Qed.
Example computed_index_missing_operand : index_admission (computed_index 7 [bound_index]) = None.
Proof. reflexivity. Qed.
Example computed_index_unknown_operation :
  index_admission (computed_index 23 [bound_index;bound_index]) = None.
Proof. reflexivity. Qed.
Example shift_index_modes :
  forall op, (24 <= op <= 27)%N ->
  index_admission (computed_index op [bound_index;bound_index]) =
  Some (make_VRefinement EmptyString [] EmptyString
    [make_BoundIndex 0 0 32 false false op 0
       [make_BoundIndex 0 2 32 false false 0 0 [];make_BoundIndex 0 2 32 false false 0 0 []]]).
Proof.
  intros op H.
  assert (op = 24 \/ op = 25 \/ op = 26 \/ op = 27)%N as [-> | [-> | [-> | ->]]] by lia;
    reflexivity.
Qed.
Example shift_index_missing_count : index_admission (computed_index 24 [bound_index]) = None.
Proof. reflexivity. Qed.
Example shift_index_unknown_mode :
  index_admission (computed_index 28 [bound_index;bound_index]) = None.
Proof. reflexivity. Qed.
Example indexed_component_roundtrip :
  admit_VRefinement 32 (DRecord "VRefinement" [DBytes []; DList []; DBytes []; DList [bound_index]]) =
  Some (make_VRefinement EmptyString [] EmptyString [make_BoundIndex 0 2 32 false false 0 0 []]).
Proof. reflexivity. Qed.
Example repeated_index_slot_refused :
  admit_CRefinement 32 (DRecord "CRefinement" [DBytes []; DList []; DBytes []; DList [bound_index;bound_index]]) = None.
Proof. reflexivity. Qed.
Example missing_bindings_refused :
  admit_VRefinement 32 (DRecord "VRefinement" [DBytes []; DList []; DBytes []]) = None.
Proof. reflexivity. Qed.
Example missing_parameter_field_refused :
  admit_VParameter 32 (DRecord "VParameter" [DBytes []]) = None.
Proof. reflexivity. Qed.
Example wrong_numeric_field_refused :
  admit_VParameterRef 32 (DRecord "VParameterRef" [DInt 0%Z;DBytes []]) = None.
Proof. reflexivity. Qed.
Example valid_parameter_reference :
  admit_VParameterRef 32 (DRecord "VParameterRef" [DNat 9%N;DBytes []]) =
  Some (make_VParameterRef 9%N EmptyString).
Proof. reflexivity. Qed.
Example extra_field_refused :
  admit_VParameterRef 32 (DRecord "VParameterRef" [DNat 9%N;DBytes [];DBool true]) = None.
Proof. reflexivity. Qed.
Example invalid_byte_refused :
  admit_VParameterRef 32 (DRecord "VParameterRef" [DNat 9%N;DBytes [256%N]]) = None.
Proof. reflexivity. Qed.
Example out_of_fuel_refused : admit_VParameterRef 0 (DRecord "VParameterRef" [DNat 9%N;DBytes []]) = None.
Proof. reflexivity. Qed.
Example negative_natural_refused : CompilationValidationEntry.wire_natural (-1)%Z = None.
Proof. reflexivity. Qed.
Example natural_overflow_refused : CompilationValidationEntry.wire_natural (2^64)%Z = None.
Proof. reflexivity. Qed.
Example unknown_certificate_input_refused : CompilationValidationEntry.certify 32 (DRecord "Unknown" []) = None.
Proof. reflexivity. Qed.
Example exact_goal_transport :
  CompilationGoalEncoding.checked_encode 32 (PAll (TInt 8 true) (PEq (TInt 8 true) (Var 0) (Var 0))) =
  Some (CompilationGoalEncoding.encode_prop (PAll (TInt 8 true) (PEq (TInt 8 true) (Var 0) (Var 0)))).
Proof. reflexivity. Qed.
(* Wire v2 preserves the v33 distinction between a proof-only predicate
   application and an ordinary runtime call. A legacy record is not silently
   filled with defaults by the decoder. *)
Definition dependent_call_fields :=
  [DBytes [];DBytes [];DList [];DList [];DNone;DNone;DList [];
   DSome (DBytes [65%N]);DBool true].
Example v33_dependent_call_roundtrip :
  option_map VCall_dependent_equality
    (admit_VCall 64 (DRecord "VCall" dependent_call_fields)) = Some true.
Proof. reflexivity. Qed.
Example v33_dependent_call_identity :
  option_map VCall_formal_membership
    (admit_VCall 64 (DRecord "VCall" dependent_call_fields)) = Some (Some "A").
Proof. reflexivity. Qed.
Example v33_legacy_call_refused :
  admit_VCall 64 (DRecord "VCall" (firstn 7 dependent_call_fields)) = None.
Proof. reflexivity. Qed.
(* Wire v4 must retain the ordered domain, including for a count-free Law.
   These examples test structural transport only. *)
Definition memory_range :=
  DRecord "Range" [DRecord "Location" [DBytes []; DNat 1; DNat 1];
                   DRecord "ByteSpan" [DNat 0; DNat 1]].
Definition memory_membership :=
  DRecord "VExpr" [DNat 1;
    DRecord "VType" [DRecord "VProp" []; DList [];
      DRecord "VRepresentation" [DBytes []; DBytes []; DList []; DNat 0; DList []; DBytes []]];
    memory_range; DRecord "VCall" (firstn 8 dependent_call_fields ++ [DBool false])].
Definition memory_fields := [DBytes []; DList []; DNone; DList []; memory_range].
Example memory_domain_roundtrip :
  option_map (fun law => List.length (VMemoryAssumption_dependent_parameters law))
    (admit_VMemoryAssumption 64
       (DRecord "VMemoryAssumption" (memory_fields ++ [DList [memory_membership]]))) = Some 1%nat.
Proof. reflexivity. Qed.
Example legacy_memory_domain_refused :
  admit_VMemoryAssumption 64 (DRecord "VMemoryAssumption" memory_fields) = None.
Proof. reflexivity. Qed.
Example invalid_memory_domain_refused :
  admit_VMemoryAssumption 64 (DRecord "VMemoryAssumption" (memory_fields ++ [DList [DNone]])) = None.
Proof. reflexivity. Qed.
Example malformed_goal_snapshot_refused :
  CompilationValidationEntry.goals 32 (DRecord "Compilation" []) = None.
Proof. reflexivity. Qed.
Example malformed_goal_envelope_refused :
  CompilationValidationEntry.goals 32
    (DRecord "CertificationInput" [DRecord "Compilation" []; DNone]) = None.
Proof. reflexivity. Qed.
End CompilationValidationExamples.

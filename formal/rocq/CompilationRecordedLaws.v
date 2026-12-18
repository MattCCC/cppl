(* SPEC: TU-004, LAW-002, LAW-003, TRUSTED-002.
   Admission preserves the kind of reference. Replay treats recorded
   evidence as a candidate for one particular ordinary Law. *)
From Stdlib Require Import List String Bool Arith NArith ZArith.
From CppL Require Import RefinementWire CompilationTypedData CompilationTypedAdmission CompilationReplay.
Import ListNotations RefinementWire CompilationTypedData CompilationTypedAdmission CompilationReplay.
Local Open Scope string_scope.
Module CompilationRecordedLaws.

Definition text s := DBytes (encode_bytes s).
Definition where_used := DRecord "Location" [text "a.cpp"; DNat 4; DNat 2].
Definition use tag := DRecord tag [text "seven"; where_used].
Example ordinary_and_trusted :
  admit_VRefNode 16 (DRecord "VLawRef" [DNat 3]) = Some (choose_VLawRef (make_VLawRef 3)) /\
  admit_VRefNode 16 (DRecord "VTrustedLawRef" [DNat 3]) = Some (choose_VTrustedLawRef (make_VTrustedLawRef 3)) /\
  admit_OUse 16 (use "OLawUse") = Some (choose_OLawUse (make_OLawUse "seven" (make_Location "a.cpp" 4 2))) /\
  admit_OUse 16 (use "OProofUse") = Some (choose_OProofUse (make_OProofUse "seven" (make_Location "a.cpp" 4 2))).
Proof. repeat split; reflexivity. Qed.

Definition source := text "proof.cppli".
Definition proof := DRecord "KProof" [DRecord "KRefl" []].
Definition recording p := DRecord "ORecordedLaw" [DNat 3; source; DList []; p].
Definition common := repeat (DList []) 16.
Definition extended rs := DRecord "OProgramWithRecordedLaws" (common ++ [DList rs])%list.

Example program_kinds :
  match admit_OProgramNode 32 (DRecord "OProgram" common),
        admit_OProgramNode 32 (extended [recording proof]) with
  | Some (choose_OProgram p), Some (choose_OProgramWithRecordedLaws (make_OProgramWithRecordedLaws q r [])) =>
      p = q /\ ORecordedLaw_law_value r = 3%N /\ ORecordedLaw_source r = "proof.cppli"
  | _, _ => False
  end.
Proof. vm_compute. auto. Qed.

Example malformed_programs :
  admit_OProgramNode 32 (extended []) = None /\
  admit_OProgramNode 32 (extended [recording DNone]) = None /\
  admit_OProgramNode 32 (DRecord "OProgram" (common ++ [DList [recording proof]])%list) = None /\
  admit_OProgramNode 32 (DRecord "OProgramWithRecordedLaws" common) = None.
Proof. vm_compute. auto. Qed.

Definition uint := DRecord "KIntType" [DNat 32; DNat 1].
Definition seven := DRecord "KTerm" [DRecord "KLiteral" [uint; DInt 7]].
Definition claim := DRecord "KProp" [DRecord "KEq" [DRecord "KType" [uint]; seven; seven]].
Definition span := DRecord "Range" [where_used; DRecord "ByteSpan" [DNat 0; DNat 1]].
Definition law trusted :=
  DRecord "OObligation" [text "id"; DNat 0; text "seven"; DSome (DNat 3); DNone; DBool trusted;
    claim; span; DNone; DList []; DList []; DNone; DList []; DList []].
Definition local_proof :=
  DRecord "OWrittenProof" [DNat 2; text "local"; DSome (DNat 3); claim; DBool false;
    DList []; DList []; proof; span].
Definition valid goals written refused records :=
  recording_valid goals written refused records (recording proof).

(* This checks binding only. A proof with a matching destination still has
   to prove the receiving claim in the kernel. *)
Example exclusive_destination :
  let g := law false in let rs := [recording proof] in
  valid [g] [] [] rs = true /\
  valid [g; g] [] [] rs = false /\
  valid [g] [] [] (rs ++ rs)%list = false /\
  valid [law true] [] [] rs = false /\
  valid [g] [local_proof] [] rs = false /\
  valid [g] [] [DNat 3] rs = false /\
  choose_authority 32 [] rs g (text "other.cppli") = None /\
  choose_authority 32 [] rs g source = Some (Authority (Some proof) []).
Proof. vm_compute. repeat split. Qed.

Example no_substitution :
  let g := law false in
  let result := DRecord "OResult" [g; DRecord "OVerdict" [DNat 0; text ""; DList []]; source; text ""] in
  (match reconstruct_one 32 [g] [] [recording proof] g result (DSome proof) with
   | Some _ => True | None => False end) /\
  reconstruct_one 32 [g] [] [recording proof] g result
    (DSome (DRecord "KProof" [DRecord "KHyp" [DNat 0]])) = None.
Proof. vm_compute. auto. Qed.

End CompilationRecordedLaws.

(* Data-only entry points for the extracted checker. The untrusted parser
   constructs values using these functions; it cannot manufacture a Rocq
   proof, an executable declaration or a semantic validation result. *)
From Stdlib Require Import List String Bool Arith NArith ZArith.
From CppL Require Import RefinementWire CompilationTypedData CompilationTypedAdmission
  CompilationSnapshotSchema CompilationCoverage CompilationErasure CompilationAbiTrust
  CompilationReplay CompilationCertification CompilationGoalEncoding CompilationResolvedTranslation
  CompilationClauseAgreement CompilationDescriptions EvidenceReplay.
Import ListNotations RefinementWire.
Local Open Scope string_scope.
Module CompilationValidationEntry.
Definition wire_record := DRecord.
Definition wire_list := DList.
Definition wire_some := DSome.
Definition wire_none := DNone.
Definition wire_bool := DBool.
Definition wire_bytes s := DBytes (encode_bytes s).
Definition wire_integer (z : Z) :=
  if ((- (2^127) <=? z) && (z <? 2^127))%Z then Some (DInt z) else None.
Definition wire_natural (z : Z) :=
  if ((0 <=? z) && (z <? 2^64))%Z then Some (DNat (Z.to_N z)) else None.
(* A structural observation can include trusted or relative claims. Keep
   that report separate from the strict semantic fragment certificate. *)
Definition observe fuel d :=
  match CompilationTypedAdmission.admit_Compilation fuel d with
  | Some typed =>
    if N.eqb (CompilationTypedData.Compilation_version typed) CompilationSnapshotSchema.wire_version &&
       CompilationSnapshotSchema.valid_snapshot fuel d && CompilationCoverage.complete fuel d &&
       CompilationErasure.check_snapshot d && CompilationDescriptions.check_report fuel d &&
       CompilationAbiTrust.check_abi fuel d && CompilationAbiTrust.check_analysis fuel d
    then CompilationReplay.check fuel d else None
  | None => None end.
Definition certification_input d := match d with
  | DRecord "CertificationInput" [snapshot;DList extra] => Some (snapshot,extra)
  | DRecord "Compilation" _ => Some (d,[])
  | _ => None end.
(* The standalone Rocq module exposes the typed compiler observation for
   proof authoring without interpreting successful decoding as proof. *)
Definition typed_observation fuel d :=
  bind (certification_input d) (fun pair =>
  bind (CompilationTypedAdmission.admit_Compilation fuel (fst pair)) (fun typed =>
    if N.eqb (CompilationTypedData.Compilation_version typed) CompilationSnapshotSchema.wire_version
    then Some typed else None)).
Definition certify fuel d : option (nat * nat) :=
  bind (certification_input d) (fun pair =>
  option_map (fun result =>
    let owed := CompilationCertification.checked_obligations result in
    (List.length (CompilationCertification.claims owed),List.length (CompilationCertification.functions owed)))
    (CompilationCertification.validate fuel (fst pair) (snd pair))).
Definition goals fuel d :=
  bind (certification_input d) (fun pair =>
  let snapshot := fst pair in
  bind (CompilationTypedAdmission.admit_Compilation fuel snapshot) (fun typed =>
    if N.eqb (CompilationTypedData.Compilation_version typed) CompilationSnapshotSchema.wire_version &&
       CompilationResolvedTranslation.check_bodies fuel snapshot && CompilationClauseAgreement.check_clauses fuel snapshot &&
       CompilationDescriptions.check_descriptions fuel snapshot
    then CompilationGoalEncoding.export_goals fuel snapshot else None)).
(* Extract through this destructor rather than relying on the OCaml layout
   of N or on an unsafe representation cast. *)
Inductive view :=
| RecordView : string -> list datum -> view
| ListView : list datum -> view
| NoneView : view
| SomeView : datum -> view
| NaturalView : Z -> view
| IntegerView : Z -> view
| BooleanView : bool -> view
| BytesView : string -> view
| InvalidView : view.
Definition wire_view d := match d with
  | DRecord t xs => RecordView t xs
  | DList xs => ListView xs
  | DNone => NoneView
  | DSome x => SomeView x
  | DNat n => NaturalView (Z.of_N n)
  | DInt z => IntegerView z
  | DBool b => BooleanView b
  | DBytes bs => match decode_bytes bs with Some s => BytesView s | None => InvalidView end
  end.
Theorem certify_exact : forall fuel d claims functions,
  certify fuel d = Some (claims,functions) -> exists snapshot extra result,
  certification_input d = Some (snapshot,extra) /\
  CompilationCertification.validate fuel snapshot extra = Some result /\
  claims = List.length (CompilationCertification.claims (CompilationCertification.checked_obligations result)) /\
  functions = List.length (CompilationCertification.functions (CompilationCertification.checked_obligations result)).
Proof.
  intros fuel d claims functions E. unfold certify,RefinementWire.bind in E.
  destruct (certification_input d) as [[snapshot extra]|] eqn:I; [|discriminate]. simpl in E.
  destruct (CompilationCertification.validate fuel snapshot extra) as [result|] eqn:R; [|discriminate].
  inversion E; subst. eauto 8.
Qed.
Theorem wire_natural_nonnegative : forall z d,
  wire_natural z = Some d -> (0 <= z < 2^64)%Z /\ d = DNat (Z.to_N z).
Proof.
  intros z d E. unfold wire_natural in E. destruct (_ && _) eqn:B; [|discriminate].
  apply andb_true_iff in B as [L U]. apply Z.leb_le in L. apply Z.ltb_lt in U. inversion E; subst. auto.
Qed.
Theorem wire_integer_bounded : forall z d,
  wire_integer z = Some d -> (- (2^127) <= z < 2^127)%Z /\ d = DInt z.
Proof.
  intros z d E. unfold wire_integer in E. destruct (_ && _) eqn:B; [|discriminate].
  apply andb_true_iff in B as [L U]. apply Z.leb_le in L. apply Z.ltb_lt in U. inversion E; subst. auto.
Qed.
End CompilationValidationEntry.

(* The structural replay and the stricter scalar certificate must both
   account for the projection, its report and the paired ABI observations. *)
From Stdlib Require Import List String Bool.
From CppL Require Import RefinementWire CompilationErasure ErasureCorrespondence
  CompilationDescriptions CompilationSnapshotSchema CompilationAbiTrust
  CompilationValidationEntry CompilationTypedAdmission CompilationValidatedUnit
  CompilationCertification CompilationReplay.
Import RefinementWire CompilationErasure ErasureCorrespondence.
Local Open Scope string_scope.
Module ErasureReplay.
Module F := CompilationSnapshotSchema.Field.Compilation.

Definition projection_record snapshot :=
  exists original actual metadata xs ys p,
    field "Compilation" F.source snapshot = Some original /\ raw_bytes original = Some xs /\
    field "Compilation" F.runtime snapshot = Some actual /\ raw_bytes actual = Some ys /\
    field "Compilation" F.erasure_plan snapshot = Some metadata /\ decode_plan metadata = Some p /\
    field "Compilation" F.erasure snapshot = Some (CompilationDescriptions.report_of p xs) /\
    classified p xs = true /\ plan_valid (List.length xs) p = true /\ line_count xs = line_count ys /\
    projects (proof_spans p) (directive_spans p) xs 0 0 0 xs (lowerings p) ys.

Lemma checked_record : forall fuel snapshot,
  check_snapshot snapshot = true -> CompilationDescriptions.check_report fuel snapshot = true ->
  projection_record snapshot.
Proof.
  intros fuel snapshot E R.
  apply CompilationDescriptions.recorded_report_exact in R as
    [original [metadata [xs [p [S [X [M [P Report]]]]]]]].
  unfold check_snapshot in E. rewrite S,M in E.
  destruct (field "Compilation" F.runtime snapshot) as [actual|] eqn:A; [|discriminate].
  rewrite X,P in E. destruct (raw_bytes actual) as [ys|] eqn:Y; [|discriminate].
  apply andb_true_iff in E as [E Clauses].
  pose proof (checked_projection _ _ _ E) as G. apply check_exact in E as [_ [L V]].
  exists original,actual,metadata,xs,ys,p. repeat split; assumption.
Qed.

Theorem observed_projection : forall fuel snapshot statuses,
  CompilationValidationEntry.observe fuel snapshot = Some statuses ->
  CompilationReplay.check fuel snapshot = Some statuses /\
  CompilationAbiTrust.check_abi fuel snapshot = true /\
  CompilationAbiTrust.check_analysis fuel snapshot = true /\ projection_record snapshot.
Proof.
  intros fuel snapshot statuses E. unfold CompilationValidationEntry.observe in E.
  destruct (CompilationTypedAdmission.admit_Compilation fuel snapshot); [|discriminate].
  destruct (_ && _ && _ && _ && _ && _ && _) eqn:G; [|discriminate].
  repeat rewrite andb_true_iff in G. destruct G as [[[[_ B] R] A] T].
  repeat split; try assumption. eapply checked_record; eauto.
Qed.

Theorem certified_projection : forall fuel d claims functions,
  CompilationValidationEntry.certify fuel d = Some (claims,functions) ->
  exists snapshot extra result,
    CompilationValidationEntry.certification_input d = Some (snapshot,extra) /\
    CompilationCertification.validate fuel snapshot extra = Some result /\
    CompilationAbiTrust.check_abi fuel snapshot = true /\
    CompilationAbiTrust.check_analysis fuel snapshot = true /\ projection_record snapshot.
Proof.
  intros fuel d claims functions E.
  apply CompilationValidationEntry.certify_exact in E as [snapshot [extra [result [I [V _]]]]].
  exists snapshot,extra,result. split; [exact I|]. split; [exact V|].
  apply CompilationCertification.validate_exact in V as
    [t [bs [statuses [expected [k [c [ds [rows [C [_ [_ [_ [_ [D [U _]]]]]]]]]]]]]]].
  apply CompilationValidatedUnit.checked_unit_exact in U as [ast [m [fs [_ [_ [_ [_ S]]]]]]].
  apply CompilationAbiTrust.strict_snapshot_checks in S as [_ [_ [B [A [T _]]]]].
  apply CompilationDescriptions.check_descriptions_exact in D as [R _].
  split; [exact A|]. split; [exact T|]. eapply checked_record; eauto.
Qed.
End ErasureReplay.

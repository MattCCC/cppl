(* A successful typed admission retains an exact re-encoding of the input.
   No value recovered from an incomplete record can enter a semantic check. *)
From Stdlib Require Import List String Bool Arith NArith ZArith.
From CppL Require Import RefinementWire RefinementWireEquality.
Import ListNotations RefinementWire.
Local Open Scope string_scope.
From CppL Require Import CompilationTypedData CompilationTypedCodec.
Import CompilationTypedData CompilationTypedCodec.
Module CompilationTypedAdmission.
Definition checked_decode {A} (decode : nat -> datum -> option A)
    (encode : nat -> A -> option datum) fuel d : option A :=
  match decode fuel d with
  | Some x => match encode fuel x with
      | Some restored => if WireEquality.equal fuel d restored then Some x else None
      | None => None end
  | None => None end.
Theorem checked_decode_exact : forall A decode encode fuel d (x : A),
  checked_decode decode encode fuel d = Some x ->
  decode fuel d = Some x /\ encode fuel x = Some d.
Proof.
  intros A decode encode fuel d x H. unfold checked_decode in H.
  destruct (decode fuel d) as [v|] eqn:D; [|discriminate].
  destruct (encode fuel v) as [r|] eqn:E; [|discriminate].
  destruct (WireEquality.equal fuel d r) eqn:R; [|discriminate].
  apply WireEquality.equal_sound in R. inversion H; subst. auto.
Qed.
Theorem checked_decode_injective : forall A decode encode fuel a b (x : A),
  checked_decode decode encode fuel a = Some x -> checked_decode decode encode fuel b = Some x -> a = b.
Proof.
  intros. apply checked_decode_exact in H as [_ E]. apply checked_decode_exact in H0 as [_ F]. congruence.
Qed.
Theorem checked_decode_complete : forall A decode encode fuel d (x : A),
  decode fuel d = Some x -> encode fuel x = Some d -> WireEquality.self_bounded fuel d = true ->
  checked_decode decode encode fuel d = Some x.
Proof.
  intros. unfold checked_decode. rewrite H,H0,WireEquality.equal_reflexive_bounded by assumption. reflexivity.
Qed.
Definition admit_CRefinement := checked_decode decode_CRefinement encode_CRefinement.

Definition admit_CEnumerator := checked_decode decode_CEnumerator encode_CEnumerator.

Definition admit_CRepresentation := checked_decode decode_CRepresentation encode_CRepresentation.

Definition admit_CType := checked_decode decode_CType encode_CType.

Definition admit_CParameterRef := checked_decode decode_CParameterRef encode_CParameterRef.

Definition admit_CIntLiteral := checked_decode decode_CIntLiteral encode_CIntLiteral.

Definition admit_CCallEffect := checked_decode decode_CCallEffect encode_CCallEffect.

Definition admit_CCall := checked_decode decode_CCall encode_CCall.

Definition admit_CBinary := checked_decode decode_CBinary encode_CBinary.

Definition admit_CNegation := checked_decode decode_CNegation encode_CNegation.

Definition admit_CMinus := checked_decode decode_CMinus encode_CMinus.

Definition admit_CConversion := checked_decode decode_CConversion encode_CConversion.

Definition admit_CProjection := checked_decode decode_CProjection encode_CProjection.

Definition admit_CElement := checked_decode decode_CElement encode_CElement.

Definition admit_CAggregate := checked_decode decode_CAggregate encode_CAggregate.

Definition admit_CFormalEquality := checked_decode decode_CFormalEquality encode_CFormalEquality.

Definition admit_CUniversal := checked_decode decode_CUniversal encode_CUniversal.

Definition admit_CExistential := checked_decode decode_CExistential encode_CExistential.

Definition admit_CImplication := checked_decode decode_CImplication encode_CImplication.

Definition admit_CConnective := checked_decode decode_CConnective encode_CConnective.

Definition admit_CConditional := checked_decode decode_CConditional encode_CConditional.

Definition admit_CPlaceStep := checked_decode decode_CPlaceStep encode_CPlaceStep.

Definition admit_CPlaceRoot := checked_decode decode_CPlaceRoot encode_CPlaceRoot.

Definition admit_CPlace := checked_decode decode_CPlace encode_CPlace.

Definition admit_CElementBound := checked_decode decode_CElementBound encode_CElementBound.

Definition admit_CCapability := checked_decode decode_CCapability encode_CCapability.

Definition admit_CPlaceVersion := checked_decode decode_CPlaceVersion encode_CPlaceVersion.

Definition admit_CPlaceRef := checked_decode decode_CPlaceRef encode_CPlaceRef.

Definition admit_CLoop := checked_decode decode_CLoop encode_CLoop.

Definition admit_CIterate := checked_decode decode_CIterate encode_CIterate.

Definition admit_CPathContradiction := checked_decode decode_CPathContradiction encode_CPathContradiction.

Definition admit_CCaseSplit := checked_decode decode_CCaseSplit encode_CCaseSplit.

Definition admit_CUnsafeRegion := checked_decode decode_CUnsafeRegion encode_CUnsafeRegion.

Definition admit_CCaseBinder := checked_decode decode_CCaseBinder encode_CCaseBinder.

Definition admit_CReturnState := checked_decode decode_CReturnState encode_CReturnState.

Definition admit_CUnknownVersion := checked_decode decode_CUnknownVersion encode_CUnknownVersion.

Definition admit_CExceptionalExit := checked_decode decode_CExceptionalExit encode_CExceptionalExit.

Definition admit_CThrowingSite := checked_decode decode_CThrowingSite encode_CThrowingSite.

Definition admit_CExceptionalEdge := checked_decode decode_CExceptionalEdge encode_CExceptionalEdge.

(* A site-free edge is precisely the operand-order case. An admitted
   projection preserves this distinction and the order of both children. *)
Theorem admitted_CExceptionalEdge_shape : forall fuel d sites children,
  admit_CExceptionalEdge fuel d = Some (make_CExceptionalEdge sites children) ->
  exists k raw a b first second,
    fuel = S k /\ d = DRecord "CExceptionalEdge" [DList raw;DList [a;b]] /\
    (raw = [] <-> sites = []) /\ children = [first;second] /\
    decode_CExpr k a = Some first /\ decode_CExpr k b = Some second.
Proof.
  intros fuel d sites children H. apply checked_decode_exact in H as [D E].
  destruct fuel as [|k]; [discriminate|].
  cbn [encode_CExceptionalEdge] in E. unfold RefinementWire.bind in E.
  destruct (encode_sequence (encode_CThrowingSite k) sites) as [s|]; [|discriminate].
  destruct (encode_sequence (encode_CExpr k) children) as [c|]; [|discriminate].
  inversion E; subst d. cbn [decode_CExceptionalEdge] in D. unfold RefinementWire.bind in D.
  destruct (list_of (decode_CThrowingSite k) s) as [ss|] eqn:Ss; [|discriminate].
  apply list_of_exact in Ss as [raw [-> R]].
  assert (Empty : raw = [] <-> ss = []) by (inversion R; split; congruence).
  unfold continuations, RefinementWire.bind in D.
  destruct c as [|[|a [|b [|extra rest]]]| | | | | |]; try discriminate.
  destruct (decode_CExpr k a) as [first|] eqn:A; [|discriminate].
  destruct (decode_CExpr k b) as [second|] eqn:B; [|discriminate].
  inversion D; subst. exists k, raw, a, b, first, second. auto 8.
Qed.

Definition admit_CUnsupported := checked_decode decode_CUnsupported encode_CUnsupported.

Definition admit_CFloating := checked_decode decode_CFloating encode_CFloating.

Definition admit_CInitializedRead := checked_decode decode_CInitializedRead encode_CInitializedRead.

Definition admit_CEntryValue := checked_decode decode_CEntryValue encode_CEntryValue.

Definition admit_CExpr := checked_decode decode_CExpr encode_CExpr.
Theorem admitted_CExpr_exact : forall fuel d x,
  admit_CExpr fuel d = Some x ->
  decode_CExpr fuel d = Some x /\ encode_CExpr fuel x = Some d.
Proof. exact (checked_decode_exact data_CExpr decode_CExpr encode_CExpr). Qed.
Theorem admitted_CExpr_tag : forall fuel d x,
  admit_CExpr fuel d = Some x -> exists fs, d = DRecord "CExpr" fs /\ List.length fs = 3%nat.
Proof.
  intros fuel d x E. apply admitted_CExpr_exact in E as [_ R].
  destruct fuel as [|k]; [discriminate|]. destruct x. cbn [encode_CExpr] in R. unfold RefinementWire.bind in R.
  repeat match type of R with context[match ?v with Some _ => _ | None => _ end] =>
    destruct v eqn:?; try discriminate R end.
  inversion R; subst. eexists. split; reflexivity.
Qed.

Definition admit_CParameter := checked_decode decode_CParameter encode_CParameter.

Definition admit_CTemplateArgument := checked_decode decode_CTemplateArgument encode_CTemplateArgument.

Definition admit_CDiagnostic := checked_decode decode_CDiagnostic encode_CDiagnostic.

Definition admit_COverride := checked_decode decode_COverride encode_COverride.

Definition admit_CTranslationUnit := checked_decode decode_CTranslationUnit encode_CTranslationUnit.
Theorem admitted_CTranslationUnit_exact : forall fuel d x,
  admit_CTranslationUnit fuel d = Some x ->
  decode_CTranslationUnit fuel d = Some x /\ encode_CTranslationUnit fuel x = Some d.
Proof. exact (checked_decode_exact data_CTranslationUnit decode_CTranslationUnit encode_CTranslationUnit). Qed.
Theorem admitted_CTranslationUnit_tag : forall fuel d x,
  admit_CTranslationUnit fuel d = Some x -> exists fs, d = DRecord "CTranslationUnit" fs /\ List.length fs = 6%nat.
Proof.
  intros fuel d x E. apply admitted_CTranslationUnit_exact in E as [_ R].
  destruct fuel as [|k]; [discriminate|]. destruct x. cbn [encode_CTranslationUnit] in R. unfold RefinementWire.bind in R.
  repeat match type of R with context[match ?v with Some _ => _ | None => _ end] =>
    destruct v eqn:?; try discriminate R end.
  inversion R; subst. eexists. split; reflexivity.
Qed.

Definition admit_CCaseArm := checked_decode decode_CCaseArm encode_CCaseArm.

Definition admit_CDispatch := checked_decode decode_CDispatch encode_CDispatch.

Definition admit_CExposedCall := checked_decode decode_CExposedCall encode_CExposedCall.

Definition admit_CSplitSubject := checked_decode decode_CSplitSubject encode_CSplitSubject.

Definition admit_CGhostError := checked_decode decode_CGhostError encode_CGhostError.

Definition admit_CGhostCall := checked_decode decode_CGhostCall encode_CGhostCall.

Definition admit_CFunction := checked_decode decode_CFunction encode_CFunction.
Theorem admitted_CFunction_exact : forall fuel d x,
  admit_CFunction fuel d = Some x ->
  decode_CFunction fuel d = Some x /\ encode_CFunction fuel x = Some d.
Proof. exact (checked_decode_exact data_CFunction decode_CFunction encode_CFunction). Qed.
Theorem admitted_CFunction_tag : forall fuel d x,
  admit_CFunction fuel d = Some x -> exists fs, d = DRecord "CFunction" fs /\ List.length fs = 37%nat.
Proof.
  intros fuel d x E. apply admitted_CFunction_exact in E as [_ R].
  destruct fuel as [|k]; [discriminate|]. destruct x. cbn [encode_CFunction] in R. unfold RefinementWire.bind in R.
  repeat match type of R with context[match ?v with Some _ => _ | None => _ end] =>
    destruct v eqn:?; try discriminate R end.
  inversion R; subst. eexists. split; reflexivity.
Qed.

Definition admit_Location := checked_decode decode_Location encode_Location.

Definition admit_ByteSpan := checked_decode decode_ByteSpan encode_ByteSpan.

Definition admit_Range := checked_decode decode_Range encode_Range.

Definition admit_Component := checked_decode decode_Component encode_Component.

Definition admit_LibraryCall := checked_decode decode_LibraryCall encode_LibraryCall.

Definition admit_VInt := checked_decode decode_VInt encode_VInt.

Definition admit_VBool := checked_decode decode_VBool encode_VBool.

Definition admit_VProp := checked_decode decode_VProp encode_VProp.

Definition admit_VVoid := checked_decode decode_VVoid encode_VVoid.

Definition admit_VFloat := checked_decode decode_VFloat encode_VFloat.

Definition admit_VValue := checked_decode decode_VValue encode_VValue.

Definition admit_VRefinement := checked_decode decode_VRefinement encode_VRefinement.

Definition admit_VEnumerator := checked_decode decode_VEnumerator encode_VEnumerator.

Definition admit_VRepresentation := checked_decode decode_VRepresentation encode_VRepresentation.

Definition admit_VType := checked_decode decode_VType encode_VType.

Definition admit_VPlaceRoot := checked_decode decode_VPlaceRoot encode_VPlaceRoot.

Definition admit_VPlaceStep := checked_decode decode_VPlaceStep encode_VPlaceStep.

Definition admit_VPlace := checked_decode decode_VPlace encode_VPlace.

Definition admit_VParameter := checked_decode decode_VParameter encode_VParameter.

Definition admit_VParameterRef := checked_decode decode_VParameterRef encode_VParameterRef.

Definition admit_VIntLiteral := checked_decode decode_VIntLiteral encode_VIntLiteral.

Definition admit_VCallEffect := checked_decode decode_VCallEffect encode_VCallEffect.

Definition admit_VCall := checked_decode decode_VCall encode_VCall.

Definition admit_VBinary := checked_decode decode_VBinary encode_VBinary.

Definition admit_VNegation := checked_decode decode_VNegation encode_VNegation.

Definition admit_VConditional := checked_decode decode_VConditional encode_VConditional.

Definition admit_VPlaceVersion := checked_decode decode_VPlaceVersion encode_VPlaceVersion.

Definition admit_VPlaceRef := checked_decode decode_VPlaceRef encode_VPlaceRef.

Definition admit_VLoop := checked_decode decode_VLoop encode_VLoop.

Definition admit_VIterate := checked_decode decode_VIterate encode_VIterate.

Definition admit_VProjection := checked_decode decode_VProjection encode_VProjection.

Definition admit_VElement := checked_decode decode_VElement encode_VElement.

Definition admit_VFormalEquality := checked_decode decode_VFormalEquality encode_VFormalEquality.

Definition admit_VUniversal := checked_decode decode_VUniversal encode_VUniversal.

Definition admit_VImplication := checked_decode decode_VImplication encode_VImplication.

Definition admit_VConnective := checked_decode decode_VConnective encode_VConnective.

Definition admit_VReturnState := checked_decode decode_VReturnState encode_VReturnState.

Definition admit_VUnknownVersion := checked_decode decode_VUnknownVersion encode_VUnknownVersion.

Definition admit_VElementBound := checked_decode decode_VElementBound encode_VElementBound.

Definition admit_VPathContradiction := checked_decode decode_VPathContradiction encode_VPathContradiction.

Definition admit_VCaseArm := checked_decode decode_VCaseArm encode_VCaseArm.

Definition admit_VCaseSplit := checked_decode decode_VCaseSplit encode_VCaseSplit.

Definition admit_VUnsafeRegion := checked_decode decode_VUnsafeRegion encode_VUnsafeRegion.

Definition admit_VMinus := checked_decode decode_VMinus encode_VMinus.

Definition admit_VConversion := checked_decode decode_VConversion encode_VConversion.

Definition admit_VAggregate := checked_decode decode_VAggregate encode_VAggregate.

Definition admit_VExceptionalExit := checked_decode decode_VExceptionalExit encode_VExceptionalExit.

Definition admit_VExceptionalEdge := checked_decode decode_VExceptionalEdge encode_VExceptionalEdge.

Definition admit_VExistential := checked_decode decode_VExistential encode_VExistential.

Definition admit_VInitializedRead := checked_decode decode_VInitializedRead encode_VInitializedRead.

Definition admit_VEntryValue := checked_decode decode_VEntryValue encode_VEntryValue.

Definition admit_VFloating := checked_decode decode_VFloating encode_VFloating.

Definition admit_VExpr := checked_decode decode_VExpr encode_VExpr.
Theorem admitted_VExpr_exact : forall fuel d x,
  admit_VExpr fuel d = Some x ->
  decode_VExpr fuel d = Some x /\ encode_VExpr fuel x = Some d.
Proof. exact (checked_decode_exact data_VExpr decode_VExpr encode_VExpr). Qed.
Theorem admitted_VExpr_tag : forall fuel d x,
  admit_VExpr fuel d = Some x -> exists fs, d = DRecord "VExpr" fs /\ List.length fs = 4%nat.
Proof.
  intros fuel d x E. apply admitted_VExpr_exact in E as [_ R].
  destruct fuel as [|k]; [discriminate|]. destruct x. cbn [encode_VExpr] in R. unfold RefinementWire.bind in R.
  repeat match type of R with context[match ?v with Some _ => _ | None => _ end] =>
    destruct v eqn:?; try discriminate R end.
  inversion R; subst. eexists. split; reflexivity.
Qed.

Definition admit_VCapability := checked_decode decode_VCapability encode_VCapability.

Definition admit_VContract := checked_decode decode_VContract encode_VContract.
Theorem admitted_VContract_exact : forall fuel d x,
  admit_VContract fuel d = Some x ->
  decode_VContract fuel d = Some x /\ encode_VContract fuel x = Some d.
Proof. exact (checked_decode_exact data_VContract decode_VContract encode_VContract). Qed.
Theorem admitted_VContract_tag : forall fuel d x,
  admit_VContract fuel d = Some x -> exists fs, d = DRecord "VContract" fs /\ List.length fs = 6%nat.
Proof.
  intros fuel d x E. apply admitted_VContract_exact in E as [_ R].
  destruct fuel as [|k]; [discriminate|]. destruct x. cbn [encode_VContract] in R. unfold RefinementWire.bind in R.
  repeat match type of R with context[match ?v with Some _ => _ | None => _ end] =>
    destruct v eqn:?; try discriminate R end.
  inversion R; subst. eexists. split; reflexivity.
Qed.

Definition admit_VDispatch := checked_decode decode_VDispatch encode_VDispatch.

Definition admit_VFunction := checked_decode decode_VFunction encode_VFunction.
Theorem admitted_VFunction_exact : forall fuel d x,
  admit_VFunction fuel d = Some x ->
  decode_VFunction fuel d = Some x /\ encode_VFunction fuel x = Some d.
Proof. exact (checked_decode_exact data_VFunction decode_VFunction encode_VFunction). Qed.
Theorem admitted_VFunction_tag : forall fuel d x,
  admit_VFunction fuel d = Some x -> exists fs, d = DRecord "VFunction" fs /\ List.length fs = 18%nat.
Proof.
  intros fuel d x E. apply admitted_VFunction_exact in E as [_ R].
  destruct fuel as [|k]; [discriminate|]. destruct x. cbn [encode_VFunction] in R. unfold RefinementWire.bind in R.
  repeat match type of R with context[match ?v with Some _ => _ | None => _ end] =>
    destruct v eqn:?; try discriminate R end.
  inversion R; subst. eexists. split; reflexivity.
Qed.

Definition admit_VLaw := checked_decode decode_VLaw encode_VLaw.
Theorem admitted_VLaw_exact : forall fuel d x,
  admit_VLaw fuel d = Some x ->
  decode_VLaw fuel d = Some x /\ encode_VLaw fuel x = Some d.
Proof. exact (checked_decode_exact data_VLaw decode_VLaw encode_VLaw). Qed.
Theorem admitted_VLaw_tag : forall fuel d x,
  admit_VLaw fuel d = Some x -> exists fs, d = DRecord "VLaw" fs /\ List.length fs = 10%nat.
Proof.
  intros fuel d x E. apply admitted_VLaw_exact in E as [_ R].
  destruct fuel as [|k]; [discriminate|]. destruct x. cbn [encode_VLaw] in R. unfold RefinementWire.bind in R.
  repeat match type of R with context[match ?v with Some _ => _ | None => _ end] =>
    destruct v eqn:?; try discriminate R end.
  inversion R; subst. eexists. split; reflexivity.
Qed.

Definition admit_VMemoryAssumption := checked_decode decode_VMemoryAssumption encode_VMemoryAssumption.

Definition admit_VProofRef := checked_decode decode_VProofRef encode_VProofRef.

Definition admit_VHypothesisRef := checked_decode decode_VHypothesisRef encode_VHypothesisRef.

Definition admit_VTrustedLawRef := checked_decode decode_VTrustedLawRef encode_VTrustedLawRef.

Definition admit_VLawRef := checked_decode decode_VLawRef encode_VLawRef.
Theorem admitted_VLawRef_exact : forall fuel d x,
  admit_VLawRef fuel d = Some x ->
  decode_VLawRef fuel d = Some x /\ encode_VLawRef fuel x = Some d.
Proof. exact (checked_decode_exact data_VLawRef decode_VLawRef encode_VLawRef). Qed.

Definition admit_VReference := checked_decode decode_VReference encode_VReference.

Definition admit_VReflStep := checked_decode decode_VReflStep encode_VReflStep.

Definition admit_VExactStep := checked_decode decode_VExactStep encode_VExactStep.

Definition admit_VApplyStep := checked_decode decode_VApplyStep encode_VApplyStep.

Definition admit_VAssumeStep := checked_decode decode_VAssumeStep encode_VAssumeStep.

Definition admit_VRewriteStep := checked_decode decode_VRewriteStep encode_VRewriteStep.

Definition admit_VContradictionStep := checked_decode decode_VContradictionStep encode_VContradictionStep.

Definition admit_VProofCaseArm := checked_decode decode_VProofCaseArm encode_VProofCaseArm.

Definition admit_VCasesStep := checked_decode decode_VCasesStep encode_VCasesStep.

Definition admit_VProductStep := checked_decode decode_VProductStep encode_VProductStep.

Definition admit_VInductionStep := checked_decode decode_VInductionStep encode_VInductionStep.

Definition admit_VLetStep := checked_decode decode_VLetStep encode_VLetStep.

Definition admit_VProofStep := checked_decode decode_VProofStep encode_VProofStep.

Definition admit_VProof := checked_decode decode_VProof encode_VProof.
Theorem admitted_VProof_exact : forall fuel d x,
  admit_VProof fuel d = Some x ->
  decode_VProof fuel d = Some x /\ encode_VProof fuel x = Some d.
Proof. exact (checked_decode_exact data_VProof decode_VProof encode_VProof). Qed.
Theorem admitted_VProof_tag : forall fuel d x,
  admit_VProof fuel d = Some x -> exists fs, d = DRecord "VProof" fs /\ List.length fs = 8%nat.
Proof.
  intros fuel d x E. apply admitted_VProof_exact in E as [_ R].
  destruct fuel as [|k]; [discriminate|]. destruct x. cbn [encode_VProof] in R. unfold RefinementWire.bind in R.
  repeat match type of R with context[match ?v with Some _ => _ | None => _ end] =>
    destruct v eqn:?; try discriminate R end.
  inversion R; subst. eexists. split; reflexivity.
Qed.

Definition admit_VRefinementDecl := checked_decode decode_VRefinementDecl encode_VRefinementDecl.

Definition admit_VModule := checked_decode decode_VModule encode_VModule.
Theorem admitted_VModule_exact : forall fuel d x,
  admit_VModule fuel d = Some x ->
  decode_VModule fuel d = Some x /\ encode_VModule fuel x = Some d.
Proof. exact (checked_decode_exact data_VModule decode_VModule encode_VModule). Qed.
Theorem admitted_VModule_tag : forall fuel d x,
  admit_VModule fuel d = Some x -> exists fs, d = DRecord "VModule" fs /\ List.length fs = 5%nat.
Proof.
  intros fuel d x E. apply admitted_VModule_exact in E as [_ R].
  destruct fuel as [|k]; [discriminate|]. destruct x. cbn [encode_VModule] in R. unfold RefinementWire.bind in R.
  repeat match type of R with context[match ?v with Some _ => _ | None => _ end] =>
    destruct v eqn:?; try discriminate R end.
  inversion R; subst. eexists. split; reflexivity.
Qed.

Definition admit_KIntType := checked_decode decode_KIntType encode_KIntType.

Definition admit_KValueType := checked_decode decode_KValueType encode_KValueType.

Definition admit_KIndexedType := checked_decode decode_KIndexedType encode_KIndexedType.

Definition admit_KFloatType := checked_decode decode_KFloatType encode_KFloatType.

Definition admit_KType := checked_decode decode_KType encode_KType.
Theorem admitted_KType_exact : forall fuel d x,
  admit_KType fuel d = Some x ->
  decode_KType fuel d = Some x /\ encode_KType fuel x = Some d.
Proof. exact (checked_decode_exact data_KType decode_KType encode_KType). Qed.
Theorem admitted_KType_tag : forall fuel d x,
  admit_KType fuel d = Some x -> exists fs, d = DRecord "KType" fs /\ List.length fs = 1%nat.
Proof.
  intros fuel d x E. apply admitted_KType_exact in E as [_ R].
  destruct fuel as [|k]; [discriminate|]. destruct x. cbn [encode_KType] in R. unfold RefinementWire.bind in R.
  repeat match type of R with context[match ?v with Some _ => _ | None => _ end] =>
    destruct v eqn:?; try discriminate R end.
  inversion R; subst. eexists. split; reflexivity.
Qed.

Definition admit_KVar := checked_decode decode_KVar encode_KVar.

Definition admit_KLiteral := checked_decode decode_KLiteral encode_KLiteral.

Definition admit_KCall := checked_decode decode_KCall encode_KCall.

Definition admit_KPrim := checked_decode decode_KPrim encode_KPrim.

Definition admit_KProjection := checked_decode decode_KProjection encode_KProjection.

Definition admit_KElement := checked_decode decode_KElement encode_KElement.

Definition admit_KFloatLiteral := checked_decode decode_KFloatLiteral encode_KFloatLiteral.

Definition admit_KFloatPrim := checked_decode decode_KFloatPrim encode_KFloatPrim.

Definition admit_KTerm := checked_decode decode_KTerm encode_KTerm.
Theorem admitted_KTerm_exact : forall fuel d x,
  admit_KTerm fuel d = Some x ->
  decode_KTerm fuel d = Some x /\ encode_KTerm fuel x = Some d.
Proof. exact (checked_decode_exact data_KTerm decode_KTerm encode_KTerm). Qed.
Theorem admitted_KTerm_tag : forall fuel d x,
  admit_KTerm fuel d = Some x -> exists fs, d = DRecord "KTerm" fs /\ List.length fs = 1%nat.
Proof.
  intros fuel d x E. apply admitted_KTerm_exact in E as [_ R].
  destruct fuel as [|k]; [discriminate|]. destruct x. cbn [encode_KTerm] in R. unfold RefinementWire.bind in R.
  repeat match type of R with context[match ?v with Some _ => _ | None => _ end] =>
    destruct v eqn:?; try discriminate R end.
  inversion R; subst. eexists. split; reflexivity.
Qed.

Definition admit_KEq := checked_decode decode_KEq encode_KEq.

Definition admit_KForall := checked_decode decode_KForall encode_KForall.

Definition admit_KImplies := checked_decode decode_KImplies encode_KImplies.

Definition admit_KAnd := checked_decode decode_KAnd encode_KAnd.

Definition admit_KOr := checked_decode decode_KOr encode_KOr.

Definition admit_KFalsity := checked_decode decode_KFalsity encode_KFalsity.

Definition admit_KExists := checked_decode decode_KExists encode_KExists.

Definition admit_KProp := checked_decode decode_KProp encode_KProp.
Theorem admitted_KProp_exact : forall fuel d x,
  admit_KProp fuel d = Some x ->
  decode_KProp fuel d = Some x /\ encode_KProp fuel x = Some d.
Proof. exact (checked_decode_exact data_KProp decode_KProp encode_KProp). Qed.
Theorem admitted_KProp_tag : forall fuel d x,
  admit_KProp fuel d = Some x -> exists fs, d = DRecord "KProp" fs /\ List.length fs = 1%nat.
Proof.
  intros fuel d x E. apply admitted_KProp_exact in E as [_ R].
  destruct fuel as [|k]; [discriminate|]. destruct x. cbn [encode_KProp] in R. unfold RefinementWire.bind in R.
  repeat match type of R with context[match ?v with Some _ => _ | None => _ end] =>
    destruct v eqn:?; try discriminate R end.
  inversion R; subst. eexists. split; reflexivity.
Qed.

Definition admit_KFarkas := checked_decode decode_KFarkas encode_KFarkas.

Definition admit_KSplit := checked_decode decode_KSplit encode_KSplit.

Definition admit_KDisjunctionCases := checked_decode decode_KDisjunctionCases encode_KDisjunctionCases.

Definition admit_KCertificate := checked_decode decode_KCertificate encode_KCertificate.
Theorem admitted_KCertificate_exact : forall fuel d x,
  admit_KCertificate fuel d = Some x ->
  decode_KCertificate fuel d = Some x /\ encode_KCertificate fuel x = Some d.
Proof. exact (checked_decode_exact data_KCertificate decode_KCertificate encode_KCertificate). Qed.
Theorem admitted_KCertificate_tag : forall fuel d x,
  admit_KCertificate fuel d = Some x -> exists fs, d = DRecord "KCertificate" fs /\ List.length fs = 1%nat.
Proof.
  intros fuel d x E. apply admitted_KCertificate_exact in E as [_ R].
  destruct fuel as [|k]; [discriminate|]. destruct x. cbn [encode_KCertificate] in R. unfold RefinementWire.bind in R.
  repeat match type of R with context[match ?v with Some _ => _ | None => _ end] =>
    destruct v eqn:?; try discriminate R end.
  inversion R; subst. eexists. split; reflexivity.
Qed.

Definition admit_KRefl := checked_decode decode_KRefl encode_KRefl.

Definition admit_KAllI := checked_decode decode_KAllI encode_KAllI.

Definition admit_KAllE := checked_decode decode_KAllE encode_KAllE.

Definition admit_KHyp := checked_decode decode_KHyp encode_KHyp.

Definition admit_KImpI := checked_decode decode_KImpI encode_KImpI.

Definition admit_KImpE := checked_decode decode_KImpE encode_KImpE.

Definition admit_KEqE := checked_decode decode_KEqE encode_KEqE.

Definition admit_KCondE := checked_decode decode_KCondE encode_KCondE.

Definition admit_KArithmeticFact := checked_decode decode_KArithmeticFact encode_KArithmeticFact.

Definition admit_KLinear := checked_decode decode_KLinear encode_KLinear.

Definition admit_KAndI := checked_decode decode_KAndI encode_KAndI.

Definition admit_KAndE := checked_decode decode_KAndE encode_KAndE.

Definition admit_KOrI := checked_decode decode_KOrI encode_KOrI.

Definition admit_KOrE := checked_decode decode_KOrE encode_KOrE.

Definition admit_KFalseE := checked_decode decode_KFalseE encode_KFalseE.

Definition admit_KInd := checked_decode decode_KInd encode_KInd.

Definition admit_KExI := checked_decode decode_KExI encode_KExI.

Definition admit_KExE := checked_decode decode_KExE encode_KExE.

Definition admit_KFloatFact := checked_decode decode_KFloatFact encode_KFloatFact.

Definition admit_KIntFact := checked_decode decode_KIntFact encode_KIntFact.

Definition admit_KProof := checked_decode decode_KProof encode_KProof.
Theorem admitted_KProof_exact : forall fuel d x,
  admit_KProof fuel d = Some x ->
  decode_KProof fuel d = Some x /\ encode_KProof fuel x = Some d.
Proof. exact (checked_decode_exact data_KProof decode_KProof encode_KProof). Qed.
Theorem admitted_KProof_tag : forall fuel d x,
  admit_KProof fuel d = Some x -> exists fs, d = DRecord "KProof" fs /\ List.length fs = 1%nat.
Proof.
  intros fuel d x E. apply admitted_KProof_exact in E as [_ R].
  destruct fuel as [|k]; [discriminate|]. destruct x. cbn [encode_KProof] in R. unfold RefinementWire.bind in R.
  repeat match type of R with context[match ?v with Some _ => _ | None => _ end] =>
    destruct v eqn:?; try discriminate R end.
  inversion R; subst. eexists. split; reflexivity.
Qed.

Definition admit_KDefinition := checked_decode decode_KDefinition encode_KDefinition.

Definition admit_OPremise := checked_decode decode_OPremise encode_OPremise.

Definition admit_OProofUse := checked_decode decode_OProofUse encode_OProofUse.

Definition admit_OLawUse := checked_decode decode_OLawUse encode_OLawUse.
Theorem admitted_OLawUse_exact : forall fuel d x,
  admit_OLawUse fuel d = Some x ->
  decode_OLawUse fuel d = Some x /\ encode_OLawUse fuel x = Some d.
Proof. exact (checked_decode_exact data_OLawUse decode_OLawUse encode_OLawUse). Qed.

Definition admit_OUse := checked_decode decode_OUse encode_OUse.
Theorem admitted_OUse_exact : forall fuel d x,
  admit_OUse fuel d = Some x ->
  decode_OUse fuel d = Some x /\ encode_OUse fuel x = Some d.
Proof. exact (checked_decode_exact data_OUse decode_OUse encode_OUse). Qed.

Definition admit_ORecordedLaw := checked_decode decode_ORecordedLaw encode_ORecordedLaw.
Theorem admitted_ORecordedLaw_exact : forall fuel d x,
  admit_ORecordedLaw fuel d = Some x ->
  decode_ORecordedLaw fuel d = Some x /\ encode_ORecordedLaw fuel x = Some d.
Proof. exact (checked_decode_exact data_ORecordedLaw decode_ORecordedLaw encode_ORecordedLaw). Qed.

Definition admit_OObligation := checked_decode decode_OObligation encode_OObligation.
Theorem admitted_OObligation_exact : forall fuel d x,
  admit_OObligation fuel d = Some x ->
  decode_OObligation fuel d = Some x /\ encode_OObligation fuel x = Some d.
Proof. exact (checked_decode_exact data_OObligation decode_OObligation encode_OObligation). Qed.
Theorem admitted_OObligation_tag : forall fuel d x,
  admit_OObligation fuel d = Some x -> exists fs, d = DRecord "OObligation" fs /\ List.length fs = 14%nat.
Proof.
  intros fuel d x E. apply admitted_OObligation_exact in E as [_ R].
  destruct fuel as [|k]; [discriminate|]. destruct x. cbn [encode_OObligation] in R. unfold RefinementWire.bind in R.
  repeat match type of R with context[match ?v with Some _ => _ | None => _ end] =>
    destruct v eqn:?; try discriminate R end.
  inversion R; subst. eexists. split; reflexivity.
Qed.

Definition admit_OPathClaim := checked_decode decode_OPathClaim encode_OPathClaim.

Definition admit_OWrittenProof := checked_decode decode_OWrittenProof encode_OWrittenProof.

Definition admit_ORefinement := checked_decode decode_ORefinement encode_ORefinement.

Definition admit_OMemoryAssumption := checked_decode decode_OMemoryAssumption encode_OMemoryAssumption.

Definition admit_OGuarded := checked_decode decode_OGuarded encode_OGuarded.

Definition admit_OCharacterization := checked_decode decode_OCharacterization encode_OCharacterization.

Definition admit_OObservedWritten := checked_decode decode_OObservedWritten encode_OObservedWritten.

Definition admit_OObservedAuxiliary := checked_decode decode_OObservedAuxiliary encode_OObservedAuxiliary.

Definition admit_OValidation := checked_decode decode_OValidation encode_OValidation.

Definition admit_OCallPrecondition := checked_decode decode_OCallPrecondition encode_OCallPrecondition.

Definition admit_OCall := checked_decode decode_OCall encode_OCall.

Definition admit_OPathCondition := checked_decode decode_OPathCondition encode_OPathCondition.

Definition admit_OReturnPath := checked_decode decode_OReturnPath encode_OReturnPath.

Definition admit_OCondition := checked_decode decode_OCondition encode_OCondition.

Definition admit_OLibrary := checked_decode decode_OLibrary encode_OLibrary.

Definition admit_OApplication := checked_decode decode_OApplication encode_OApplication.

Definition admit_OApplications := checked_decode decode_OApplications encode_OApplications.

Definition admit_APremise := checked_decode decode_APremise encode_APremise.

Definition admit_AModel := checked_decode decode_AModel encode_AModel.

Definition admit_AUnsafe := checked_decode decode_AUnsafe encode_AUnsafe.

Definition admit_ARuntimeCheck := checked_decode decode_ARuntimeCheck encode_ARuntimeCheck.

Definition admit_ADependency := checked_decode decode_ADependency encode_ADependency.

Definition admit_AEntry := checked_decode decode_AEntry encode_AEntry.
Theorem admitted_AEntry_exact : forall fuel d x,
  admit_AEntry fuel d = Some x ->
  decode_AEntry fuel d = Some x /\ encode_AEntry fuel x = Some d.
Proof. exact (checked_decode_exact data_AEntry decode_AEntry encode_AEntry). Qed.
Theorem admitted_AEntry_tag : forall fuel d x,
  admit_AEntry fuel d = Some x -> exists fs, d = DRecord "AEntry" fs /\ List.length fs = 13%nat.
Proof.
  intros fuel d x E. apply admitted_AEntry_exact in E as [_ R].
  destruct fuel as [|k]; [discriminate|]. destruct x. cbn [encode_AEntry] in R. unfold RefinementWire.bind in R.
  repeat match type of R with context[match ?v with Some _ => _ | None => _ end] =>
    destruct v eqn:?; try discriminate R end.
  inversion R; subst. eexists. split; reflexivity.
Qed.

Definition admit_OImportedContract := checked_decode decode_OImportedContract encode_OImportedContract.

Definition admit_OContract := checked_decode decode_OContract encode_OContract.
Theorem admitted_OContract_exact : forall fuel d x,
  admit_OContract fuel d = Some x ->
  decode_OContract fuel d = Some x /\ encode_OContract fuel x = Some d.
Proof. exact (checked_decode_exact data_OContract decode_OContract encode_OContract). Qed.
Theorem admitted_OContract_tag : forall fuel d x,
  admit_OContract fuel d = Some x -> exists fs, d = DRecord "OContract" fs /\ List.length fs = 33%nat.
Proof.
  intros fuel d x E. apply admitted_OContract_exact in E as [_ R].
  destruct fuel as [|k]; [discriminate|]. destruct x. cbn [encode_OContract] in R. unfold RefinementWire.bind in R.
  repeat match type of R with context[match ?v with Some _ => _ | None => _ end] =>
    destruct v eqn:?; try discriminate R end.
  inversion R; subst. eexists. split; reflexivity.
Qed.

Definition admit_OProgram := checked_decode decode_OProgram encode_OProgram.
Theorem admitted_OProgram_exact : forall fuel d x,
  admit_OProgram fuel d = Some x ->
  decode_OProgram fuel d = Some x /\ encode_OProgram fuel x = Some d.
Proof. exact (checked_decode_exact data_OProgram decode_OProgram encode_OProgram). Qed.
Theorem admitted_OProgram_tag : forall fuel d x,
  admit_OProgram fuel d = Some x -> exists fs, d = DRecord "OProgram" fs /\ List.length fs = 16%nat.
Proof.
  intros fuel d x E. apply admitted_OProgram_exact in E as [_ R].
  destruct fuel as [|k]; [discriminate|]. destruct x. cbn [encode_OProgram] in R. unfold RefinementWire.bind in R.
  repeat match type of R with context[match ?v with Some _ => _ | None => _ end] =>
    destruct v eqn:?; try discriminate R end.
  inversion R; subst. eexists. split; reflexivity.
Qed.

Definition admit_OProgramWithRecordedLaws := checked_decode decode_OProgramWithRecordedLaws encode_OProgramWithRecordedLaws.
Theorem admitted_OProgramWithRecordedLaws_exact : forall fuel d x,
  admit_OProgramWithRecordedLaws fuel d = Some x ->
  decode_OProgramWithRecordedLaws fuel d = Some x /\ encode_OProgramWithRecordedLaws fuel x = Some d.
Proof. exact (checked_decode_exact data_OProgramWithRecordedLaws decode_OProgramWithRecordedLaws encode_OProgramWithRecordedLaws). Qed.

Definition admit_OProgramNode := checked_decode decode_OProgramNode encode_OProgramNode.
Theorem admitted_OProgramNode_exact : forall fuel d x,
  admit_OProgramNode fuel d = Some x ->
  decode_OProgramNode fuel d = Some x /\ encode_OProgramNode fuel x = Some d.
Proof. exact (checked_decode_exact data_OProgramNode decode_OProgramNode encode_OProgramNode). Qed.

Definition admit_OVerdict := checked_decode decode_OVerdict encode_OVerdict.

Definition admit_OResult := checked_decode decode_OResult encode_OResult.
Theorem admitted_OResult_exact : forall fuel d x,
  admit_OResult fuel d = Some x ->
  decode_OResult fuel d = Some x /\ encode_OResult fuel x = Some d.
Proof. exact (checked_decode_exact data_OResult decode_OResult encode_OResult). Qed.
Theorem admitted_OResult_tag : forall fuel d x,
  admit_OResult fuel d = Some x -> exists fs, d = DRecord "OResult" fs /\ List.length fs = 4%nat.
Proof.
  intros fuel d x E. apply admitted_OResult_exact in E as [_ R].
  destruct fuel as [|k]; [discriminate|]. destruct x. cbn [encode_OResult] in R. unfold RefinementWire.bind in R.
  repeat match type of R with context[match ?v with Some _ => _ | None => _ end] =>
    destruct v eqn:?; try discriminate R end.
  inversion R; subst. eexists. split; reflexivity.
Qed.

Definition admit_OUnsafeDependency := checked_decode decode_OUnsafeDependency encode_OUnsafeDependency.

Definition admit_ORuntimeCheck := checked_decode decode_ORuntimeCheck encode_ORuntimeCheck.

Definition admit_OImportedDependency := checked_decode decode_OImportedDependency encode_OImportedDependency.

Definition admit_OLibraryDependency := checked_decode decode_OLibraryDependency encode_OLibraryDependency.

Definition admit_OClaimUse := checked_decode decode_OClaimUse encode_OClaimUse.

Definition admit_OClaimClosure := checked_decode decode_OClaimClosure encode_OClaimClosure.

Definition admit_OTrustClosure := checked_decode decode_OTrustClosure encode_OTrustClosure.
Theorem admitted_OTrustClosure_exact : forall fuel d x,
  admit_OTrustClosure fuel d = Some x ->
  decode_OTrustClosure fuel d = Some x /\ encode_OTrustClosure fuel x = Some d.
Proof. exact (checked_decode_exact data_OTrustClosure decode_OTrustClosure encode_OTrustClosure). Qed.
Theorem admitted_OTrustClosure_tag : forall fuel d x,
  admit_OTrustClosure fuel d = Some x -> exists fs, d = DRecord "OTrustClosure" fs /\ List.length fs = 6%nat.
Proof.
  intros fuel d x E. apply admitted_OTrustClosure_exact in E as [_ R].
  destruct fuel as [|k]; [discriminate|]. destruct x. cbn [encode_OTrustClosure] in R. unfold RefinementWire.bind in R.
  repeat match type of R with context[match ?v with Some _ => _ | None => _ end] =>
    destruct v eqn:?; try discriminate R end.
  inversion R; subst. eexists. split; reflexivity.
Qed.

Definition admit_ErasureReport := checked_decode decode_ErasureReport encode_ErasureReport.

Definition admit_AbiPair := checked_decode decode_AbiPair encode_AbiPair.
Theorem admitted_AbiPair_exact : forall fuel d x,
  admit_AbiPair fuel d = Some x ->
  decode_AbiPair fuel d = Some x /\ encode_AbiPair fuel x = Some d.
Proof. exact (checked_decode_exact data_AbiPair decode_AbiPair encode_AbiPair). Qed.
Theorem admitted_AbiPair_tag : forall fuel d x,
  admit_AbiPair fuel d = Some x -> exists fs, d = DRecord "AbiPair" fs /\ List.length fs = 5%nat.
Proof.
  intros fuel d x E. apply admitted_AbiPair_exact in E as [_ R].
  destruct fuel as [|k]; [discriminate|]. destruct x. cbn [encode_AbiPair] in R. unfold RefinementWire.bind in R.
  repeat match type of R with context[match ?v with Some _ => _ | None => _ end] =>
    destruct v eqn:?; try discriminate R end.
  inversion R; subst. eexists. split; reflexivity.
Qed.

Definition admit_Coefficient := checked_decode decode_Coefficient encode_Coefficient.

Definition admit_StringPair := checked_decode decode_StringPair encode_StringPair.

Definition admit_RuntimeLowering := checked_decode decode_RuntimeLowering encode_RuntimeLowering.

Definition admit_ErasurePlan := checked_decode decode_ErasurePlan encode_ErasurePlan.
Theorem admitted_ErasurePlan_exact : forall fuel d x,
  admit_ErasurePlan fuel d = Some x ->
  decode_ErasurePlan fuel d = Some x /\ encode_ErasurePlan fuel x = Some d.
Proof. exact (checked_decode_exact data_ErasurePlan decode_ErasurePlan encode_ErasurePlan). Qed.
Theorem admitted_ErasurePlan_tag : forall fuel d x,
  admit_ErasurePlan fuel d = Some x -> exists fs, d = DRecord "ErasurePlan" fs /\ List.length fs = 3%nat.
Proof.
  intros fuel d x E. apply admitted_ErasurePlan_exact in E as [_ R].
  destruct fuel as [|k]; [discriminate|]. destruct x. cbn [encode_ErasurePlan] in R. unfold RefinementWire.bind in R.
  repeat match type of R with context[match ?v with Some _ => _ | None => _ end] =>
    destruct v eqn:?; try discriminate R end.
  inversion R; subst. eexists. split; reflexivity.
Qed.

Definition admit_Compilation := checked_decode decode_Compilation encode_Compilation.
Theorem admitted_Compilation_exact : forall fuel d x,
  admit_Compilation fuel d = Some x ->
  decode_Compilation fuel d = Some x /\ encode_Compilation fuel x = Some d.
Proof. exact (checked_decode_exact data_Compilation decode_Compilation encode_Compilation). Qed.
Theorem admitted_Compilation_tag : forall fuel d x,
  admit_Compilation fuel d = Some x -> exists fs, d = DRecord "Compilation" fs /\ List.length fs = 28%nat.
Proof.
  intros fuel d x E. apply admitted_Compilation_exact in E as [_ R].
  destruct fuel as [|k]; [discriminate|]. destruct x. cbn [encode_Compilation] in R. unfold RefinementWire.bind in R.
  repeat match type of R with context[match ?v with Some _ => _ | None => _ end] =>
    destruct v eqn:?; try discriminate R end.
  inversion R; subst. eexists. split; reflexivity.
Qed.

Definition admit_VTypeNode := checked_decode decode_VTypeNode encode_VTypeNode.

Definition admit_VExprNode := checked_decode decode_VExprNode encode_VExprNode.

Definition admit_VRefNode := checked_decode decode_VRefNode encode_VRefNode.

Definition admit_VStepNode := checked_decode decode_VStepNode encode_VStepNode.

Definition admit_KTypeNode := checked_decode decode_KTypeNode encode_KTypeNode.

Definition admit_KTermNode := checked_decode decode_KTermNode encode_KTermNode.

Definition admit_KPropNode := checked_decode decode_KPropNode encode_KPropNode.

Definition admit_KCertNode := checked_decode decode_KCertNode encode_KCertNode.

Definition admit_KProofNode := checked_decode decode_KProofNode encode_KProofNode.

Definition admit_CExprNode := checked_decode decode_CExprNode encode_CExprNode.

End CompilationTypedAdmission.

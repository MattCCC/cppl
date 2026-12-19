(* Schema of the compiler observation, using the resolved VIR and kernel
   constructors and the generated obligation/contract records. Structural
   validity is only a prerequisite for semantic validation. *)
From Stdlib Require Import List String Bool Arith NArith ZArith.
From CppL Require Import RefinementWire.
Import ListNotations RefinementWire.
Local Open Scope string_scope.
Module CompilationSnapshotSchema.
Definition VTypeNode_tags : list string := [
  "VInt"; "VBool"; "VProp"; "VVoid";
  "VFloat"; "VValue"].
Definition VExprNode_tags : list string := [
  "VParameterRef"; "VIntLiteral"; "VCall"; "VBinary";
  "VNegation"; "VConditional"; "VPlaceVersion"; "VPlaceRef";
  "VLoop"; "VIterate"; "VProjection"; "VElement";
  "VFormalEquality"; "VUniversal"; "VImplication"; "VConnective";
  "VReturnState"; "VUnknownVersion"; "VElementBound"; "VPathContradiction";
  "VCaseSplit"; "VUnsafeRegion"; "VMinus"; "VConversion";
  "VAggregate"; "VExceptionalExit"; "VExceptionalEdge"; "VExistential";
  "VInitializedRead"; "VEntryValue"; "VFloating"].
Definition VRefNode_tags : list string := [
  "VProofRef"; "VHypothesisRef"; "VTrustedLawRef"; "VLawRef"].
Definition OUse_tags : list string := ["OProofUse"; "OLawUse"].
Definition OProgramNode_tags : list string := ["OProgram"; "OProgramWithRecordedLaws"].
Definition VStepNode_tags : list string := [
  "VReflStep"; "VExactStep"; "VApplyStep"; "VAssumeStep";
  "VRewriteStep"; "VContradictionStep"; "VCasesStep"; "VProductStep";
  "VInductionStep"; "VLetStep"].
Definition KTypeNode_tags : list string := [
  "KIntType"; "KValueType"; "KIndexedType"; "KFloatType"].
Definition KTermNode_tags : list string := [
  "KVar"; "KLiteral"; "KCall"; "KPrim";
  "KProjection"; "KElement"; "KFloatLiteral"; "KFloatPrim"].
Definition KPropNode_tags : list string := [
  "KEq"; "KForall"; "KImplies"; "KAnd";
  "KOr"; "KFalsity"; "KExists"].
Definition KCertNode_tags : list string := [
  "KFarkas"; "KSplit"; "KDisjunctionCases"].
Definition KProofNode_tags : list string := [
  "KRefl"; "KAllI"; "KAllE"; "KHyp";
  "KImpI"; "KImpE"; "KEqE"; "KCondE";
  "KLinear"; "KAndI"; "KAndE"; "KOrI";
  "KOrE"; "KFalseE"; "KInd"; "KExI";
  "KExE"; "KFloatFact"; "KIntFact"].

Definition CExprNode_tags : list string := [
  "CParameterRef"; "CIntLiteral"; "CCall"; "CBinary";
  "CNegation"; "CConditional"; "CPlaceVersion"; "CPlaceRef";
  "CLoop"; "CIterate"; "CProjection"; "CElement";
  "CFormalEquality"; "CUniversal"; "CImplication"; "CConnective";
  "CReturnState"; "CUnknownVersion"; "CElementBound"; "CPathContradiction";
  "CCaseSplit"; "CCaseBinder"; "CUnsafeRegion"; "CMinus";
  "CConversion"; "CAggregate"; "CExceptionalExit"; "CExceptionalEdge";
  "CUnsupported"; "CExistential"; "CInitializedRead"; "CEntryValue";
  "CFloating"].

Definition compilation_schema : schema := fun tag =>
  match tag with
  | "BoundIndex" => Some [SNat; SNat; SNat; SBool; SBool; SNat; SInt; (SList (SRecord "BoundIndex"))]
  | "CRefinement" => Some [SBytes; (SList SInt); SBytes; (SList (SRecord "BoundIndex"))]
  | "CEnumerator" => Some [SBytes; SInt]
  | "CRepresentation" => Some [SBytes; SBytes; (SList (SRecord "CEnumerator")); SNat; (SList (SRecord "Component"));
      SBytes]
  | "CType" => Some [SNat; SNat; SBool; SBytes; (SList (SRecord "CRefinement")); (SRecord "CRepresentation");
      (SList (SRecord "CType")); SNat]
  | "CParameterRef" => Some [SNat; SBytes]
  | "CIntLiteral" => Some [SInt]
  | "CCallEffect" => Some [SNat; SNat; (SRecord "CType")]
  | "CCall" => Some [SBytes; SBytes; (SList (SRecord "CExpr")); (SList (SRecord "CCallEffect"));
      (SOption (SRecord "LibraryCall")); (SOption SBytes); SBytes; (SList SBytes); (SOption SBytes); SBool]
  | "CBinary" => Some [SNat; (SList (SRecord "CExpr"))]
  | "CNegation" => Some [(SList (SRecord "CExpr"))]
  | "CMinus" => Some [(SList (SRecord "CExpr"))]
  | "CConversion" => Some [(SList (SRecord "CExpr")); SBool; SBool; SBool]
  | "CProjection" => Some [SNat; (SList (SRecord "CExpr"))]
  | "CElement" => Some [(SList (SRecord "CExpr"))]
  | "CAggregate" => Some [(SList (SRecord "CExpr"))]
  | "CFormalEquality" => Some [(SRecord "CType"); (SList (SRecord "CExpr"))]
  | "CUniversal" => Some [(SList (SRecord "CType")); (SList (SRecord "CExpr"))]
  | "CExistential" => Some [(SList (SRecord "CType")); (SList (SRecord "CExpr"))]
  | "CImplication" => Some [(SList (SRecord "CExpr"))]
  | "CConnective" => Some [SNat; (SList (SRecord "CExpr"))]
  | "CConditional" => Some [(SList (SRecord "CExpr"))]
  | "CPlaceStep" => Some [SNat; SNat; SNat]
  | "CPlaceRoot" => Some [SNat; SNat; SNat]
  | "CPlace" => Some [(SRecord "CPlaceRoot"); (SList (SRecord "CPlaceStep")); SBytes]
  | "CElementBound" => Some [(SList (SRecord "CExpr")); (SList (SRecord "CExpr"))]
  | "CCapability" => Some [SNat; (SRecord "CPlace"); (SList (SRecord "CExpr")); SBool; (SRecord "Location")]
  | "CPlaceVersion" => Some [SNat; (SRecord "CPlace"); (SList (SRecord "CExpr")); (SRecord "CType")]
  | "CPlaceRef" => Some [SNat; (SRecord "CPlace")]
  | "CLoop" => Some [SNat; (SList SNat); (SList (SRecord "CPlace")); SNat; SNat; (SList (SRecord "CExpr"))]
  | "CIterate" => Some [SNat; (SList (SRecord "CExpr"))]
  | "CPathContradiction" => Some [SBytes; (SList (SRecord "CExpr"))]
  | "CCaseSplit" => Some [SBytes; (SList (SRecord "CCaseArm")); (SList (SRecord "CExpr"))]
  | "CUnsafeRegion" => Some [SBytes; (SList (SRecord "CExpr"))]
  | "CCaseBinder" => Some [SBytes; SNat; SNat]
  | "CReturnState" => Some [(SList (SRecord "CExpr"))]
  | "CUnknownVersion" => Some [SNat; (SRecord "CPlace"); (SRecord "CType"); (SList (SRecord "CExpr")); SBool]
  | "CExceptionalExit" => Some [(SList (SRecord "CExpr"))]
  | "CThrowingSite" => Some [SBytes; SBytes; SBytes; (SRecord "Location")]
  | "CExceptionalEdge" => Some [(SList (SRecord "CThrowingSite")); (SList (SRecord "CExpr"))]
  | "CUnsupported" => Some [SBytes]
  | "CFloating" => Some [SNat; SNat; (SList (SRecord "CExpr"))]
  | "CInitializedRead" => Some [(SList (SRecord "CExpr")); SNat]
  | "CEntryValue" => Some [(SList (SRecord "CExpr"))]
  | "CExpr" => Some [(SRecord "CType"); (SRecord "Location"); (SChoice CExprNode_tags)]
  | "CParameter" => Some [SBytes; (SRecord "CType"); SNat]
  | "CTemplateArgument" => Some [SNat; SInt; SBytes]
  | "CDiagnostic" => Some [SNat; SNat; SBytes; (SRecord "Location")]
  | "COverride" => Some [SBytes; SBytes; (SRecord "Location"); (SList SBytes)]
  | "CTranslationUnit" => Some [(SList (SRecord "CFunction")); (SList (SRecord "COverride"));
      (SList (SRecord "CDiagnostic")); SBool; SBytes; SBytes]
  | "CCaseArm" => Some [(SOption SNat); SNat]
  | "CDispatch" => Some [SBool; (SList SBytes); SNat; (SList (SOption (SList SNat)))]
  | "CExposedCall" => Some [SBytes; SBytes; SBytes; (SRecord "Location"); SBytes; SNat; SBytes]
  | "CSplitSubject" => Some [SBytes; (SRecord "CType")]
  | "CGhostError" => Some [SBytes; SBytes; (SRecord "Location")]
  | "CGhostCall" => Some [SBytes; SBytes; SBytes; (SRecord "Location")]
  | "CFunction" => Some [SBytes; SBytes; SBytes; (SList (SRecord "CParameter")); (SRecord "CType");
      (SRecord "Location"); SBool; SNat; SBool; SBytes; SBool; SBytes; (SList (SRecord "CTemplateArgument"));
      (SOption (SRecord "CExpr")); (SList (SRecord "CCapability")); (SOption SBytes); (SOption SBytes);
      (SOption SBytes); (SOption SBytes); (SOption (SRecord "CDispatch")); (SOption SNat);
      (SList (SRecord "CExpr")); (SOption SNat); (SList (SRecord "CExposedCall")); (SList (SRecord "CExposedCall"));
      (SList (SRecord "CExposedCall")); (SList SBool); (SList SBytes); (SList SBytes);
      (SList (SRecord "CSplitSubject")); (SList SBytes); (SList (SRecord "CGhostError"));
      (SList (SRecord "CGhostCall")); (SList SNat); SBool; SBool; (SOption (SList SBytes))]
  | "Location" => Some [SBytes; SNat; SNat]
  | "ByteSpan" => Some [SNat; SNat]
  | "Range" => Some [(SRecord "Location"); (SRecord "ByteSpan")]
  | "Component" => Some [SBytes; (SRecord "Location"); SBool]
  | "LibraryCall" => Some [SNat; SNat; SNat]
  | "VInt" => Some [SNat; SBool]
  | "VBool" => Some []
  | "VProp" => Some []
  | "VVoid" => Some []
  | "VFloat" => Some [SNat]
  | "VValue" => Some [(SList (SRecord "VType"))]
  | "VRefinement" => Some [SBytes; (SList SInt); SBytes; (SList (SRecord "BoundIndex"))]
  | "VEnumerator" => Some [SBytes; SInt]
  | "VRepresentation" => Some [
      SBytes; SBytes; (SList (SRecord "VEnumerator")); SNat;
      (SList (SRecord "Component")); SBytes]
  | "VType" => Some [(SChoice VTypeNode_tags); (SList (SRecord "VRefinement")); (SRecord "VRepresentation")]
  | "VPlaceRoot" => Some [SNat; SNat; SNat]
  | "VPlaceStep" => Some [SNat; SNat; SNat]
  | "VPlace" => Some [(SRecord "VPlaceRoot"); (SList (SRecord "VPlaceStep")); SBytes]
  | "VParameter" => Some [SBytes; (SRecord "VType"); SNat]
  | "VParameterRef" => Some [SNat; SBytes]
  | "VIntLiteral" => Some [SInt]
  | "VCallEffect" => Some [SNat; SNat; (SRecord "VType")]
  | "VCall" => Some [
      SBytes; SBytes; (SList (SRecord "VExpr")); (SList (SRecord "VCallEffect"));
      (SOption (SRecord "LibraryCall")); (SOption SBytes); (SList SBytes); (SOption SBytes); SBool]
  | "VBinary" => Some [SNat; (SList (SRecord "VExpr")); SBool]
  | "VNegation" => Some [(SList (SRecord "VExpr"))]
  | "VConditional" => Some [(SList (SRecord "VExpr"))]
  | "VPlaceVersion" => Some [SNat; (SRecord "VPlace"); (SList (SRecord "VExpr")); (SRecord "VType")]
  | "VPlaceRef" => Some [SNat; (SRecord "VPlace")]
  | "VLoop" => Some [
      SNat; (SList SNat); (SList (SRecord "VPlace")); SNat;
      SNat; (SList (SRecord "VExpr"))]
  | "VIterate" => Some [SNat; (SList (SRecord "VExpr"))]
  | "VProjection" => Some [SNat; (SList (SRecord "VExpr"))]
  | "VElement" => Some [(SList (SRecord "VExpr"))]
  | "VFormalEquality" => Some [(SRecord "VType"); (SList (SRecord "VExpr"))]
  | "VUniversal" => Some [(SList (SRecord "VType")); (SList (SRecord "VExpr"))]
  | "VImplication" => Some [(SList (SRecord "VExpr"))]
  | "VConnective" => Some [SNat; (SList (SRecord "VExpr"))]
  | "VReturnState" => Some [(SList (SRecord "VExpr"))]
  | "VUnknownVersion" => Some [
      SNat; (SRecord "VPlace"); (SRecord "VType"); (SList (SRecord "VExpr"));
      SBool]
  | "VElementBound" => Some [(SList (SRecord "VExpr")); (SList (SRecord "VExpr"))]
  | "VPathContradiction" => Some [(SOption SNat); SBytes; (SList (SRecord "VExpr")); (SOption SBytes)]
  | "VCaseArm" => Some [(SOption SNat); SBytes; (SRecord "Location")]
  | "VCaseSplit" => Some [
      SBool; SBool; SNat; (SList (SRecord "VCaseArm"));
      (SList (SRecord "VExpr"))]
  | "VUnsafeRegion" => Some [(SList (SRecord "VExpr"))]
  | "VMinus" => Some [(SList (SRecord "VExpr"))]
  | "VConversion" => Some [(SList (SRecord "VExpr")); SBool; SBool; SBool]
  | "VAggregate" => Some [(SList (SRecord "VExpr"))]
  | "VExceptionalExit" => Some [(SList (SRecord "VExpr"))]
  | "VExceptionalEdge" => Some [(SList (SRecord "VExpr"))]
  | "VExistential" => Some [(SList (SRecord "VType")); (SList (SRecord "VExpr"))]
  | "VInitializedRead" => Some [(SList (SRecord "VExpr")); SNat]
  | "VEntryValue" => Some [(SList (SRecord "VExpr"))]
  | "VFloating" => Some [SNat; SNat; (SList (SRecord "VExpr"))]
  | "VExpr" => Some [SNat; (SRecord "VType"); (SRecord "Range"); (SChoice VExprNode_tags)]
  | "VCapability" => Some [
      SNat; SNat; (SRecord "VPlace"); (SList (SRecord "VExpr"));
      SBool; (SRecord "Location"); SBytes]
  | "VContract" => Some [
      (SList (SRecord "VExpr")); (SList (SRecord "VCapability")); (SRecord "VExpr"); (SRecord "Range");
      (SList (SRecord "VExpr")); (SRecord "Range")]
  | "VDispatch" => Some [SBool; (SList SBytes); SNat; (SList (SOption (SList SNat)))]
  | "VFunction" => Some [
      SNat; SBytes; SBytes; (SList (SRecord "VParameter"));
      (SRecord "VType"); SNat; (SOption (SRecord "VContract")); (SList (SRecord "VContract"));
      (SOption (SRecord "VExpr")); (SOption (SRecord "VExpr")); (SOption (SRecord "VDispatch")); (SOption SNat);
      (SList (SRecord "VExpr")); SBool; SBool; SBytes;
      (SList SNat); (SRecord "Range")]
  | "VLaw" => Some [
      SNat; SBytes; (SList (SRecord "VParameter")); (SRecord "VExpr");
      (SOption (SRecord "VExpr")); (SRecord "Range"); (SRecord "Range"); (SRecord "Range");
      SBool; (SList (SRecord "VExpr"))]
  | "VMemoryAssumption" => Some [
      SBytes; (SList (SRecord "VParameter")); (SOption (SRecord "VExpr")); (SList (SRecord "VCapability"));
      (SRecord "Range"); (SList (SRecord "VExpr"))]
  | "VProofRef" => Some [SNat]
  | "VHypothesisRef" => Some [SNat]
  | "VTrustedLawRef" => Some [SNat]
  | "VLawRef" => Some [SNat]
  | "VReference" => Some [(SChoice VRefNode_tags); SBytes]
  | "VReflStep" => Some []
  | "VExactStep" => Some [(SRecord "VReference"); (SList (SRecord "VExpr"))]
  | "VApplyStep" => Some [(SRecord "VReference"); (SList (SRecord "VExpr"))]
  | "VAssumeStep" => Some [SBytes; (SRecord "VExpr")]
  | "VRewriteStep" => Some [(SRecord "VReference"); (SList (SRecord "VExpr"))]
  | "VContradictionStep" => Some [(SRecord "VReference"); (SList (SRecord "VExpr"))]
  | "VProofCaseArm" => Some [
      (SOption SNat); SBytes; SBool; (SList (SRecord "VProofStep"));
      (SRecord "Location")]
  | "VCasesStep" => Some [(SRecord "VExpr"); (SList (SRecord "VProofCaseArm"))]
  | "VProductStep" => Some [(SRecord "VExpr"); (SList (SRecord "VProofStep"))]
  | "VInductionStep" => Some [
      SNat; SBytes; (SRecord "VType"); SBool;
      (SList (SRecord "VProofStep")); (SList (SRecord "VProofStep")); (SRecord "Location"); (SRecord "Location")]
  | "VLetStep" => Some [
      SBytes; (SRecord "VExpr"); (SOption (SRecord "VReference")); (SList (SRecord "VExpr"));
      (SList (SRecord "VProofStep"))]
  | "VProofStep" => Some [(SChoice VStepNode_tags); (SRecord "Location")]
  | "VProof" => Some [
      SNat; SBytes; (SOption SNat); (SList (SRecord "VParameter"));
      (SRecord "VExpr"); (SList (SRecord "VProofStep")); (SRecord "Range"); (SList (SRecord "VExpr"))]
  | "VRefinementDecl" => Some [
      SBytes; (SRecord "VType"); (SList (SRecord "VParameter")); (SRecord "VExpr");
      (SRecord "Range"); (SRecord "Range"); SBytes]
  | "VModule" => Some [
      (SList (SRecord "VFunction")); (SList (SRecord "VLaw")); (SList (SRecord "VMemoryAssumption")); (SList (SRecord "VProof"));
      (SList (SRecord "VRefinementDecl"))]
  | "KIntType" => Some [SNat; SNat]
  | "KValueType" => Some [SBytes; (SList (SRecord "KType"))]
  | "KIndexedType" => Some [(SList (SRecord "KType")); SInt]
  | "KFloatType" => Some [SNat]
  | "KType" => Some [(SChoice KTypeNode_tags)]
  | "KVar" => Some [SNat]
  | "KLiteral" => Some [(SRecord "KIntType"); SInt]
  | "KCall" => Some [SNat; (SList (SRecord "KTerm"))]
  | "KPrim" => Some [SNat; (SRecord "KIntType"); (SList (SRecord "KTerm"))]
  | "KProjection" => Some [(SRecord "KType"); SNat; (SList (SRecord "KTerm"))]
  | "KElement" => Some [(SRecord "KType"); (SList (SRecord "KTerm"))]
  | "KFloatLiteral" => Some [SNat; SNat]
  | "KFloatPrim" => Some [SNat; (SRecord "KType"); (SList (SRecord "KTerm"))]
  | "KTerm" => Some [(SChoice KTermNode_tags)]
  | "KEq" => Some [(SRecord "KType"); (SRecord "KTerm"); (SRecord "KTerm")]
  | "KForall" => Some [(SRecord "KType"); (SRecord "KProp")]
  | "KImplies" => Some [(SRecord "KProp"); (SRecord "KProp")]
  | "KAnd" => Some [(SRecord "KProp"); (SRecord "KProp")]
  | "KOr" => Some [(SRecord "KProp"); (SRecord "KProp")]
  | "KFalsity" => Some []
  | "KExists" => Some [(SRecord "KType"); (SRecord "KProp")]
  | "KProp" => Some [(SChoice KPropNode_tags)]
  | "KFarkas" => Some [(SList (SRecord "Coefficient"))]
  | "KSplit" => Some [(SList (SRecord "Coefficient")); SInt; (SRecord "KCertificate"); (SRecord "KCertificate")]
  | "KDisjunctionCases" => Some [SNat; (SRecord "KCertificate"); (SRecord "KCertificate")]
  | "KCertificate" => Some [(SChoice KCertNode_tags)]
  | "KRefl" => Some []
  | "KAllI" => Some [(SRecord "KType"); (SRecord "KProof")]
  | "KAllE" => Some [(SRecord "KProp"); (SRecord "KProof"); (SRecord "KTerm")]
  | "KHyp" => Some [SNat]
  | "KImpI" => Some [(SRecord "KProp"); (SRecord "KProof")]
  | "KImpE" => Some [(SRecord "KProp"); (SRecord "KProof"); (SRecord "KProof")]
  | "KEqE" => Some [
      (SRecord "KType"); (SRecord "KTerm"); (SRecord "KTerm"); (SRecord "KProp");
      (SRecord "KProof"); (SRecord "KProof")]
  | "KCondE" => Some [
      (SRecord "KType"); (SRecord "KTerm"); (SRecord "KTerm"); (SRecord "KTerm");
      (SRecord "KProp"); (SRecord "KProof"); (SRecord "KProof")]
  | "KArithmeticFact" => Some [(SRecord "KProp"); (SRecord "KProof")]
  | "KLinear" => Some [(SList (SRecord "KArithmeticFact")); (SRecord "KCertificate")]
  | "KAndI" => Some [(SRecord "KProof"); (SRecord "KProof")]
  | "KAndE" => Some [(SRecord "KProp"); (SRecord "KProof"); SBool]
  | "KOrI" => Some [(SRecord "KProof"); SBool]
  | "KOrE" => Some [(SRecord "KProp"); (SRecord "KProof"); (SRecord "KProof"); (SRecord "KProof")]
  | "KFalseE" => Some [(SRecord "KProof")]
  | "KInd" => Some [(SRecord "KType"); (SRecord "KProof"); (SRecord "KProof")]
  | "KExI" => Some [(SRecord "KType"); (SRecord "KTerm"); (SRecord "KProp"); (SRecord "KProof")]
  | "KExE" => Some [(SRecord "KProp"); (SRecord "KProof"); (SRecord "KProof")]
  | "KFloatFact" => Some [SNat; (SList (SRecord "KType"))]
  | "KIntFact" => Some [SNat; (SList (SRecord "KType"))]
  | "KProof" => Some [(SChoice KProofNode_tags)]
  | "KDefinition" => Some [
      SNat; SBytes; (SList (SRecord "KType")); (SRecord "KType");
      (SRecord "KTerm")]
  | "OPremise" => Some [
      SNat; SBytes; SBytes; (SRecord "Location");
      (SRecord "KProp"); SBool]
  | "OProofUse" => Some [SBytes; (SRecord "Location")]
  | "OLawUse" => Some [SBytes; (SRecord "Location")]
  | "ORecordedLaw" => Some [SNat; SBytes; (SList (SRecord "OPremise")); (SRecord "KProof")]
  | "OObligation" => Some [
      SBytes; SNat; SBytes; (SOption SNat);
      (SOption SNat); SBool; (SRecord "KProp"); (SRecord "Range");
      (SOption (SRecord "KProof")); (SList (SRecord "OPremise")); (SList (SChoice OUse_tags)); (SOption SBytes);
      (SList SBytes); (SList SBytes)]
  | "OPathClaim" => Some [
      SNat; (SOption SNat); SBytes; (SList (SRecord "KTerm"));
      (SList (SRecord "KType")); (SRecord "Location")]
  | "OWrittenProof" => Some [
      SNat; SBytes; (SOption SNat); (SRecord "KProp");
      SBool; (SList (SRecord "OPremise")); (SList (SChoice OUse_tags)); (SRecord "KProof");
      (SRecord "Range")]
  | "ORefinement" => Some [
      SBytes; (SList (SRecord "KType")); (SRecord "KProp"); SBytes;
      SBytes; (SOption SBytes); (SOption (SRecord "KProp")); (SOption (SRecord "VType"))]
  | "OMemoryAssumption" => Some [SBytes; SBytes; (SRecord "Location"); SBytes]
  | "OGuarded" => Some [
      SBytes; SBytes; SNat; (SList (SRecord "KType"));
      (SRecord "KProp"); SBytes; SBool]
  | "OCharacterization" => Some [SBytes; SNat]
  | "OObservedWritten" => Some [(SList (SRecord "KDefinition")); (SRecord "OWrittenProof"); SBool]
  | "OObservedAuxiliary" => Some [
      (SList (SRecord "KDefinition")); SBytes; (SRecord "KProp"); (SRecord "KProof");
      (SRecord "Location"); SBool]
  | "OValidation" => Some [SBytes; SBytes; (SRecord "Location")]
  | "OCallPrecondition" => Some [SNat; (SRecord "KProp")]
  | "OCall" => Some [
      SNat; SBytes; (SList (SRecord "KTerm")); (SRecord "KTerm");
      (SRecord "KType"); (SRecord "KProp"); (SList (SRecord "OCallPrecondition")); SNat]
  | "OPathCondition" => Some [(SRecord "KProp"); (SRecord "KProp"); SNat]
  | "OReturnPath" => Some [
      (SList (SRecord "OPathCondition")); (SList (SRecord "OCall")); (SRecord "KTerm"); SNat;
      (SRecord "KProp")]
  | "OCondition" => Some [SNat; (SList SNat)]
  | "OLibrary" => Some [
      SBytes; SBytes; (SRecord "LibraryCall"); (SList (SRecord "KType"));
      (SRecord "KType"); (SList (SRecord "KProp")); (SOption (SRecord "KProp"))]
  | "OApplication" => Some [SNat; (SRecord "KType"); (SList (SRecord "KTerm"))]
  | "OApplications" => Some [(SList (SRecord "OApplication")); SNat]
  | "APremise" => Some [SBytes; SBytes; SBytes; SNat]
  | "AModel" => Some [SBytes; SBytes]
  | "AUnsafe" => Some [SBytes; SNat; SNat]
  | "ARuntimeCheck" => Some [
      SBytes; SNat; SNat; SBytes;
      SBytes]
  | "ADependency" => Some [SBytes; SBytes]
  | "AEntry" => Some [
      SBytes; SBytes; SBytes; SBytes;
      SNat; SBytes; SBytes; SBool;
      (SList (SRecord "APremise")); (SList (SRecord "AModel")); (SList (SRecord "AUnsafe")); (SList (SRecord "ARuntimeCheck"));
      (SList (SRecord "ADependency"))]
  | "OImportedContract" => Some [
      SBytes; SBytes; (SList (SRecord "APremise")); (SList (SRecord "AModel"));
      (SList (SRecord "AUnsafe")); (SList (SRecord "ADependency")); (SList (SRecord "ARuntimeCheck"))]
  | "OContract" => Some [
      SBytes; SBytes; SBytes; (SOption (SRecord "OImportedContract"));
      (SList (SRecord "KType")); (SList (SRecord "KProp")); (SRecord "KProp"); (SRecord "KProp");
      (SList (SRecord "OApplications")); (SRecord "OApplications"); (SRecord "KType"); (SRecord "KTerm");
      (SRecord "KTerm"); (SRecord "KProp"); (SList (SRecord "OReturnPath")); SNat;
      (SList (SRecord "OCondition")); (SList (SRecord "Location")); (SList (SRecord "Location")); (SList SNat);
      (SList SNat); (SList SNat); (SList (SRecord "OValidation")); SNat;
      SBool; SBool; SBool; SBool;
      SBool; SBool; SBytes; (SOption SBytes);
      (SOption SBytes)]
  | "OProgram" => Some [
      (SList (SRecord "KDefinition")); (SList (SRecord "OObligation")); (SList (SRecord "OGuarded")); (SList SBytes);
      (SList (SRecord "OCharacterization")); (SList (SRecord "OGuarded")); (SList (SRecord "StringPair")); (SList (SRecord "OMemoryAssumption"));
      (SList (SRecord "OWrittenProof")); (SList (SRecord "OContract")); (SList (SRecord "ORefinement")); (SList (SRecord "OLibrary"));
      (SList (SRecord "OPathClaim")); (SList SNat); (SList (SRecord "OObservedWritten")); (SList (SRecord "OObservedAuxiliary"))]
  | "OProgramWithRecordedLaws" => Some [
      (SList (SRecord "KDefinition")); (SList (SRecord "OObligation")); (SList (SRecord "OGuarded")); (SList SBytes);
      (SList (SRecord "OCharacterization")); (SList (SRecord "OGuarded")); (SList (SRecord "StringPair")); (SList (SRecord "OMemoryAssumption"));
      (SList (SRecord "OWrittenProof")); (SList (SRecord "OContract")); (SList (SRecord "ORefinement")); (SList (SRecord "OLibrary"));
      (SList (SRecord "OPathClaim")); (SList SNat); (SList (SRecord "OObservedWritten")); (SList (SRecord "OObservedAuxiliary"));
      (SList (SRecord "ORecordedLaw"))]
  | "OVerdict" => Some [SNat; SBytes; (SList (SRecord "OPremise"))]
  | "OResult" => Some [(SRecord "OObligation"); (SRecord "OVerdict"); SBytes; SBytes]
  | "OUnsafeDependency" => Some [(SRecord "Location"); SBool]
  | "ORuntimeCheck" => Some [
      (SRecord "Location"); SBytes; SBytes; SBytes;
      SBool]
  | "OImportedDependency" => Some [
      SBytes; SBytes; SBytes; SBytes;
      SBool; (SList (SRecord "APremise")); (SList (SRecord "AModel")); (SList (SRecord "AUnsafe"));
      (SList (SRecord "ADependency")); SBool; (SList (SRecord "ARuntimeCheck"))]
  | "OLibraryDependency" => Some [SNat; SBool]
  | "OClaimUse" => Some [SNat; SBytes; (SRecord "Location")]
  | "OClaimClosure" => Some [
      SNat; SBytes; (SRecord "Location"); SBytes;
      (SList (SRecord "OPremise")); (SList (SRecord "OUnsafeDependency")); SBool; (SList (SRecord "OImportedDependency"));
      SBytes; (SList (SRecord "OLibraryDependency")); (SList (SRecord "ORuntimeCheck")); (SList (SRecord "OClaimUse"));
      SBool; (SOption SBool)]
  | "OTrustClosure" => Some [
      (SList (SRecord "OClaimClosure")); (SList (SRecord "OPremise")); (SList (SRecord "OMemoryAssumption")); (SList (SRecord "OImportedDependency"));
      (SList (SRecord "ORuntimeCheck")); (SList SBytes)]
  | "ErasureReport" => Some [
      SNat; SNat; SNat; SNat;
      SBool; SBool; SBool; SBool;
      SBool; SBool]
  | "AbiPair" => Some [
      SBytes; SBytes; SBytes; (SList SBytes);
      (SList SBytes)]
  | "Coefficient" => Some [SNat; SInt]
  | "StringPair" => Some [SBytes; SBytes]
  | "RuntimeLowering" => Some [(SRecord "ByteSpan"); SBytes]
  | "ErasurePlan" => Some [(SList (SRecord "ByteSpan")); (SList (SRecord "ByteSpan")); (SList (SRecord "RuntimeLowering"))]
  | "Compilation" => Some [
      SNat; SBytes; SBytes; (SList SBytes);
      SBytes; SBytes; SBytes; (SRecord "VModule");
      (SChoice OProgramNode_tags); (SList (SRecord "OResult")); (SList (SOption (SRecord "KProof"))); (SRecord "OTrustClosure");
      (SList (SRecord "AEntry")); (SList (SRecord "AbiPair")); (SRecord "ErasureReport"); SBytes;
      SBytes; SBytes; SBytes; SBytes; (SList SBytes); SNat; SNat; (SRecord "ErasurePlan"); (SRecord "CTranslationUnit");
      (SList (SList SBytes)); (SList (SList SBytes)); (SList (SList SBytes))]
  | _ => None end.
(* Version of the transport, independent of the kernel and formal core versions. *)
Definition wire_version : N := 5%N.
Definition snapshot_shape := SRecord "Compilation".
Definition valid_snapshot fuel d := check_shape compilation_schema fuel snapshot_shape d.
Theorem valid_snapshot_sound : forall fuel d,
  valid_snapshot fuel d = true -> shaped compilation_schema snapshot_shape d.
Proof. exact (fun fuel d => check_shape_sound compilation_schema fuel snapshot_shape d). Qed.

Module Field.
Module BoundIndex.
Definition slot : nat := 0.
Definition parameter : nat := 1.
Definition width : nat := 2.
Definition is_signed : nat := 3.
Definition boolean : nat := 4.
Definition operation : nat := 5.
Definition literal : nat := 6.
Definition operands : nat := 7.
End BoundIndex.
Module CRefinement.
Definition name : nat := 0.
Definition arguments : nat := 1.
Definition identity : nat := 2.
Definition bindings : nat := 3.
End CRefinement.
Module CEnumerator.
Definition name : nat := 0.
Definition value : nat := 1.
End CEnumerator.
Module CRepresentation.
Definition identity : nat := 0.
Definition name : nat := 1.
Definition enumerators : nat := 2.
Definition kind : nat := 3.
Definition components : nat := 4.
Definition rejection : nat := 5.
End CRepresentation.
Module CType.
Definition kind : nat := 0.
Definition width : nat := 1.
Definition is_signed : nat := 2.
Definition spelling : nat := 3.
Definition refinements : nat := 4.
Definition representation : nat := 5.
Definition projections : nat := 6.
Definition bit_width : nat := 7.
End CType.
Module CParameterRef.
Definition index : nat := 0.
Definition name : nat := 1.
End CParameterRef.
Module CIntLiteral.
Definition value : nat := 0.
End CIntLiteral.
Module CCallEffect.
Definition argument : nat := 0.
Definition version : nat := 1.
Definition declared : nat := 2.
End CCallEffect.
Module CCall.
Definition callee_usr : nat := 0.
Definition callee_name : nat := 1.
Definition arguments : nat := 2.
Definition effects : nat := 3.
Definition library : nat := 4.
Definition validation : nat := 5.
Definition default_argument : nat := 6.
Definition dispatch : nat := 7.
Definition formal_membership : nat := 8.
Definition dependent_equality : nat := 9.
End CCall.
Module CBinary.
Definition op : nat := 0.
Definition operands : nat := 1.
End CBinary.
Module CNegation.
Definition operands : nat := 0.
End CNegation.
Module CMinus.
Definition operands : nat := 0.
End CMinus.
Module CConversion.
Definition operands : nat := 0.
Definition written : nat := 1.
Definition stored : nat := 2.
Definition enumerated : nat := 3.
End CConversion.
Module CProjection.
Definition index : nat := 0.
Definition operands : nat := 1.
End CProjection.
Module CElement.
Definition operands : nat := 0.
End CElement.
Module CAggregate.
Definition operands : nat := 0.
End CAggregate.
Module CFormalEquality.
Definition operand_type : nat := 0.
Definition operands : nat := 1.
End CFormalEquality.
Module CUniversal.
Definition binders : nat := 0.
Definition body : nat := 1.
End CUniversal.
Module CExistential.
Definition binders : nat := 0.
Definition body : nat := 1.
End CExistential.
Module CImplication.
Definition operands : nat := 0.
End CImplication.
Module CConnective.
Definition kind : nat := 0.
Definition operands : nat := 1.
End CConnective.
Module CConditional.
Definition operands : nat := 0.
End CConditional.
Module CPlaceStep.
Definition kind : nat := 0.
Definition index : nat := 1.
Definition symbol : nat := 2.
End CPlaceStep.
Module CPlaceRoot.
Definition kind : nat := 0.
Definition id : nat := 1.
Definition version : nat := 2.
End CPlaceRoot.
Module CPlace.
Definition root : nat := 0.
Definition path : nat := 1.
Definition spelling : nat := 2.
End CPlace.
Module CElementBound.
Definition extent : nat := 0.
Definition operands : nat := 1.
End CElementBound.
Module CCapability.
Definition kind : nat := 0.
Definition pointer : nat := 1.
Definition extent : nat := 2.
Definition nullable : nat := 3.
Definition location : nat := 4.
End CCapability.
Module CPlaceVersion.
Definition version : nat := 0.
Definition place : nat := 1.
Definition operands : nat := 2.
Definition declared : nat := 3.
End CPlaceVersion.
Module CPlaceRef.
Definition version : nat := 0.
Definition place : nat := 1.
End CPlaceRef.
Module CLoop.
Definition loop : nat := 0.
Definition heads : nat := 1.
Definition places : nat := 2.
Definition invariants : nat := 3.
Definition measures : nat := 4.
Definition operands : nat := 5.
End CLoop.
Module CIterate.
Definition loop : nat := 0.
Definition operands : nat := 1.
End CIterate.
Module CPathContradiction.
Definition marker : nat := 0.
Definition operands : nat := 1.
End CPathContradiction.
Module CCaseSplit.
Definition marker : nat := 0.
Definition arms : nat := 1.
Definition operands : nat := 2.
End CCaseSplit.
Module CUnsafeRegion.
Definition marker : nat := 0.
Definition operands : nat := 1.
End CUnsafeRegion.
Module CCaseBinder.
Definition marker : nat := 0.
Definition arm : nat := 1.
Definition index : nat := 2.
End CCaseBinder.
Module CReturnState.
Definition operands : nat := 0.
End CReturnState.
Module CUnknownVersion.
Definition version : nat := 0.
Definition place : nat := 1.
Definition value_type : nat := 2.
Definition operands : nat := 3.
Definition confined : nat := 4.
End CUnknownVersion.
Module CExceptionalExit.
Definition operands : nat := 0.
End CExceptionalExit.
Module CThrowingSite.
Definition callee_usr : nat := 0.
Definition callee : nat := 1.
Definition construct : nat := 2.
Definition location : nat := 3.
End CThrowingSite.
Module CExceptionalEdge.
Definition sites : nat := 0.
Definition operands : nat := 1.
End CExceptionalEdge.
Module CUnsupported.
Definition reason : nat := 0.
End CUnsupported.
Module CFloating.
Definition op : nat := 0.
Definition bits : nat := 1.
Definition operands : nat := 2.
End CFloating.
Module CInitializedRead.
Definition operands : nat := 0.
Definition site : nat := 1.
End CInitializedRead.
Module CEntryValue.
Definition operands : nat := 0.
End CEntryValue.
Module CExpr.
Definition f_type : nat := 0.
Definition location : nat := 1.
Definition node : nat := 2.
End CExpr.
Module CParameter.
Definition name : nat := 0.
Definition f_type : nat := 1.
Definition passing : nat := 2.
End CParameter.
Module CTemplateArgument.
Definition kind : nat := 0.
Definition integral : nat := 1.
Definition spelling : nat := 2.
End CTemplateArgument.
Module CDiagnostic.
Definition severity : nat := 0.
Definition category : nat := 1.
Definition message : nat := 2.
Definition location : nat := 3.
End CDiagnostic.
Module COverride.
Definition usr : nat := 0.
Definition qualified_name : nat := 1.
Definition location : nat := 2.
Definition overridden : nat := 3.
End COverride.
Module CTranslationUnit.
Definition functions : nat := 0.
Definition overrides : nat := 1.
Definition diagnostics : nat := 2.
Definition has_errors : nat := 3.
Definition target : nat := 4.
Definition abi_runtime_digest : nat := 5.
End CTranslationUnit.
Module CCaseArm.
Definition label : nat := 0.
Definition binders : nat := 1.
End CCaseArm.
Module CDispatch.
Definition f_abstract : nat := 0.
Definition overridden : nat := 1.
Definition receiver : nat := 2.
Definition receiver_maps : nat := 3.
End CDispatch.
Module CExposedCall.
Definition callee_usr : nat := 0.
Definition callee : nat := 1.
Definition local : nat := 2.
Definition location : nat := 3.
Definition construct : nat := 4.
Definition try_line : nat := 5.
Definition initialized : nat := 6.
End CExposedCall.
Module CSplitSubject.
Definition marker : nat := 0.
Definition f_type : nat := 1.
End CSplitSubject.
Module CGhostError.
Definition message : nat := 0.
Definition note : nat := 1.
Definition location : nat := 2.
End CGhostError.
Module CGhostCall.
Definition callee_usr : nat := 0.
Definition callee : nat := 1.
Definition ghost : nat := 2.
Definition location : nat := 3.
End CGhostCall.
Module CFunction.
Definition usr : nat := 0.
Definition name : nat := 1.
Definition qualified_name : nat := 2.
Definition parameters : nat := 3.
Definition result : nat := 4.
Definition location : nat := 5.
Definition has_body : nat := 6.
Definition analysis_offset : nat := 7.
Definition external_linkage : nat := 8.
Definition linkage_name : nat := 9.
Definition vague_linkage : nat := 10.
Definition primary_usr : nat := 11.
Definition template_arguments : nat := 12.
Definition returned_value : nat := 13.
Definition capabilities : nat := 14.
Definition body_rejection : nat := 15.
Definition written_effect : nat := 16.
Definition hidden_state : nat := 17.
Definition member_rejection : nat := 18.
Definition dispatch : nat := 19.
Definition constructed : nat := 20.
Definition object_premises : nat := 21.
Definition destructed : nat := 22.
Definition exposed_calls : nat := 23.
Definition unsafe_throwing : nat := 24.
Definition throwing_sites : nat := 25.
Definition initialized_members : nat := 26.
Definition loop_invariants : nat := 27.
Definition path_contradictions : nat := 28.
Definition path_splits : nat := 29.
Definition unsafe_regions : nat := 30.
Definition ghost_errors : nat := 31.
Definition ghost_calls : nat := 32.
Definition library_models : nat := 33.
Definition resource_program : nat := 34.
Definition resource_refusal : nat := 35.
Definition abi_snapshot : nat := 36.
End CFunction.
Module Location.
Definition file : nat := 0.
Definition line : nat := 1.
Definition column : nat := 2.
End Location.
Module ByteSpan.
Definition offset : nat := 0.
Definition length : nat := 1.
End ByteSpan.
Module Range.
Definition begin : nat := 0.
Definition span : nat := 1.
End Range.
Module Component.
Definition name : nat := 0.
Definition declaration : nat := 1.
Definition accessible : nat := 2.
End Component.
Module LibraryCall.
Definition container : nat := 0.
Definition operation : nat := 1.
Definition projection : nat := 2.
End LibraryCall.
Module VInt.
Definition width : nat := 0.
Definition is_signed : nat := 1.
End VInt.
Module VFloat.
Definition width : nat := 0.
End VFloat.
Module VValue.
Definition projections : nat := 0.
End VValue.
Module VRefinement.
Definition name : nat := 0.
Definition arguments : nat := 1.
Definition f_identity : nat := 2.
Definition bindings : nat := 3.
End VRefinement.
Module VEnumerator.
Definition name : nat := 0.
Definition value : nat := 1.
End VEnumerator.
Module VRepresentation.
Definition f_identity : nat := 0.
Definition name : nat := 1.
Definition enumerators : nat := 2.
Definition kind : nat := 3.
Definition components : nat := 4.
Definition rejection : nat := 5.
End VRepresentation.
Module VType.
Definition node : nat := 0.
Definition refinements : nat := 1.
Definition representation : nat := 2.
End VType.
Module VPlaceRoot.
Definition kind : nat := 0.
Definition id : nat := 1.
Definition version : nat := 2.
End VPlaceRoot.
Module VPlaceStep.
Definition kind : nat := 0.
Definition index : nat := 1.
Definition symbol : nat := 2.
End VPlaceStep.
Module VPlace.
Definition root : nat := 0.
Definition path : nat := 1.
Definition spelling : nat := 2.
End VPlace.
Module VParameter.
Definition name : nat := 0.
Definition f_type : nat := 1.
Definition passing : nat := 2.
End VParameter.
Module VParameterRef.
Definition parameter : nat := 0.
Definition name : nat := 1.
End VParameterRef.
Module VIntLiteral.
Definition value : nat := 0.
End VIntLiteral.
Module VCallEffect.
Definition argument : nat := 0.
Definition version : nat := 1.
Definition declared : nat := 2.
End VCallEffect.
Module VCall.
Definition callee_usr : nat := 0.
Definition callee_name : nat := 1.
Definition arguments : nat := 2.
Definition effects : nat := 3.
Definition library : nat := 4.
Definition validation : nat := 5.
Definition dispatch : nat := 6.
Definition formal_membership : nat := 7.
Definition dependent_equality : nat := 8.
End VCall.
Module VBinary.
Definition op : nat := 0.
Definition operands : nat := 1.
Definition every_operand : nat := 2.
End VBinary.
Module VNegation.
Definition operands : nat := 0.
End VNegation.
Module VConditional.
Definition operands : nat := 0.
End VConditional.
Module VPlaceVersion.
Definition version : nat := 0.
Definition place : nat := 1.
Definition operands : nat := 2.
Definition declared : nat := 3.
End VPlaceVersion.
Module VPlaceRef.
Definition version : nat := 0.
Definition place : nat := 1.
End VPlaceRef.
Module VLoop.
Definition loop : nat := 0.
Definition heads : nat := 1.
Definition places : nat := 2.
Definition invariants : nat := 3.
Definition measures : nat := 4.
Definition operands : nat := 5.
End VLoop.
Module VIterate.
Definition loop : nat := 0.
Definition operands : nat := 1.
End VIterate.
Module VProjection.
Definition index : nat := 0.
Definition operands : nat := 1.
End VProjection.
Module VElement.
Definition operands : nat := 0.
End VElement.
Module VFormalEquality.
Definition operand_type : nat := 0.
Definition operands : nat := 1.
End VFormalEquality.
Module VUniversal.
Definition binders : nat := 0.
Definition body : nat := 1.
End VUniversal.
Module VImplication.
Definition operands : nat := 0.
End VImplication.
Module VConnective.
Definition kind : nat := 0.
Definition operands : nat := 1.
End VConnective.
Module VReturnState.
Definition operands : nat := 0.
End VReturnState.
Module VUnknownVersion.
Definition version : nat := 0.
Definition place : nat := 1.
Definition value_type : nat := 2.
Definition operands : nat := 3.
Definition confined : nat := 4.
End VUnknownVersion.
Module VElementBound.
Definition extent : nat := 0.
Definition operands : nat := 1.
End VElementBound.
Module VPathContradiction.
Definition f_proof : nat := 0.
Definition evidence : nat := 1.
Definition operands : nat := 2.
Definition omitted : nat := 3.
End VPathContradiction.
Module VCaseArm.
Definition descriptor : nat := 0.
Definition label : nat := 1.
Definition location : nat := 2.
End VCaseArm.
Module VCaseSplit.
Definition product : nat := 0.
Definition residual : nat := 1.
Definition discriminators : nat := 2.
Definition arms : nat := 3.
Definition operands : nat := 4.
End VCaseSplit.
Module VUnsafeRegion.
Definition operands : nat := 0.
End VUnsafeRegion.
Module VMinus.
Definition operands : nat := 0.
End VMinus.
Module VConversion.
Definition operands : nat := 0.
Definition written : nat := 1.
Definition stored : nat := 2.
Definition enumerated : nat := 3.
End VConversion.
Module VAggregate.
Definition operands : nat := 0.
End VAggregate.
Module VExceptionalExit.
Definition operands : nat := 0.
End VExceptionalExit.
Module VExceptionalEdge.
Definition operands : nat := 0.
End VExceptionalEdge.
Module VExistential.
Definition binders : nat := 0.
Definition body : nat := 1.
End VExistential.
Module VInitializedRead.
Definition operands : nat := 0.
Definition site : nat := 1.
End VInitializedRead.
Module VEntryValue.
Definition operands : nat := 0.
End VEntryValue.
Module VFloating.
Definition op : nat := 0.
Definition bits : nat := 1.
Definition operands : nat := 2.
End VFloating.
Module VExpr.
Definition id_value : nat := 0.
Definition f_type : nat := 1.
Definition provenance_range : nat := 2.
Definition node : nat := 3.
End VExpr.
Module VCapability.
Definition kind : nat := 0.
Definition origin : nat := 1.
Definition place : nat := 2.
Definition extent : nat := 3.
Definition nullable : nat := 4.
Definition location : nat := 5.
Definition trusted_law : nat := 6.
End VCapability.
Module VContract.
Definition preconditions : nat := 0.
Definition capabilities : nat := 1.
Definition postcondition : nat := 2.
Definition range : nat := 3.
Definition measures : nat := 4.
Definition measure_range : nat := 5.
End VContract.
Module VDispatch.
Definition f_abstract : nat := 0.
Definition overridden : nat := 1.
Definition receiver : nat := 2.
Definition receiver_maps : nat := 3.
End VDispatch.
Module VFunction.
Definition id_value : nat := 0.
Definition symbol_usr : nat := 1.
Definition qualified_name : nat := 2.
Definition parameters : nat := 3.
Definition result : nat := 4.
Definition purity : nat := 5.
Definition contract : nat := 6.
Definition redeclared_contracts : nat := 7.
Definition returned_value : nat := 8.
Definition f_definition : nat := 9.
Definition dispatch : nat := 10.
Definition constructed : nat := 11.
Definition object_premises : nat := 12.
Definition defined_elsewhere : nat := 13.
Definition external_linkage : nat := 14.
Definition linkage_name : nat := 15.
Definition library_models : nat := 16.
Definition range : nat := 17.
End VFunction.
Module VLaw.
Definition id_value : nat := 0.
Definition name : nat := 1.
Definition parameters : nat := 2.
Definition proposition : nat := 3.
Definition premise : nat := 4.
Definition range : nat := 5.
Definition proposition_range : nat := 6.
Definition premise_range : nat := 7.
Definition trusted : nat := 8.
Definition dependent_parameters : nat := 9.
End VLaw.
Module VMemoryAssumption.
Definition name : nat := 0.
Definition parameters : nat := 1.
Definition premise : nat := 2.
Definition capabilities : nat := 3.
Definition range : nat := 4.
Definition dependent_parameters : nat := 5.
End VMemoryAssumption.
Module VProofRef.
Definition proof_value : nat := 0.
End VProofRef.
Module VHypothesisRef.
Definition assumption : nat := 0.
End VHypothesisRef.
Module VTrustedLawRef.
Definition law_value : nat := 0.
End VTrustedLawRef.
Module VLawRef.
Definition law_value : nat := 0.
End VLawRef.
Module VReference.
Definition node : nat := 0.
Definition name : nat := 1.
End VReference.
Module VExactStep.
Definition evidence : nat := 0.
Definition arguments : nat := 1.
End VExactStep.
Module VApplyStep.
Definition evidence : nat := 0.
Definition arguments : nat := 1.
End VApplyStep.
Module VAssumeStep.
Definition name : nat := 0.
Definition proposition : nat := 1.
End VAssumeStep.
Module VRewriteStep.
Definition evidence : nat := 0.
Definition arguments : nat := 1.
End VRewriteStep.
Module VContradictionStep.
Definition evidence : nat := 0.
Definition arguments : nat := 1.
End VContradictionStep.
Module VProofCaseArm.
Definition descriptor : nat := 0.
Definition label : nat := 1.
Definition omitted : nat := 2.
Definition steps : nat := 3.
Definition location : nat := 4.
End VProofCaseArm.
Module VCasesStep.
Definition subject : nat := 0.
Definition arms : nat := 1.
End VCasesStep.
Module VProductStep.
Definition subject : nat := 0.
Definition steps : nat := 1.
End VProductStep.
Module VInductionStep.
Definition level : nat := 0.
Definition subject : nat := 1.
Definition f_type : nat := 2.
Definition automatic : nat := 3.
Definition zero : nat := 4.
Definition successor : nat := 5.
Definition zero_location : nat := 6.
Definition successor_location : nat := 7.
End VInductionStep.
Module VLetStep.
Definition name : nat := 0.
Definition proposition : nat := 1.
Definition evidence : nat := 2.
Definition arguments : nat := 3.
Definition body : nat := 4.
End VLetStep.
Module VProofStep.
Definition node : nat := 0.
Definition location : nat := 1.
End VProofStep.
Module VProof.
Definition id_value : nat := 0.
Definition name : nat := 1.
Definition law : nat := 2.
Definition parameters : nat := 3.
Definition proposition : nat := 4.
Definition steps : nat := 5.
Definition range : nat := 6.
Definition dependent_parameters : nat := 7.
End VProof.
Module VRefinementDecl.
Definition name : nat := 0.
Definition base : nat := 1.
Definition indices : nat := 2.
Definition predicate : nat := 3.
Definition range : nat := 4.
Definition predicate_range : nat := 5.
Definition f_identity : nat := 6.
End VRefinementDecl.
Module VModule.
Definition functions : nat := 0.
Definition laws : nat := 1.
Definition memory_assumptions : nat := 2.
Definition proofs : nat := 3.
Definition refinements : nat := 4.
End VModule.
Module KIntType.
Definition width : nat := 0.
Definition signedness : nat := 1.
End KIntType.
Module KValueType.
Definition f_identity : nat := 0.
Definition projections : nat := 1.
End KValueType.
Module KIndexedType.
Definition element : nat := 0.
Definition extent : nat := 1.
End KIndexedType.
Module KFloatType.
Definition format : nat := 0.
End KFloatType.
Module KType.
Definition node : nat := 0.
End KType.
Module KVar.
Definition index_value : nat := 0.
End KVar.
Module KLiteral.
Definition f_type : nat := 0.
Definition value : nat := 1.
End KLiteral.
Module KCall.
Definition callee_value : nat := 0.
Definition arguments : nat := 1.
End KCall.
Module KPrim.
Definition op : nat := 0.
Definition f_type : nat := 1.
Definition arguments : nat := 2.
End KPrim.
Module KProjection.
Definition domain : nat := 0.
Definition index : nat := 1.
Definition arguments : nat := 2.
End KProjection.
Module KElement.
Definition domain : nat := 0.
Definition arguments : nat := 1.
End KElement.
Module KFloatLiteral.
Definition format : nat := 0.
Definition bits : nat := 1.
End KFloatLiteral.
Module KFloatPrim.
Definition op : nat := 0.
Definition f_type : nat := 1.
Definition arguments : nat := 2.
End KFloatPrim.
Module KTerm.
Definition node : nat := 0.
End KTerm.
Module KEq.
Definition f_type : nat := 0.
Definition lhs : nat := 1.
Definition rhs : nat := 2.
End KEq.
Module KForall.
Definition binder : nat := 0.
Definition body : nat := 1.
End KForall.
Module KImplies.
Definition premise : nat := 0.
Definition conclusion : nat := 1.
End KImplies.
Module KAnd.
Definition left : nat := 0.
Definition right : nat := 1.
End KAnd.
Module KOr.
Definition left : nat := 0.
Definition right : nat := 1.
End KOr.
Module KExists.
Definition binder : nat := 0.
Definition body : nat := 1.
End KExists.
Module KProp.
Definition node : nat := 0.
End KProp.
Module KFarkas.
Definition multipliers : nat := 0.
End KFarkas.
Module KSplit.
Definition terms : nat := 0.
Definition constant : nat := 1.
Definition at_most_zero : nat := 2.
Definition at_least_one : nat := 3.
End KSplit.
Module KDisjunctionCases.
Definition disjunction : nat := 0.
Definition first : nat := 1.
Definition second : nat := 2.
End KDisjunctionCases.
Module KCertificate.
Definition node : nat := 0.
End KCertificate.
Module KAllI.
Definition binder : nat := 0.
Definition body : nat := 1.
End KAllI.
Module KAllE.
Definition quantified : nat := 0.
Definition evidence : nat := 1.
Definition argument : nat := 2.
End KAllE.
Module KHyp.
Definition index_value : nat := 0.
End KHyp.
Module KImpI.
Definition premise : nat := 0.
Definition body : nat := 1.
End KImpI.
Module KImpE.
Definition implication : nat := 0.
Definition evidence : nat := 1.
Definition premise : nat := 2.
End KImpE.
Module KEqE.
Definition f_type : nat := 0.
Definition lhs : nat := 1.
Definition rhs : nat := 2.
Definition motive : nat := 3.
Definition equality : nat := 4.
Definition evidence : nat := 5.
End KEqE.
Module KCondE.
Definition f_type : nat := 0.
Definition condition : nat := 1.
Definition when_true : nat := 2.
Definition when_false : nat := 3.
Definition motive : nat := 4.
Definition true_case : nat := 5.
Definition false_case : nat := 6.
End KCondE.
Module KArithmeticFact.
Definition proposition : nat := 0.
Definition evidence : nat := 1.
End KArithmeticFact.
Module KLinear.
Definition facts : nat := 0.
Definition certificate : nat := 1.
End KLinear.
Module KAndI.
Definition left : nat := 0.
Definition right : nat := 1.
End KAndI.
Module KAndE.
Definition conjunction : nat := 0.
Definition evidence : nat := 1.
Definition right : nat := 2.
End KAndE.
Module KOrI.
Definition evidence : nat := 0.
Definition right : nat := 1.
End KOrI.
Module KOrE.
Definition disjunction : nat := 0.
Definition evidence : nat := 1.
Definition left_case : nat := 2.
Definition right_case : nat := 3.
End KOrE.
Module KFalseE.
Definition evidence : nat := 0.
End KFalseE.
Module KInd.
Definition binder : nat := 0.
Definition base : nat := 1.
Definition step : nat := 2.
End KInd.
Module KExI.
Definition binder : nat := 0.
Definition witness : nat := 1.
Definition body : nat := 2.
Definition evidence : nat := 3.
End KExI.
Module KExE.
Definition existential : nat := 0.
Definition evidence : nat := 1.
Definition consequence : nat := 2.
End KExE.
Module KFloatFact.
Definition row : nat := 0.
Definition types : nat := 1.
End KFloatFact.
Module KIntFact.
Definition row : nat := 0.
Definition types : nat := 1.
End KIntFact.
Module KProof.
Definition node : nat := 0.
End KProof.
Module KDefinition.
Definition id_value : nat := 0.
Definition name : nat := 1.
Definition parameters : nat := 2.
Definition result : nat := 3.
Definition body : nat := 4.
End KDefinition.
Module OPremise.
Definition law_value : nat := 0.
Definition name : nat := 1.
Definition identity_digest : nat := 2.
Definition location : nat := 3.
Definition proposition : nat := 4.
Definition direct : nat := 5.
End OPremise.
Module OProofUse.
Definition name : nat := 0.
Definition location : nat := 1.
End OProofUse.
Module OLawUse.
Definition name : nat := 0.
Definition location : nat := 1.
End OLawUse.
Module ORecordedLaw.
Definition law_value : nat := 0.
Definition source : nat := 1.
Definition assumptions : nat := 2.
Definition term : nat := 3.
End ORecordedLaw.
Module OObligation.
Definition id_digest : nat := 0.
Definition origin : nat := 1.
Definition subject : nat := 2.
Definition law : nat := 3.
Definition f_proof : nat := 4.
Definition trusted : nat := 5.
Definition goal : nat := 6.
Definition range : nat := 7.
Definition evidence : nat := 8.
Definition assumptions : nat := 9.
Definition uses : nat := 10.
Definition refusal : nat := 11.
Definition explanation : nat := 12.
Definition binder_names : nat := 13.
End OObligation.
Module OPathClaim.
Definition obligation : nat := 0.
Definition f_proof : nat := 1.
Definition evidence : nat := 2.
Definition arguments : nat := 3.
Definition argument_types : nat := 4.
Definition location : nat := 5.
End OPathClaim.
Module OWrittenProof.
Definition id_value : nat := 0.
Definition name : nat := 1.
Definition law : nat := 2.
Definition goal : nat := 3.
Definition closes_law : nat := 4.
Definition assumptions : nat := 5.
Definition uses : nat := 6.
Definition term : nat := 7.
Definition range : nat := 8.
End OWrittenProof.
Module ORefinement.
Definition name : nat := 0.
Definition parameters : nat := 1.
Definition predicate : nat := 2.
Definition f_identity : nat := 3.
Definition statement : nat := 4.
Definition unvalidatable : nat := 5.
Definition index_requirements : nat := 6.
Definition verification_carrier : nat := 7.
End ORefinement.
Module OMemoryAssumption.
Definition name : nat := 0.
Definition identity_digest : nat := 1.
Definition location : nat := 2.
Definition statement : nat := 3.
End OMemoryAssumption.
Module OGuarded.
Definition function : nat := 0.
Definition name : nat := 1.
Definition definition_value : nat := 2.
Definition parameters : nat := 3.
Definition precondition : nat := 4.
Definition statement : nat := 5.
Definition characterized : nat := 6.
End OGuarded.
Module OCharacterization.
Definition function : nat := 0.
Definition contract : nat := 1.
End OCharacterization.
Module OObservedWritten.
Definition definitions : nat := 0.
Definition f_proof : nat := 1.
Definition accepted : nat := 2.
End OObservedWritten.
Module OObservedAuxiliary.
Definition definitions : nat := 0.
Definition origin : nat := 1.
Definition goal : nat := 2.
Definition f_proof : nat := 3.
Definition location : nat := 4.
Definition accepted : nat := 5.
End OObservedAuxiliary.
Module OValidation.
Definition refinement : nat := 0.
Definition predicate : nat := 1.
Definition location : nat := 2.
End OValidation.
Module OCallPrecondition.
Definition obligation : nat := 0.
Definition reasoning_goal : nat := 1.
End OCallPrecondition.
Module OCall.
Definition callee_value : nat := 0.
Definition callee_name : nat := 1.
Definition arguments : nat := 2.
Definition value : nat := 3.
Definition result : nat := 4.
Definition postcondition : nat := 5.
Definition preconditions : nat := 6.
Definition conditions : nat := 7.
End OCall.
Module OPathCondition.
Definition actual : nat := 0.
Definition f_abstract : nat := 1.
Definition calls : nat := 2.
End OPathCondition.
Module OReturnPath.
Definition conditions : nat := 0.
Definition calls : nat := 1.
Definition returned_value : nat := 2.
Definition obligation : nat := 3.
Definition reasoning_goal : nat := 4.
End OReturnPath.
Module OCondition.
Definition obligation : nat := 0.
Definition callees : nat := 1.
End OCondition.
Module OLibrary.
Definition symbol : nat := 0.
Definition name : nat := 1.
Definition library : nat := 2.
Definition parameters : nat := 3.
Definition result : nat := 4.
Definition preconditions : nat := 5.
Definition postcondition : nat := 6.
End OLibrary.
Module OApplication.
Definition callee : nat := 0.
Definition result : nat := 1.
Definition arguments : nat := 2.
End OApplication.
Module OApplications.
Definition applied : nat := 0.
Definition premises : nat := 1.
End OApplications.
Module APremise.
Definition f_identity : nat := 0.
Definition name : nat := 1.
Definition file : nat := 2.
Definition line : nat := 3.
End APremise.
Module AModel.
Definition f_identity : nat := 0.
Definition name : nat := 1.
End AModel.
Module AUnsafe.
Definition file : nat := 0.
Definition line : nat := 1.
Definition column : nat := 2.
End AUnsafe.
Module ARuntimeCheck.
Definition file : nat := 0.
Definition line : nat := 1.
Definition column : nat := 2.
Definition refinement : nat := 3.
Definition predicate : nat := 4.
End ARuntimeCheck.
Module ADependency.
Definition symbol : nat := 0.
Definition entry : nat := 1.
End ADependency.
Module AEntry.
Definition symbol : nat := 0.
Definition name : nat := 1.
Definition statement : nat := 2.
Definition contract : nat := 3.
Definition correctness : nat := 4.
Definition linkage : nat := 5.
Definition object : nat := 6.
Definition exported : nat := 7.
Definition premises : nat := 8.
Definition models : nat := 9.
Definition unsafe : nat := 10.
Definition runtime : nat := 11.
Definition depends : nat := 12.
End AEntry.
Module OImportedContract.
Definition origin : nat := 0.
Definition entry : nat := 1.
Definition premises : nat := 2.
Definition models : nat := 3.
Definition unsafe : nat := 4.
Definition depends : nat := 5.
Definition runtime : nat := 6.
End OImportedContract.
Module OContract.
Definition name : nat := 0.
Definition symbol : nat := 1.
Definition description : nat := 2.
Definition imported : nat := 3.
Definition parameters : nat := 4.
Definition preconditions : nat := 5.
Definition postcondition : nat := 6.
Definition owed_at_return : nat := 7.
Definition precondition_applications : nat := 8.
Definition postcondition_applications : nat := 9.
Definition result : nat := 10.
Definition returned_value : nat := 11.
Definition named_value : nat := 12.
Definition theorem : nat := 13.
Definition paths : nat := 14.
Definition obligation : nat := 15.
Definition conditions : nat := 16.
Definition unsafe_regions : nat := 17.
Definition unmeasured_loops : nat := 18.
Definition partial_callees : nat := 19.
Definition recursion : nat := 20.
Definition library_models : nat := 21.
Definition validations : nat := 22.
Definition function_value : nat := 23.
Definition entry_values : nat := 24.
Definition floating : nat := 25.
Definition partial : nat := 26.
Definition total : nat := 27.
Definition f_abstract : nat := 28.
Definition returns : nat := 29.
Definition f_identity : nat := 30.
Definition statement : nat := 31.
Definition interface_statement : nat := 32.
End OContract.
Module OProgram.
Definition context_definitions : nat := 0.
Definition obligations : nat := 1.
Definition guarded : nat := 2.
Definition shaped : nat := 3.
Definition characterized : nat := 4.
Definition characterized_preconditions : nat := 5.
Definition uncharacterized : nat := 6.
Definition memory_assumptions : nat := 7.
Definition proofs : nat := 8.
Definition contracts : nat := 9.
Definition refinements : nat := 10.
Definition library : nat := 11.
Definition path_claims : nat := 12.
Definition refused_proofs : nat := 13.
Definition replay_written_checks : nat := 14.
Definition replay_auxiliary_checks : nat := 15.
End OProgram.
Module OProgramWithRecordedLaws.
Definition context_definitions : nat := 0.
Definition obligations : nat := 1.
Definition guarded : nat := 2.
Definition shaped : nat := 3.
Definition characterized : nat := 4.
Definition characterized_preconditions : nat := 5.
Definition uncharacterized : nat := 6.
Definition memory_assumptions : nat := 7.
Definition proofs : nat := 8.
Definition contracts : nat := 9.
Definition refinements : nat := 10.
Definition library : nat := 11.
Definition path_claims : nat := 12.
Definition refused_proofs : nat := 13.
Definition replay_written_checks : nat := 14.
Definition replay_auxiliary_checks : nat := 15.
Definition recorded_laws : nat := 16.
End OProgramWithRecordedLaws.
Module OVerdict.
Definition status : nat := 0.
Definition reason : nat := 1.
Definition premises : nat := 2.
End OVerdict.
Module OResult.
Definition obligation : nat := 0.
Definition verdict : nat := 1.
Definition strategy : nat := 2.
Definition counterexample : nat := 3.
End OResult.
Module OUnsafeDependency.
Definition location : nat := 0.
Definition direct : nat := 1.
End OUnsafeDependency.
Module ORuntimeCheck.
Definition location : nat := 0.
Definition refinement : nat := 1.
Definition predicate : nat := 2.
Definition function : nat := 3.
Definition direct : nat := 4.
End ORuntimeCheck.
Module OImportedDependency.
Definition name : nat := 0.
Definition symbol : nat := 1.
Definition origin : nat := 2.
Definition entry : nat := 3.
Definition total : nat := 4.
Definition premises : nat := 5.
Definition models : nat := 6.
Definition unsafe : nat := 7.
Definition depends : nat := 8.
Definition direct : nat := 9.
Definition runtime : nat := 10.
End OImportedDependency.
Module OLibraryDependency.
Definition model : nat := 0.
Definition direct : nat := 1.
End OLibraryDependency.
Module OClaimUse.
Definition kind : nat := 0.
Definition name : nat := 1.
Definition location : nat := 2.
End OClaimUse.
Module OClaimClosure.
Definition kind : nat := 0.
Definition subject : nat := 1.
Definition location : nat := 2.
Definition identity_digest : nat := 3.
Definition premises : nat := 4.
Definition unsafe : nat := 5.
Definition total : nat := 6.
Definition imported : nat := 7.
Definition symbol : nat := 8.
Definition library : nat := 9.
Definition runtime : nat := 10.
Definition uses : nat := 11.
Definition vacuous : nat := 12.
Definition floating_environment : nat := 13.
End OClaimClosure.
Module OTrustClosure.
Definition claims : nat := 0.
Definition assumptions : nat := 1.
Definition memory_assumptions : nat := 2.
Definition imports : nat := 3.
Definition runtime_sites : nat := 4.
Definition faults : nat := 5.
End OTrustClosure.
Module ErasureReport.
Definition erased_spans : nat := 0.
Definition erased_bytes : nat := 1.
Definition lowered_spans : nat := 2.
Definition lowered_bytes : nat := 3.
Definition only_deletions : nat := 4.
Definition spans_erased : nat := 5.
Definition directives_kept : nat := 6.
Definition lines_preserved : nat := 7.
Definition columns_preserved : nat := 8.
Definition lowerings_canonical : nat := 9.
End ErasureReport.
Module AbiPair.
Definition symbol : nat := 0.
Definition analysis_linkage : nat := 1.
Definition runtime_linkage : nat := 2.
Definition analysis : nat := 3.
Definition runtime : nat := 4.
End AbiPair.
Module Coefficient.
Definition first : nat := 0.
Definition second : nat := 1.
End Coefficient.
Module StringPair.
Definition first : nat := 0.
Definition second : nat := 1.
End StringPair.
Module Compilation.
Definition version : nat := 0.
Definition source_path : nat := 1.
Definition target : nat := 2.
Definition arguments : nat := 3.
Definition source : nat := 4.
Definition analysis : nat := 5.
Definition runtime : nat := 6.
Definition f_module : nat := 7.
Definition program : nat := 8.
Definition results : nat := 9.
Definition accepted : nat := 10.
Definition closure : nat := 11.
Definition exports : nat := 12.
Definition abi : nat := 13.
Definition erasure : nat := 14.
Definition inventory : nat := 15.
Definition evidence : nat := 16.
Definition kernel_version : nat := 17.
Definition formal_version : nat := 18.
Definition clang : nat := 19.
Definition analysis_arguments : nat := 20.
Definition language : nat := 21.
Definition profile : nat := 22.
Definition erasure_plan : nat := 23.
Definition resolved_ast : nat := 24.
Definition contract_probes : nat := 25.
Definition law_probes : nat := 26.
Definition proof_probes : nat := 27.
End Compilation.
End Field.

(* The writer selects the long form exactly when it has recorded evidence.
   Keep the common fields and the evidence together when opening it. *)
Definition program_parts (d : datum) : option (datum * list datum) :=
  match d with
  | DRecord "OProgram" fs =>
      if Nat.eqb (List.length fs) Field.OProgramWithRecordedLaws.recorded_laws
      then Some (d, []) else None
  | DRecord "OProgramWithRecordedLaws" fs =>
      let n := Field.OProgramWithRecordedLaws.recorded_laws in
      match skipn n fs with
      | [DList (r :: rs)] => Some (DRecord "OProgram" (firstn n fs), r :: rs)
      | _ => None
      end
  | _ => None
  end.

Definition program_list (i : nat) (d : datum) : option (list datum) :=
  match program_parts d with
  | Some (common, _) =>
      match field "OProgram" i common with Some x => sequence x | None => None end
  | None => None
  end.
End CompilationSnapshotSchema.

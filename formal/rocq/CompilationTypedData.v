(* Typed structural observations. Each constructor names one production
   record and carries its exact fields. These types are transport objects,
   not a second proof calculus or authority. *)
From Stdlib Require Import List String Bool Arith NArith ZArith.
From CppL Require Import RefinementWire RefinementWireEquality.
Import ListNotations RefinementWire.
Local Open Scope string_scope.
Module CompilationTypedData.
Inductive data_BoundIndex : Type :=
| make_BoundIndex : N -> N -> N -> bool -> bool -> N -> Z -> list data_BoundIndex -> data_BoundIndex.

Inductive data_CRefinement : Type :=
| make_CRefinement : string -> (list Z) -> string -> list data_BoundIndex -> data_CRefinement
.

Inductive data_CEnumerator : Type :=
| make_CEnumerator : string -> Z -> data_CEnumerator
.

Inductive data_Location : Type :=
| make_Location : string -> N -> N -> data_Location
.

Inductive data_Component : Type :=
| make_Component : string -> data_Location -> bool -> data_Component
.

Inductive data_CRepresentation : Type :=
| make_CRepresentation : string -> string -> (list data_CEnumerator) -> N -> (list data_Component) -> string -> data_CRepresentation
.

Inductive data_CType : Type :=
| make_CType : N -> N -> bool -> string -> (list data_CRefinement) -> data_CRepresentation -> (list data_CType) -> N -> data_CType
.

Inductive data_CParameterRef : Type :=
| make_CParameterRef : N -> string -> data_CParameterRef
.

Inductive data_CIntLiteral : Type :=
| make_CIntLiteral : Z -> data_CIntLiteral
.

Inductive data_CCallEffect : Type :=
| make_CCallEffect : N -> N -> data_CType -> data_CCallEffect
.

Inductive data_CCaseBinder : Type :=
| make_CCaseBinder : string -> N -> N -> data_CCaseBinder
.

Inductive data_CCaseArm : Type :=
| make_CCaseArm : (option N) -> N -> data_CCaseArm
.

Inductive data_CThrowingSite : Type :=
| make_CThrowingSite : string -> string -> string -> data_Location -> data_CThrowingSite
.

Inductive data_CPlaceRoot : Type :=
| make_CPlaceRoot : N -> N -> N -> data_CPlaceRoot
.

Inductive data_CPlaceStep : Type :=
| make_CPlaceStep : N -> N -> N -> data_CPlaceStep
.

Inductive data_CPlace : Type :=
| make_CPlace : data_CPlaceRoot -> (list data_CPlaceStep) -> string -> data_CPlace
.

Inductive data_CPlaceRef : Type :=
| make_CPlaceRef : N -> data_CPlace -> data_CPlaceRef
.

Inductive data_CUnsupported : Type :=
| make_CUnsupported : string -> data_CUnsupported
.

Inductive data_LibraryCall : Type :=
| make_LibraryCall : N -> N -> N -> data_LibraryCall
.

Inductive data_CAggregate : Type :=
| make_CAggregate : (list data_CExpr) -> data_CAggregate
with data_CBinary : Type :=
| make_CBinary : N -> (list data_CExpr) -> data_CBinary
with data_CCall : Type :=
| make_CCall : string -> string -> (list data_CExpr) -> (list data_CCallEffect) -> (option data_LibraryCall) -> (option string) -> string -> (list string) -> (option string) -> bool -> data_CCall
with data_CCaseSplit : Type :=
| make_CCaseSplit : string -> (list data_CCaseArm) -> (list data_CExpr) -> data_CCaseSplit
with data_CConditional : Type :=
| make_CConditional : (list data_CExpr) -> data_CConditional
with data_CConnective : Type :=
| make_CConnective : N -> (list data_CExpr) -> data_CConnective
with data_CConversion : Type :=
| make_CConversion : (list data_CExpr) -> bool -> bool -> bool -> data_CConversion
with data_CElement : Type :=
| make_CElement : (list data_CExpr) -> data_CElement
with data_CElementBound : Type :=
| make_CElementBound : (list data_CExpr) -> (list data_CExpr) -> data_CElementBound
with data_CEntryValue : Type :=
| make_CEntryValue : (list data_CExpr) -> data_CEntryValue
with data_CExceptionalEdge : Type :=
| make_CExceptionalEdge : (list data_CThrowingSite) -> (list data_CExpr) -> data_CExceptionalEdge
with data_CExceptionalExit : Type :=
| make_CExceptionalExit : (list data_CExpr) -> data_CExceptionalExit
with data_CExistential : Type :=
| make_CExistential : (list data_CType) -> (list data_CExpr) -> data_CExistential
with data_CExpr : Type :=
| make_CExpr : data_CType -> data_Location -> data_CExprNode -> data_CExpr
with data_CExprNode : Type :=
| choose_CParameterRef : data_CParameterRef -> data_CExprNode
| choose_CIntLiteral : data_CIntLiteral -> data_CExprNode
| choose_CCall : data_CCall -> data_CExprNode
| choose_CBinary : data_CBinary -> data_CExprNode
| choose_CNegation : data_CNegation -> data_CExprNode
| choose_CConditional : data_CConditional -> data_CExprNode
| choose_CPlaceVersion : data_CPlaceVersion -> data_CExprNode
| choose_CPlaceRef : data_CPlaceRef -> data_CExprNode
| choose_CLoop : data_CLoop -> data_CExprNode
| choose_CIterate : data_CIterate -> data_CExprNode
| choose_CProjection : data_CProjection -> data_CExprNode
| choose_CElement : data_CElement -> data_CExprNode
| choose_CFormalEquality : data_CFormalEquality -> data_CExprNode
| choose_CUniversal : data_CUniversal -> data_CExprNode
| choose_CImplication : data_CImplication -> data_CExprNode
| choose_CConnective : data_CConnective -> data_CExprNode
| choose_CReturnState : data_CReturnState -> data_CExprNode
| choose_CUnknownVersion : data_CUnknownVersion -> data_CExprNode
| choose_CElementBound : data_CElementBound -> data_CExprNode
| choose_CPathContradiction : data_CPathContradiction -> data_CExprNode
| choose_CCaseSplit : data_CCaseSplit -> data_CExprNode
| choose_CCaseBinder : data_CCaseBinder -> data_CExprNode
| choose_CUnsafeRegion : data_CUnsafeRegion -> data_CExprNode
| choose_CMinus : data_CMinus -> data_CExprNode
| choose_CConversion : data_CConversion -> data_CExprNode
| choose_CAggregate : data_CAggregate -> data_CExprNode
| choose_CExceptionalExit : data_CExceptionalExit -> data_CExprNode
| choose_CExceptionalEdge : data_CExceptionalEdge -> data_CExprNode
| choose_CUnsupported : data_CUnsupported -> data_CExprNode
| choose_CExistential : data_CExistential -> data_CExprNode
| choose_CInitializedRead : data_CInitializedRead -> data_CExprNode
| choose_CEntryValue : data_CEntryValue -> data_CExprNode
| choose_CFloating : data_CFloating -> data_CExprNode
with data_CFloating : Type :=
| make_CFloating : N -> N -> (list data_CExpr) -> data_CFloating
with data_CFormalEquality : Type :=
| make_CFormalEquality : data_CType -> (list data_CExpr) -> data_CFormalEquality
with data_CImplication : Type :=
| make_CImplication : (list data_CExpr) -> data_CImplication
with data_CInitializedRead : Type :=
| make_CInitializedRead : (list data_CExpr) -> N -> data_CInitializedRead
with data_CIterate : Type :=
| make_CIterate : N -> (list data_CExpr) -> data_CIterate
with data_CLoop : Type :=
| make_CLoop : N -> (list N) -> (list data_CPlace) -> N -> N -> (list data_CExpr) -> data_CLoop
with data_CMinus : Type :=
| make_CMinus : (list data_CExpr) -> data_CMinus
with data_CNegation : Type :=
| make_CNegation : (list data_CExpr) -> data_CNegation
with data_CPathContradiction : Type :=
| make_CPathContradiction : string -> (list data_CExpr) -> data_CPathContradiction
with data_CPlaceVersion : Type :=
| make_CPlaceVersion : N -> data_CPlace -> (list data_CExpr) -> data_CType -> data_CPlaceVersion
with data_CProjection : Type :=
| make_CProjection : N -> (list data_CExpr) -> data_CProjection
with data_CReturnState : Type :=
| make_CReturnState : (list data_CExpr) -> data_CReturnState
with data_CUniversal : Type :=
| make_CUniversal : (list data_CType) -> (list data_CExpr) -> data_CUniversal
with data_CUnknownVersion : Type :=
| make_CUnknownVersion : N -> data_CPlace -> data_CType -> (list data_CExpr) -> bool -> data_CUnknownVersion
with data_CUnsafeRegion : Type :=
| make_CUnsafeRegion : string -> (list data_CExpr) -> data_CUnsafeRegion
.

Inductive data_CCapability : Type :=
| make_CCapability : N -> data_CPlace -> (list data_CExpr) -> bool -> data_Location -> data_CCapability
.

Inductive data_CParameter : Type :=
| make_CParameter : string -> data_CType -> N -> data_CParameter
.

Inductive data_CTemplateArgument : Type :=
| make_CTemplateArgument : N -> Z -> string -> data_CTemplateArgument
.

Inductive data_CDiagnostic : Type :=
| make_CDiagnostic : N -> N -> string -> data_Location -> data_CDiagnostic
.

Inductive data_COverride : Type :=
| make_COverride : string -> string -> data_Location -> (list string) -> data_COverride
.

Inductive data_CDispatch : Type :=
| make_CDispatch : bool -> (list string) -> N -> (list (option (list N))) -> data_CDispatch
.

Inductive data_CExposedCall : Type :=
| make_CExposedCall : string -> string -> string -> data_Location -> string -> N -> string -> data_CExposedCall
.

Inductive data_CGhostCall : Type :=
| make_CGhostCall : string -> string -> string -> data_Location -> data_CGhostCall
.

Inductive data_CGhostError : Type :=
| make_CGhostError : string -> string -> data_Location -> data_CGhostError
.

Inductive data_CSplitSubject : Type :=
| make_CSplitSubject : string -> data_CType -> data_CSplitSubject
.

Inductive data_CFunction : Type :=
| make_CFunction : string -> string -> string -> (list data_CParameter) -> data_CType -> data_Location -> bool -> N -> bool -> string -> bool -> string -> (list data_CTemplateArgument) -> (option data_CExpr) -> (list data_CCapability) -> (option string) -> (option string) -> (option string) -> (option string) -> (option data_CDispatch) -> (option N) -> (list data_CExpr) -> (option N) -> (list data_CExposedCall) -> (list data_CExposedCall) -> (list data_CExposedCall) -> (list bool) -> (list string) -> (list string) -> (list data_CSplitSubject) -> (list string) -> (list data_CGhostError) -> (list data_CGhostCall) -> (list N) -> bool -> bool -> (option (list string)) -> data_CFunction
.

Inductive data_CTranslationUnit : Type :=
| make_CTranslationUnit : (list data_CFunction) -> (list data_COverride) -> (list data_CDiagnostic) -> bool -> string -> string -> data_CTranslationUnit
.

Inductive data_ByteSpan : Type :=
| make_ByteSpan : N -> N -> data_ByteSpan
.

Inductive data_Range : Type :=
| make_Range : data_Location -> data_ByteSpan -> data_Range
.

Inductive data_VInt : Type :=
| make_VInt : N -> bool -> data_VInt
.

Inductive data_VBool : Type :=
| make_VBool : data_VBool
.

Inductive data_VProp : Type :=
| make_VProp : data_VProp
.

Inductive data_VVoid : Type :=
| make_VVoid : data_VVoid
.

Inductive data_VFloat : Type :=
| make_VFloat : N -> data_VFloat
.

Inductive data_VRefinement : Type :=
| make_VRefinement : string -> (list Z) -> string -> list data_BoundIndex -> data_VRefinement
.

Inductive data_VEnumerator : Type :=
| make_VEnumerator : string -> Z -> data_VEnumerator
.

Inductive data_VRepresentation : Type :=
| make_VRepresentation : string -> string -> (list data_VEnumerator) -> N -> (list data_Component) -> string -> data_VRepresentation
.

Inductive data_VType : Type :=
| make_VType : data_VTypeNode -> (list data_VRefinement) -> data_VRepresentation -> data_VType
with data_VTypeNode : Type :=
| choose_VInt : data_VInt -> data_VTypeNode
| choose_VBool : data_VBool -> data_VTypeNode
| choose_VProp : data_VProp -> data_VTypeNode
| choose_VVoid : data_VVoid -> data_VTypeNode
| choose_VFloat : data_VFloat -> data_VTypeNode
| choose_VValue : data_VValue -> data_VTypeNode
with data_VValue : Type :=
| make_VValue : (list data_VType) -> data_VValue
.

Inductive data_VPlaceRoot : Type :=
| make_VPlaceRoot : N -> N -> N -> data_VPlaceRoot
.

Inductive data_VPlaceStep : Type :=
| make_VPlaceStep : N -> N -> N -> data_VPlaceStep
.

Inductive data_VPlace : Type :=
| make_VPlace : data_VPlaceRoot -> (list data_VPlaceStep) -> string -> data_VPlace
.

Inductive data_VParameter : Type :=
| make_VParameter : string -> data_VType -> N -> data_VParameter
.

Inductive data_VParameterRef : Type :=
| make_VParameterRef : N -> string -> data_VParameterRef
.

Inductive data_VIntLiteral : Type :=
| make_VIntLiteral : Z -> data_VIntLiteral
.

Inductive data_VCallEffect : Type :=
| make_VCallEffect : N -> N -> data_VType -> data_VCallEffect
.

Inductive data_VCaseArm : Type :=
| make_VCaseArm : (option N) -> string -> data_Location -> data_VCaseArm
.

Inductive data_VPlaceRef : Type :=
| make_VPlaceRef : N -> data_VPlace -> data_VPlaceRef
.

Inductive data_VAggregate : Type :=
| make_VAggregate : (list data_VExpr) -> data_VAggregate
with data_VBinary : Type :=
| make_VBinary : N -> (list data_VExpr) -> bool -> data_VBinary
with data_VCall : Type :=
| make_VCall : string -> string -> (list data_VExpr) -> (list data_VCallEffect) -> (option data_LibraryCall) -> (option string) -> (list string) -> (option string) -> bool -> data_VCall
with data_VCaseSplit : Type :=
| make_VCaseSplit : bool -> bool -> N -> (list data_VCaseArm) -> (list data_VExpr) -> data_VCaseSplit
with data_VConditional : Type :=
| make_VConditional : (list data_VExpr) -> data_VConditional
with data_VConnective : Type :=
| make_VConnective : N -> (list data_VExpr) -> data_VConnective
with data_VConversion : Type :=
| make_VConversion : (list data_VExpr) -> bool -> bool -> bool -> data_VConversion
with data_VElement : Type :=
| make_VElement : (list data_VExpr) -> data_VElement
with data_VElementBound : Type :=
| make_VElementBound : (list data_VExpr) -> (list data_VExpr) -> data_VElementBound
with data_VEntryValue : Type :=
| make_VEntryValue : (list data_VExpr) -> data_VEntryValue
with data_VExceptionalEdge : Type :=
| make_VExceptionalEdge : (list data_VExpr) -> data_VExceptionalEdge
with data_VExceptionalExit : Type :=
| make_VExceptionalExit : (list data_VExpr) -> data_VExceptionalExit
with data_VExistential : Type :=
| make_VExistential : (list data_VType) -> (list data_VExpr) -> data_VExistential
with data_VExpr : Type :=
| make_VExpr : N -> data_VType -> data_Range -> data_VExprNode -> data_VExpr
with data_VExprNode : Type :=
| choose_VParameterRef : data_VParameterRef -> data_VExprNode
| choose_VIntLiteral : data_VIntLiteral -> data_VExprNode
| choose_VCall : data_VCall -> data_VExprNode
| choose_VBinary : data_VBinary -> data_VExprNode
| choose_VNegation : data_VNegation -> data_VExprNode
| choose_VConditional : data_VConditional -> data_VExprNode
| choose_VPlaceVersion : data_VPlaceVersion -> data_VExprNode
| choose_VPlaceRef : data_VPlaceRef -> data_VExprNode
| choose_VLoop : data_VLoop -> data_VExprNode
| choose_VIterate : data_VIterate -> data_VExprNode
| choose_VProjection : data_VProjection -> data_VExprNode
| choose_VElement : data_VElement -> data_VExprNode
| choose_VFormalEquality : data_VFormalEquality -> data_VExprNode
| choose_VUniversal : data_VUniversal -> data_VExprNode
| choose_VImplication : data_VImplication -> data_VExprNode
| choose_VConnective : data_VConnective -> data_VExprNode
| choose_VReturnState : data_VReturnState -> data_VExprNode
| choose_VUnknownVersion : data_VUnknownVersion -> data_VExprNode
| choose_VElementBound : data_VElementBound -> data_VExprNode
| choose_VPathContradiction : data_VPathContradiction -> data_VExprNode
| choose_VCaseSplit : data_VCaseSplit -> data_VExprNode
| choose_VUnsafeRegion : data_VUnsafeRegion -> data_VExprNode
| choose_VMinus : data_VMinus -> data_VExprNode
| choose_VConversion : data_VConversion -> data_VExprNode
| choose_VAggregate : data_VAggregate -> data_VExprNode
| choose_VExceptionalExit : data_VExceptionalExit -> data_VExprNode
| choose_VExceptionalEdge : data_VExceptionalEdge -> data_VExprNode
| choose_VExistential : data_VExistential -> data_VExprNode
| choose_VInitializedRead : data_VInitializedRead -> data_VExprNode
| choose_VEntryValue : data_VEntryValue -> data_VExprNode
| choose_VFloating : data_VFloating -> data_VExprNode
with data_VFloating : Type :=
| make_VFloating : N -> N -> (list data_VExpr) -> data_VFloating
with data_VFormalEquality : Type :=
| make_VFormalEquality : data_VType -> (list data_VExpr) -> data_VFormalEquality
with data_VImplication : Type :=
| make_VImplication : (list data_VExpr) -> data_VImplication
with data_VInitializedRead : Type :=
| make_VInitializedRead : (list data_VExpr) -> N -> data_VInitializedRead
with data_VIterate : Type :=
| make_VIterate : N -> (list data_VExpr) -> data_VIterate
with data_VLoop : Type :=
| make_VLoop : N -> (list N) -> (list data_VPlace) -> N -> N -> (list data_VExpr) -> data_VLoop
with data_VMinus : Type :=
| make_VMinus : (list data_VExpr) -> data_VMinus
with data_VNegation : Type :=
| make_VNegation : (list data_VExpr) -> data_VNegation
with data_VPathContradiction : Type :=
| make_VPathContradiction : (option N) -> string -> (list data_VExpr) -> (option string) -> data_VPathContradiction
with data_VPlaceVersion : Type :=
| make_VPlaceVersion : N -> data_VPlace -> (list data_VExpr) -> data_VType -> data_VPlaceVersion
with data_VProjection : Type :=
| make_VProjection : N -> (list data_VExpr) -> data_VProjection
with data_VReturnState : Type :=
| make_VReturnState : (list data_VExpr) -> data_VReturnState
with data_VUniversal : Type :=
| make_VUniversal : (list data_VType) -> (list data_VExpr) -> data_VUniversal
with data_VUnknownVersion : Type :=
| make_VUnknownVersion : N -> data_VPlace -> data_VType -> (list data_VExpr) -> bool -> data_VUnknownVersion
with data_VUnsafeRegion : Type :=
| make_VUnsafeRegion : (list data_VExpr) -> data_VUnsafeRegion
.

Inductive data_VCapability : Type :=
| make_VCapability : N -> N -> data_VPlace -> (list data_VExpr) -> bool -> data_Location -> string -> data_VCapability
.

Inductive data_VContract : Type :=
| make_VContract : (list data_VExpr) -> (list data_VCapability) -> data_VExpr -> data_Range -> (list data_VExpr) -> data_Range -> data_VContract
.

Inductive data_VDispatch : Type :=
| make_VDispatch : bool -> (list string) -> N -> (list (option (list N))) -> data_VDispatch
.

Inductive data_VFunction : Type :=
| make_VFunction : N -> string -> string -> (list data_VParameter) -> data_VType -> N -> (option data_VContract) -> (list data_VContract) -> (option data_VExpr) -> (option data_VExpr) -> (option data_VDispatch) -> (option N) -> (list data_VExpr) -> bool -> bool -> string -> (list N) -> data_Range -> data_VFunction
.

Inductive data_VLaw : Type :=
| make_VLaw : N -> string -> (list data_VParameter) -> data_VExpr -> (option data_VExpr) -> data_Range -> data_Range -> data_Range -> bool -> (list data_VExpr) -> data_VLaw
.

Inductive data_VMemoryAssumption : Type :=
| make_VMemoryAssumption : string -> (list data_VParameter) -> (option data_VExpr) -> (list data_VCapability) -> data_Range -> (list data_VExpr) -> data_VMemoryAssumption
.

Inductive data_VProofRef : Type :=
| make_VProofRef : N -> data_VProofRef
.

Inductive data_VHypothesisRef : Type :=
| make_VHypothesisRef : N -> data_VHypothesisRef
.

Inductive data_VTrustedLawRef : Type :=
| make_VTrustedLawRef : N -> data_VTrustedLawRef
.

Inductive data_VLawRef : Type :=
| make_VLawRef : N -> data_VLawRef
.

Inductive data_VRefNode : Type :=
| choose_VProofRef : data_VProofRef -> data_VRefNode
| choose_VHypothesisRef : data_VHypothesisRef -> data_VRefNode
| choose_VTrustedLawRef : data_VTrustedLawRef -> data_VRefNode
| choose_VLawRef : data_VLawRef -> data_VRefNode
.

Inductive data_VReference : Type :=
| make_VReference : data_VRefNode -> string -> data_VReference
.

Inductive data_VReflStep : Type :=
| make_VReflStep : data_VReflStep
.

Inductive data_VExactStep : Type :=
| make_VExactStep : data_VReference -> (list data_VExpr) -> data_VExactStep
.

Inductive data_VApplyStep : Type :=
| make_VApplyStep : data_VReference -> (list data_VExpr) -> data_VApplyStep
.

Inductive data_VAssumeStep : Type :=
| make_VAssumeStep : string -> data_VExpr -> data_VAssumeStep
.

Inductive data_VRewriteStep : Type :=
| make_VRewriteStep : data_VReference -> (list data_VExpr) -> data_VRewriteStep
.

Inductive data_VContradictionStep : Type :=
| make_VContradictionStep : data_VReference -> (list data_VExpr) -> data_VContradictionStep
.

Inductive data_VCasesStep : Type :=
| make_VCasesStep : data_VExpr -> (list data_VProofCaseArm) -> data_VCasesStep
with data_VInductionStep : Type :=
| make_VInductionStep : N -> string -> data_VType -> bool -> (list data_VProofStep) -> (list data_VProofStep) -> data_Location -> data_Location -> data_VInductionStep
with data_VLetStep : Type :=
| make_VLetStep : string -> data_VExpr -> (option data_VReference) -> (list data_VExpr) -> (list data_VProofStep) -> data_VLetStep
with data_VProductStep : Type :=
| make_VProductStep : data_VExpr -> (list data_VProofStep) -> data_VProductStep
with data_VProofCaseArm : Type :=
| make_VProofCaseArm : (option N) -> string -> bool -> (list data_VProofStep) -> data_Location -> data_VProofCaseArm
with data_VProofStep : Type :=
| make_VProofStep : data_VStepNode -> data_Location -> data_VProofStep
with data_VStepNode : Type :=
| choose_VReflStep : data_VReflStep -> data_VStepNode
| choose_VExactStep : data_VExactStep -> data_VStepNode
| choose_VApplyStep : data_VApplyStep -> data_VStepNode
| choose_VAssumeStep : data_VAssumeStep -> data_VStepNode
| choose_VRewriteStep : data_VRewriteStep -> data_VStepNode
| choose_VContradictionStep : data_VContradictionStep -> data_VStepNode
| choose_VCasesStep : data_VCasesStep -> data_VStepNode
| choose_VProductStep : data_VProductStep -> data_VStepNode
| choose_VInductionStep : data_VInductionStep -> data_VStepNode
| choose_VLetStep : data_VLetStep -> data_VStepNode
.

Inductive data_VProof : Type :=
| make_VProof : N -> string -> (option N) -> (list data_VParameter) -> data_VExpr -> (list data_VProofStep) -> data_Range -> (list data_VExpr) -> data_VProof
.

Inductive data_VRefinementDecl : Type :=
| make_VRefinementDecl : string -> data_VType -> (list data_VParameter) -> data_VExpr -> data_Range -> data_Range -> string -> data_VRefinementDecl
.

Inductive data_VModule : Type :=
| make_VModule : (list data_VFunction) -> (list data_VLaw) -> (list data_VMemoryAssumption) -> (list data_VProof) -> (list data_VRefinementDecl) -> data_VModule
.

Inductive data_KIntType : Type :=
| make_KIntType : N -> N -> data_KIntType
.

Inductive data_KFloatType : Type :=
| make_KFloatType : N -> data_KFloatType
.

Inductive data_KIndexedType : Type :=
| make_KIndexedType : (list data_KType) -> Z -> data_KIndexedType
with data_KType : Type :=
| make_KType : data_KTypeNode -> data_KType
with data_KTypeNode : Type :=
| choose_KIntType : data_KIntType -> data_KTypeNode
| choose_KValueType : data_KValueType -> data_KTypeNode
| choose_KIndexedType : data_KIndexedType -> data_KTypeNode
| choose_KFloatType : data_KFloatType -> data_KTypeNode
with data_KValueType : Type :=
| make_KValueType : string -> (list data_KType) -> data_KValueType
.

Inductive data_KVar : Type :=
| make_KVar : N -> data_KVar
.

Inductive data_KLiteral : Type :=
| make_KLiteral : data_KIntType -> Z -> data_KLiteral
.

Inductive data_KFloatLiteral : Type :=
| make_KFloatLiteral : N -> N -> data_KFloatLiteral
.

Inductive data_KCall : Type :=
| make_KCall : N -> (list data_KTerm) -> data_KCall
with data_KElement : Type :=
| make_KElement : data_KType -> (list data_KTerm) -> data_KElement
with data_KFloatPrim : Type :=
| make_KFloatPrim : N -> data_KType -> (list data_KTerm) -> data_KFloatPrim
with data_KPrim : Type :=
| make_KPrim : N -> data_KIntType -> (list data_KTerm) -> data_KPrim
with data_KProjection : Type :=
| make_KProjection : data_KType -> N -> (list data_KTerm) -> data_KProjection
with data_KTerm : Type :=
| make_KTerm : data_KTermNode -> data_KTerm
with data_KTermNode : Type :=
| choose_KVar : data_KVar -> data_KTermNode
| choose_KLiteral : data_KLiteral -> data_KTermNode
| choose_KCall : data_KCall -> data_KTermNode
| choose_KPrim : data_KPrim -> data_KTermNode
| choose_KProjection : data_KProjection -> data_KTermNode
| choose_KElement : data_KElement -> data_KTermNode
| choose_KFloatLiteral : data_KFloatLiteral -> data_KTermNode
| choose_KFloatPrim : data_KFloatPrim -> data_KTermNode
.

Inductive data_KEq : Type :=
| make_KEq : data_KType -> data_KTerm -> data_KTerm -> data_KEq
.

Inductive data_KFalsity : Type :=
| make_KFalsity : data_KFalsity
.

Inductive data_KAnd : Type :=
| make_KAnd : data_KProp -> data_KProp -> data_KAnd
with data_KExists : Type :=
| make_KExists : data_KType -> data_KProp -> data_KExists
with data_KForall : Type :=
| make_KForall : data_KType -> data_KProp -> data_KForall
with data_KImplies : Type :=
| make_KImplies : data_KProp -> data_KProp -> data_KImplies
with data_KOr : Type :=
| make_KOr : data_KProp -> data_KProp -> data_KOr
with data_KProp : Type :=
| make_KProp : data_KPropNode -> data_KProp
with data_KPropNode : Type :=
| choose_KEq : data_KEq -> data_KPropNode
| choose_KForall : data_KForall -> data_KPropNode
| choose_KImplies : data_KImplies -> data_KPropNode
| choose_KAnd : data_KAnd -> data_KPropNode
| choose_KOr : data_KOr -> data_KPropNode
| choose_KFalsity : data_KFalsity -> data_KPropNode
| choose_KExists : data_KExists -> data_KPropNode
.

Inductive data_Coefficient : Type :=
| make_Coefficient : N -> Z -> data_Coefficient
.

Inductive data_KFarkas : Type :=
| make_KFarkas : (list data_Coefficient) -> data_KFarkas
.

Inductive data_KCertNode : Type :=
| choose_KFarkas : data_KFarkas -> data_KCertNode
| choose_KSplit : data_KSplit -> data_KCertNode
| choose_KDisjunctionCases : data_KDisjunctionCases -> data_KCertNode
with data_KCertificate : Type :=
| make_KCertificate : data_KCertNode -> data_KCertificate
with data_KDisjunctionCases : Type :=
| make_KDisjunctionCases : N -> data_KCertificate -> data_KCertificate -> data_KDisjunctionCases
with data_KSplit : Type :=
| make_KSplit : (list data_Coefficient) -> Z -> data_KCertificate -> data_KCertificate -> data_KSplit
.

Inductive data_KRefl : Type :=
| make_KRefl : data_KRefl
.

Inductive data_KFloatFact : Type :=
| make_KFloatFact : N -> (list data_KType) -> data_KFloatFact
.

Inductive data_KHyp : Type :=
| make_KHyp : N -> data_KHyp
.

Inductive data_KIntFact : Type :=
| make_KIntFact : N -> (list data_KType) -> data_KIntFact
.

Inductive data_KAllE : Type :=
| make_KAllE : data_KProp -> data_KProof -> data_KTerm -> data_KAllE
with data_KAllI : Type :=
| make_KAllI : data_KType -> data_KProof -> data_KAllI
with data_KAndE : Type :=
| make_KAndE : data_KProp -> data_KProof -> bool -> data_KAndE
with data_KAndI : Type :=
| make_KAndI : data_KProof -> data_KProof -> data_KAndI
with data_KArithmeticFact : Type :=
| make_KArithmeticFact : data_KProp -> data_KProof -> data_KArithmeticFact
with data_KCondE : Type :=
| make_KCondE : data_KType -> data_KTerm -> data_KTerm -> data_KTerm -> data_KProp -> data_KProof -> data_KProof -> data_KCondE
with data_KEqE : Type :=
| make_KEqE : data_KType -> data_KTerm -> data_KTerm -> data_KProp -> data_KProof -> data_KProof -> data_KEqE
with data_KExE : Type :=
| make_KExE : data_KProp -> data_KProof -> data_KProof -> data_KExE
with data_KExI : Type :=
| make_KExI : data_KType -> data_KTerm -> data_KProp -> data_KProof -> data_KExI
with data_KFalseE : Type :=
| make_KFalseE : data_KProof -> data_KFalseE
with data_KImpE : Type :=
| make_KImpE : data_KProp -> data_KProof -> data_KProof -> data_KImpE
with data_KImpI : Type :=
| make_KImpI : data_KProp -> data_KProof -> data_KImpI
with data_KInd : Type :=
| make_KInd : data_KType -> data_KProof -> data_KProof -> data_KInd
with data_KLinear : Type :=
| make_KLinear : (list data_KArithmeticFact) -> data_KCertificate -> data_KLinear
with data_KOrE : Type :=
| make_KOrE : data_KProp -> data_KProof -> data_KProof -> data_KProof -> data_KOrE
with data_KOrI : Type :=
| make_KOrI : data_KProof -> bool -> data_KOrI
with data_KProof : Type :=
| make_KProof : data_KProofNode -> data_KProof
with data_KProofNode : Type :=
| choose_KRefl : data_KRefl -> data_KProofNode
| choose_KAllI : data_KAllI -> data_KProofNode
| choose_KAllE : data_KAllE -> data_KProofNode
| choose_KHyp : data_KHyp -> data_KProofNode
| choose_KImpI : data_KImpI -> data_KProofNode
| choose_KImpE : data_KImpE -> data_KProofNode
| choose_KEqE : data_KEqE -> data_KProofNode
| choose_KCondE : data_KCondE -> data_KProofNode
| choose_KLinear : data_KLinear -> data_KProofNode
| choose_KAndI : data_KAndI -> data_KProofNode
| choose_KAndE : data_KAndE -> data_KProofNode
| choose_KOrI : data_KOrI -> data_KProofNode
| choose_KOrE : data_KOrE -> data_KProofNode
| choose_KFalseE : data_KFalseE -> data_KProofNode
| choose_KInd : data_KInd -> data_KProofNode
| choose_KExI : data_KExI -> data_KProofNode
| choose_KExE : data_KExE -> data_KProofNode
| choose_KFloatFact : data_KFloatFact -> data_KProofNode
| choose_KIntFact : data_KIntFact -> data_KProofNode
.

Inductive data_KDefinition : Type :=
| make_KDefinition : N -> string -> (list data_KType) -> data_KType -> data_KTerm -> data_KDefinition
.

Inductive data_OPremise : Type :=
| make_OPremise : N -> string -> string -> data_Location -> data_KProp -> bool -> data_OPremise
.

Inductive data_OProofUse : Type :=
| make_OProofUse : string -> data_Location -> data_OProofUse
.

Inductive data_OLawUse : Type :=
| make_OLawUse : string -> data_Location -> data_OLawUse
.

Inductive data_OUse : Type :=
| choose_OProofUse : data_OProofUse -> data_OUse
| choose_OLawUse : data_OLawUse -> data_OUse
.

Inductive data_ORecordedLaw : Type :=
| make_ORecordedLaw : N -> string -> list data_OPremise -> data_KProof -> data_ORecordedLaw
.

Inductive data_OObligation : Type :=
| make_OObligation : string -> N -> string -> (option N) -> (option N) -> bool -> data_KProp -> data_Range -> (option data_KProof) -> (list data_OPremise) -> (list data_OUse) -> (option string) -> (list string) -> (list string) -> data_OObligation
.

Inductive data_OPathClaim : Type :=
| make_OPathClaim : N -> (option N) -> string -> (list data_KTerm) -> (list data_KType) -> data_Location -> data_OPathClaim
.

Inductive data_OWrittenProof : Type :=
| make_OWrittenProof : N -> string -> (option N) -> data_KProp -> bool -> (list data_OPremise) -> (list data_OUse) -> data_KProof -> data_Range -> data_OWrittenProof
.

Inductive data_ORefinement : Type :=
| make_ORefinement : string -> (list data_KType) -> data_KProp -> string -> string -> (option string) -> (option data_KProp) -> (option data_VType) -> data_ORefinement
.

Inductive data_OMemoryAssumption : Type :=
| make_OMemoryAssumption : string -> string -> data_Location -> string -> data_OMemoryAssumption
.

Inductive data_OGuarded : Type :=
| make_OGuarded : string -> string -> N -> (list data_KType) -> data_KProp -> string -> bool -> data_OGuarded
.

Inductive data_OCharacterization : Type :=
| make_OCharacterization : string -> N -> data_OCharacterization
.

Inductive data_OObservedWritten : Type :=
| make_OObservedWritten : (list data_KDefinition) -> data_OWrittenProof -> bool -> data_OObservedWritten
.

Inductive data_OObservedAuxiliary : Type :=
| make_OObservedAuxiliary : (list data_KDefinition) -> string -> data_KProp -> data_KProof -> data_Location -> bool -> data_OObservedAuxiliary
.

Inductive data_OValidation : Type :=
| make_OValidation : string -> string -> data_Location -> data_OValidation
.

Inductive data_OCallPrecondition : Type :=
| make_OCallPrecondition : N -> data_KProp -> data_OCallPrecondition
.

Inductive data_OCall : Type :=
| make_OCall : N -> string -> (list data_KTerm) -> data_KTerm -> data_KType -> data_KProp -> (list data_OCallPrecondition) -> N -> data_OCall
.

Inductive data_OPathCondition : Type :=
| make_OPathCondition : data_KProp -> data_KProp -> N -> data_OPathCondition
.

Inductive data_OReturnPath : Type :=
| make_OReturnPath : (list data_OPathCondition) -> (list data_OCall) -> data_KTerm -> N -> data_KProp -> data_OReturnPath
.

Inductive data_OCondition : Type :=
| make_OCondition : N -> (list N) -> data_OCondition
.

Inductive data_OLibrary : Type :=
| make_OLibrary : string -> string -> data_LibraryCall -> (list data_KType) -> data_KType -> (list data_KProp) -> (option data_KProp) -> data_OLibrary
.

Inductive data_OApplication : Type :=
| make_OApplication : N -> data_KType -> (list data_KTerm) -> data_OApplication
.

Inductive data_OApplications : Type :=
| make_OApplications : (list data_OApplication) -> N -> data_OApplications
.

Inductive data_APremise : Type :=
| make_APremise : string -> string -> string -> N -> data_APremise
.

Inductive data_AModel : Type :=
| make_AModel : string -> string -> data_AModel
.

Inductive data_AUnsafe : Type :=
| make_AUnsafe : string -> N -> N -> data_AUnsafe
.

Inductive data_ARuntimeCheck : Type :=
| make_ARuntimeCheck : string -> N -> N -> string -> string -> data_ARuntimeCheck
.

Inductive data_ADependency : Type :=
| make_ADependency : string -> string -> data_ADependency
.

Inductive data_AEntry : Type :=
| make_AEntry : string -> string -> string -> string -> N -> string -> string -> bool -> (list data_APremise) -> (list data_AModel) -> (list data_AUnsafe) -> (list data_ARuntimeCheck) -> (list data_ADependency) -> data_AEntry
.

Inductive data_OImportedContract : Type :=
| make_OImportedContract : string -> string -> (list data_APremise) -> (list data_AModel) -> (list data_AUnsafe) -> (list data_ADependency) -> (list data_ARuntimeCheck) -> data_OImportedContract
.

Inductive data_OContract : Type :=
| make_OContract : string -> string -> string -> (option data_OImportedContract) -> (list data_KType) -> (list data_KProp) -> data_KProp -> data_KProp -> (list data_OApplications) -> data_OApplications -> data_KType -> data_KTerm -> data_KTerm -> data_KProp -> (list data_OReturnPath) -> N -> (list data_OCondition) -> (list data_Location) -> (list data_Location) -> (list N) -> (list N) -> (list N) -> (list data_OValidation) -> N -> bool -> bool -> bool -> bool -> bool -> bool -> string -> (option string) -> (option string) -> data_OContract
.

Inductive data_StringPair : Type :=
| make_StringPair : string -> string -> data_StringPair
.

Inductive data_OProgram : Type :=
| make_OProgram : (list data_KDefinition) -> (list data_OObligation) -> (list data_OGuarded) -> (list string) -> (list data_OCharacterization) -> (list data_OGuarded) -> (list data_StringPair) -> (list data_OMemoryAssumption) -> (list data_OWrittenProof) -> (list data_OContract) -> (list data_ORefinement) -> (list data_OLibrary) -> (list data_OPathClaim) -> (list N) -> (list data_OObservedWritten) -> (list data_OObservedAuxiliary) -> data_OProgram
.

(* The 16 shared fields keep their ordinary typed representation. *)
Inductive data_OProgramWithRecordedLaws : Type :=
| make_OProgramWithRecordedLaws : data_OProgram -> data_ORecordedLaw -> list data_ORecordedLaw ->
    data_OProgramWithRecordedLaws
.

Inductive data_OProgramNode : Type :=
| choose_OProgram : data_OProgram -> data_OProgramNode
| choose_OProgramWithRecordedLaws : data_OProgramWithRecordedLaws -> data_OProgramNode
.

Inductive data_OVerdict : Type :=
| make_OVerdict : N -> string -> (list data_OPremise) -> data_OVerdict
.

Inductive data_OResult : Type :=
| make_OResult : data_OObligation -> data_OVerdict -> string -> string -> data_OResult
.

Inductive data_OUnsafeDependency : Type :=
| make_OUnsafeDependency : data_Location -> bool -> data_OUnsafeDependency
.

Inductive data_ORuntimeCheck : Type :=
| make_ORuntimeCheck : data_Location -> string -> string -> string -> bool -> data_ORuntimeCheck
.

Inductive data_OImportedDependency : Type :=
| make_OImportedDependency : string -> string -> string -> string -> bool -> (list data_APremise) -> (list data_AModel) -> (list data_AUnsafe) -> (list data_ADependency) -> bool -> (list data_ARuntimeCheck) -> data_OImportedDependency
.

Inductive data_OLibraryDependency : Type :=
| make_OLibraryDependency : N -> bool -> data_OLibraryDependency
.

Inductive data_OClaimUse : Type :=
| make_OClaimUse : N -> string -> data_Location -> data_OClaimUse
.

Inductive data_OClaimClosure : Type :=
| make_OClaimClosure : N -> string -> data_Location -> string -> (list data_OPremise) -> (list data_OUnsafeDependency) -> bool -> (list data_OImportedDependency) -> string -> (list data_OLibraryDependency) -> (list data_ORuntimeCheck) -> (list data_OClaimUse) -> bool -> (option bool) -> data_OClaimClosure
.

Inductive data_OTrustClosure : Type :=
| make_OTrustClosure : (list data_OClaimClosure) -> (list data_OPremise) -> (list data_OMemoryAssumption) -> (list data_OImportedDependency) -> (list data_ORuntimeCheck) -> (list string) -> data_OTrustClosure
.

Inductive data_ErasureReport : Type :=
| make_ErasureReport : N -> N -> N -> N -> bool -> bool -> bool -> bool -> bool -> bool -> data_ErasureReport
.

Inductive data_AbiPair : Type :=
| make_AbiPair : string -> string -> string -> (list string) -> (list string) -> data_AbiPair
.

Inductive data_RuntimeLowering : Type :=
| make_RuntimeLowering : data_ByteSpan -> string -> data_RuntimeLowering
.

Inductive data_ErasurePlan : Type :=
| make_ErasurePlan : (list data_ByteSpan) -> (list data_ByteSpan) -> (list data_RuntimeLowering) -> data_ErasurePlan
.

Inductive data_Compilation : Type :=
| make_Compilation : N -> string -> string -> (list string) -> string -> string -> string -> data_VModule -> data_OProgramNode -> (list data_OResult) -> (list (option data_KProof)) -> data_OTrustClosure -> (list data_AEntry) -> (list data_AbiPair) -> data_ErasureReport -> string -> string -> string -> string -> string -> (list string) -> N -> N -> data_ErasurePlan -> data_CTranslationUnit -> (list (list string)) -> (list (list string)) -> (list (list string)) -> data_Compilation
.

Definition CRefinement_name (x : data_CRefinement) : string :=
  match x with make_CRefinement f_name _ _ _ => f_name end.
Definition CRefinement_arguments (x : data_CRefinement) : (list Z) :=
  match x with make_CRefinement _ f_arguments _ _ => f_arguments end.
Definition CRefinement_identity (x : data_CRefinement) : string :=
  match x with make_CRefinement _ _ f_identity _ => f_identity end.
Definition CRefinement_bindings (x : data_CRefinement) : list data_BoundIndex :=
  match x with make_CRefinement _ _ _ bs => bs end.

Definition CEnumerator_name (x : data_CEnumerator) : string :=
  match x with make_CEnumerator f_name _ => f_name end.
Definition CEnumerator_value (x : data_CEnumerator) : Z :=
  match x with make_CEnumerator _ f_value => f_value end.

Definition CRepresentation_identity (x : data_CRepresentation) : string :=
  match x with make_CRepresentation f_identity _ _ _ _ _ => f_identity end.
Definition CRepresentation_name (x : data_CRepresentation) : string :=
  match x with make_CRepresentation _ f_name _ _ _ _ => f_name end.
Definition CRepresentation_enumerators (x : data_CRepresentation) : (list data_CEnumerator) :=
  match x with make_CRepresentation _ _ f_enumerators _ _ _ => f_enumerators end.
Definition CRepresentation_kind (x : data_CRepresentation) : N :=
  match x with make_CRepresentation _ _ _ f_kind _ _ => f_kind end.
Definition CRepresentation_components (x : data_CRepresentation) : (list data_Component) :=
  match x with make_CRepresentation _ _ _ _ f_components _ => f_components end.
Definition CRepresentation_rejection (x : data_CRepresentation) : string :=
  match x with make_CRepresentation _ _ _ _ _ f_rejection => f_rejection end.

Definition CType_kind (x : data_CType) : N :=
  match x with make_CType f_kind _ _ _ _ _ _ _ => f_kind end.
Definition CType_width (x : data_CType) : N :=
  match x with make_CType _ f_width _ _ _ _ _ _ => f_width end.
Definition CType_is_signed (x : data_CType) : bool :=
  match x with make_CType _ _ f_is_signed _ _ _ _ _ => f_is_signed end.
Definition CType_spelling (x : data_CType) : string :=
  match x with make_CType _ _ _ f_spelling _ _ _ _ => f_spelling end.
Definition CType_refinements (x : data_CType) : (list data_CRefinement) :=
  match x with make_CType _ _ _ _ f_refinements _ _ _ => f_refinements end.
Definition CType_representation (x : data_CType) : data_CRepresentation :=
  match x with make_CType _ _ _ _ _ f_representation _ _ => f_representation end.
Definition CType_projections (x : data_CType) : (list data_CType) :=
  match x with make_CType _ _ _ _ _ _ f_projections _ => f_projections end.
Definition CType_bit_width (x : data_CType) : N :=
  match x with make_CType _ _ _ _ _ _ _ f_bit_width => f_bit_width end.

Definition CParameterRef_index (x : data_CParameterRef) : N :=
  match x with make_CParameterRef f_index _ => f_index end.
Definition CParameterRef_name (x : data_CParameterRef) : string :=
  match x with make_CParameterRef _ f_name => f_name end.

Definition CIntLiteral_value (x : data_CIntLiteral) : Z :=
  match x with make_CIntLiteral f_value => f_value end.

Definition CCallEffect_argument (x : data_CCallEffect) : N :=
  match x with make_CCallEffect f_argument _ _ => f_argument end.
Definition CCallEffect_version (x : data_CCallEffect) : N :=
  match x with make_CCallEffect _ f_version _ => f_version end.
Definition CCallEffect_declared (x : data_CCallEffect) : data_CType :=
  match x with make_CCallEffect _ _ f_declared => f_declared end.

Definition CCall_callee_usr (x : data_CCall) : string :=
  match x with make_CCall f_callee_usr _ _ _ _ _ _ _ _ _ => f_callee_usr end.
Definition CCall_callee_name (x : data_CCall) : string :=
  match x with make_CCall _ f_callee_name _ _ _ _ _ _ _ _ => f_callee_name end.
Definition CCall_arguments (x : data_CCall) : (list data_CExpr) :=
  match x with make_CCall _ _ f_arguments _ _ _ _ _ _ _ => f_arguments end.
Definition CCall_effects (x : data_CCall) : (list data_CCallEffect) :=
  match x with make_CCall _ _ _ f_effects _ _ _ _ _ _ => f_effects end.
Definition CCall_library (x : data_CCall) : (option data_LibraryCall) :=
  match x with make_CCall _ _ _ _ f_library _ _ _ _ _ => f_library end.
Definition CCall_validation (x : data_CCall) : (option string) :=
  match x with make_CCall _ _ _ _ _ f_validation _ _ _ _ => f_validation end.
Definition CCall_default_argument (x : data_CCall) : string :=
  match x with make_CCall _ _ _ _ _ _ f_default_argument _ _ _ => f_default_argument end.
Definition CCall_dispatch (x : data_CCall) : (list string) :=
  match x with make_CCall _ _ _ _ _ _ _ f_dispatch _ _ => f_dispatch end.
Definition CCall_formal_membership (x : data_CCall) : (option string) :=
  match x with make_CCall _ _ _ _ _ _ _ _ f_formal_membership _ => f_formal_membership end.
Definition CCall_dependent_equality (x : data_CCall) : bool :=
  match x with make_CCall _ _ _ _ _ _ _ _ _ f_dependent_equality => f_dependent_equality end.

Definition CBinary_op (x : data_CBinary) : N :=
  match x with make_CBinary f_op _ => f_op end.
Definition CBinary_operands (x : data_CBinary) : (list data_CExpr) :=
  match x with make_CBinary _ f_operands => f_operands end.

Definition CNegation_operands (x : data_CNegation) : (list data_CExpr) :=
  match x with make_CNegation f_operands => f_operands end.

Definition CMinus_operands (x : data_CMinus) : (list data_CExpr) :=
  match x with make_CMinus f_operands => f_operands end.

Definition CConversion_operands (x : data_CConversion) : (list data_CExpr) :=
  match x with make_CConversion f_operands _ _ _ => f_operands end.
Definition CConversion_written (x : data_CConversion) : bool :=
  match x with make_CConversion _ f_written _ _ => f_written end.
Definition CConversion_stored (x : data_CConversion) : bool :=
  match x with make_CConversion _ _ f_stored _ => f_stored end.
Definition CConversion_enumerated (x : data_CConversion) : bool :=
  match x with make_CConversion _ _ _ f_enumerated => f_enumerated end.

Definition CProjection_index (x : data_CProjection) : N :=
  match x with make_CProjection f_index _ => f_index end.
Definition CProjection_operands (x : data_CProjection) : (list data_CExpr) :=
  match x with make_CProjection _ f_operands => f_operands end.

Definition CElement_operands (x : data_CElement) : (list data_CExpr) :=
  match x with make_CElement f_operands => f_operands end.

Definition CAggregate_operands (x : data_CAggregate) : (list data_CExpr) :=
  match x with make_CAggregate f_operands => f_operands end.

Definition CFormalEquality_operand_type (x : data_CFormalEquality) : data_CType :=
  match x with make_CFormalEquality f_operand_type _ => f_operand_type end.
Definition CFormalEquality_operands (x : data_CFormalEquality) : (list data_CExpr) :=
  match x with make_CFormalEquality _ f_operands => f_operands end.

Definition CUniversal_binders (x : data_CUniversal) : (list data_CType) :=
  match x with make_CUniversal f_binders _ => f_binders end.
Definition CUniversal_body (x : data_CUniversal) : (list data_CExpr) :=
  match x with make_CUniversal _ f_body => f_body end.

Definition CExistential_binders (x : data_CExistential) : (list data_CType) :=
  match x with make_CExistential f_binders _ => f_binders end.
Definition CExistential_body (x : data_CExistential) : (list data_CExpr) :=
  match x with make_CExistential _ f_body => f_body end.

Definition CImplication_operands (x : data_CImplication) : (list data_CExpr) :=
  match x with make_CImplication f_operands => f_operands end.

Definition CConnective_kind (x : data_CConnective) : N :=
  match x with make_CConnective f_kind _ => f_kind end.
Definition CConnective_operands (x : data_CConnective) : (list data_CExpr) :=
  match x with make_CConnective _ f_operands => f_operands end.

Definition CConditional_operands (x : data_CConditional) : (list data_CExpr) :=
  match x with make_CConditional f_operands => f_operands end.

Definition CPlaceStep_kind (x : data_CPlaceStep) : N :=
  match x with make_CPlaceStep f_kind _ _ => f_kind end.
Definition CPlaceStep_index (x : data_CPlaceStep) : N :=
  match x with make_CPlaceStep _ f_index _ => f_index end.
Definition CPlaceStep_symbol (x : data_CPlaceStep) : N :=
  match x with make_CPlaceStep _ _ f_symbol => f_symbol end.

Definition CPlaceRoot_kind (x : data_CPlaceRoot) : N :=
  match x with make_CPlaceRoot f_kind _ _ => f_kind end.
Definition CPlaceRoot_id (x : data_CPlaceRoot) : N :=
  match x with make_CPlaceRoot _ f_id _ => f_id end.
Definition CPlaceRoot_version (x : data_CPlaceRoot) : N :=
  match x with make_CPlaceRoot _ _ f_version => f_version end.

Definition CPlace_root (x : data_CPlace) : data_CPlaceRoot :=
  match x with make_CPlace f_root _ _ => f_root end.
Definition CPlace_path (x : data_CPlace) : (list data_CPlaceStep) :=
  match x with make_CPlace _ f_path _ => f_path end.
Definition CPlace_spelling (x : data_CPlace) : string :=
  match x with make_CPlace _ _ f_spelling => f_spelling end.

Definition CElementBound_extent (x : data_CElementBound) : (list data_CExpr) :=
  match x with make_CElementBound f_extent _ => f_extent end.
Definition CElementBound_operands (x : data_CElementBound) : (list data_CExpr) :=
  match x with make_CElementBound _ f_operands => f_operands end.

Definition CCapability_kind (x : data_CCapability) : N :=
  match x with make_CCapability f_kind _ _ _ _ => f_kind end.
Definition CCapability_pointer (x : data_CCapability) : data_CPlace :=
  match x with make_CCapability _ f_pointer _ _ _ => f_pointer end.
Definition CCapability_extent (x : data_CCapability) : (list data_CExpr) :=
  match x with make_CCapability _ _ f_extent _ _ => f_extent end.
Definition CCapability_nullable (x : data_CCapability) : bool :=
  match x with make_CCapability _ _ _ f_nullable _ => f_nullable end.
Definition CCapability_location (x : data_CCapability) : data_Location :=
  match x with make_CCapability _ _ _ _ f_location => f_location end.

Definition CPlaceVersion_version (x : data_CPlaceVersion) : N :=
  match x with make_CPlaceVersion f_version _ _ _ => f_version end.
Definition CPlaceVersion_place (x : data_CPlaceVersion) : data_CPlace :=
  match x with make_CPlaceVersion _ f_place _ _ => f_place end.
Definition CPlaceVersion_operands (x : data_CPlaceVersion) : (list data_CExpr) :=
  match x with make_CPlaceVersion _ _ f_operands _ => f_operands end.
Definition CPlaceVersion_declared (x : data_CPlaceVersion) : data_CType :=
  match x with make_CPlaceVersion _ _ _ f_declared => f_declared end.

Definition CPlaceRef_version (x : data_CPlaceRef) : N :=
  match x with make_CPlaceRef f_version _ => f_version end.
Definition CPlaceRef_place (x : data_CPlaceRef) : data_CPlace :=
  match x with make_CPlaceRef _ f_place => f_place end.

Definition CLoop_loop (x : data_CLoop) : N :=
  match x with make_CLoop f_loop _ _ _ _ _ => f_loop end.
Definition CLoop_heads (x : data_CLoop) : (list N) :=
  match x with make_CLoop _ f_heads _ _ _ _ => f_heads end.
Definition CLoop_places (x : data_CLoop) : (list data_CPlace) :=
  match x with make_CLoop _ _ f_places _ _ _ => f_places end.
Definition CLoop_invariants (x : data_CLoop) : N :=
  match x with make_CLoop _ _ _ f_invariants _ _ => f_invariants end.
Definition CLoop_measures (x : data_CLoop) : N :=
  match x with make_CLoop _ _ _ _ f_measures _ => f_measures end.
Definition CLoop_operands (x : data_CLoop) : (list data_CExpr) :=
  match x with make_CLoop _ _ _ _ _ f_operands => f_operands end.

Definition CIterate_loop (x : data_CIterate) : N :=
  match x with make_CIterate f_loop _ => f_loop end.
Definition CIterate_operands (x : data_CIterate) : (list data_CExpr) :=
  match x with make_CIterate _ f_operands => f_operands end.

Definition CPathContradiction_marker (x : data_CPathContradiction) : string :=
  match x with make_CPathContradiction f_marker _ => f_marker end.
Definition CPathContradiction_operands (x : data_CPathContradiction) : (list data_CExpr) :=
  match x with make_CPathContradiction _ f_operands => f_operands end.

Definition CCaseSplit_marker (x : data_CCaseSplit) : string :=
  match x with make_CCaseSplit f_marker _ _ => f_marker end.
Definition CCaseSplit_arms (x : data_CCaseSplit) : (list data_CCaseArm) :=
  match x with make_CCaseSplit _ f_arms _ => f_arms end.
Definition CCaseSplit_operands (x : data_CCaseSplit) : (list data_CExpr) :=
  match x with make_CCaseSplit _ _ f_operands => f_operands end.

Definition CUnsafeRegion_marker (x : data_CUnsafeRegion) : string :=
  match x with make_CUnsafeRegion f_marker _ => f_marker end.
Definition CUnsafeRegion_operands (x : data_CUnsafeRegion) : (list data_CExpr) :=
  match x with make_CUnsafeRegion _ f_operands => f_operands end.

Definition CCaseBinder_marker (x : data_CCaseBinder) : string :=
  match x with make_CCaseBinder f_marker _ _ => f_marker end.
Definition CCaseBinder_arm (x : data_CCaseBinder) : N :=
  match x with make_CCaseBinder _ f_arm _ => f_arm end.
Definition CCaseBinder_index (x : data_CCaseBinder) : N :=
  match x with make_CCaseBinder _ _ f_index => f_index end.

Definition CReturnState_operands (x : data_CReturnState) : (list data_CExpr) :=
  match x with make_CReturnState f_operands => f_operands end.

Definition CUnknownVersion_version (x : data_CUnknownVersion) : N :=
  match x with make_CUnknownVersion f_version _ _ _ _ => f_version end.
Definition CUnknownVersion_place (x : data_CUnknownVersion) : data_CPlace :=
  match x with make_CUnknownVersion _ f_place _ _ _ => f_place end.
Definition CUnknownVersion_value_type (x : data_CUnknownVersion) : data_CType :=
  match x with make_CUnknownVersion _ _ f_value_type _ _ => f_value_type end.
Definition CUnknownVersion_operands (x : data_CUnknownVersion) : (list data_CExpr) :=
  match x with make_CUnknownVersion _ _ _ f_operands _ => f_operands end.
Definition CUnknownVersion_confined (x : data_CUnknownVersion) : bool :=
  match x with make_CUnknownVersion _ _ _ _ f_confined => f_confined end.

Definition CExceptionalExit_operands (x : data_CExceptionalExit) : (list data_CExpr) :=
  match x with make_CExceptionalExit f_operands => f_operands end.

Definition CThrowingSite_callee_usr (x : data_CThrowingSite) : string :=
  match x with make_CThrowingSite f_callee_usr _ _ _ => f_callee_usr end.
Definition CThrowingSite_callee (x : data_CThrowingSite) : string :=
  match x with make_CThrowingSite _ f_callee _ _ => f_callee end.
Definition CThrowingSite_construct (x : data_CThrowingSite) : string :=
  match x with make_CThrowingSite _ _ f_construct _ => f_construct end.
Definition CThrowingSite_location (x : data_CThrowingSite) : data_Location :=
  match x with make_CThrowingSite _ _ _ f_location => f_location end.

Definition CExceptionalEdge_sites (x : data_CExceptionalEdge) : (list data_CThrowingSite) :=
  match x with make_CExceptionalEdge f_sites _ => f_sites end.
Definition CExceptionalEdge_operands (x : data_CExceptionalEdge) : (list data_CExpr) :=
  match x with make_CExceptionalEdge _ f_operands => f_operands end.

Definition CUnsupported_reason (x : data_CUnsupported) : string :=
  match x with make_CUnsupported f_reason => f_reason end.

Definition CFloating_op (x : data_CFloating) : N :=
  match x with make_CFloating f_op _ _ => f_op end.
Definition CFloating_bits (x : data_CFloating) : N :=
  match x with make_CFloating _ f_bits _ => f_bits end.
Definition CFloating_operands (x : data_CFloating) : (list data_CExpr) :=
  match x with make_CFloating _ _ f_operands => f_operands end.

Definition CInitializedRead_operands (x : data_CInitializedRead) : (list data_CExpr) :=
  match x with make_CInitializedRead f_operands _ => f_operands end.
Definition CInitializedRead_site (x : data_CInitializedRead) : N :=
  match x with make_CInitializedRead _ f_site => f_site end.

Definition CEntryValue_operands (x : data_CEntryValue) : (list data_CExpr) :=
  match x with make_CEntryValue f_operands => f_operands end.

Definition CExpr_f_type (x : data_CExpr) : data_CType :=
  match x with make_CExpr f_f_type _ _ => f_f_type end.
Definition CExpr_location (x : data_CExpr) : data_Location :=
  match x with make_CExpr _ f_location _ => f_location end.
Definition CExpr_node (x : data_CExpr) : data_CExprNode :=
  match x with make_CExpr _ _ f_node => f_node end.

Definition CParameter_name (x : data_CParameter) : string :=
  match x with make_CParameter f_name _ _ => f_name end.
Definition CParameter_f_type (x : data_CParameter) : data_CType :=
  match x with make_CParameter _ f_f_type _ => f_f_type end.
Definition CParameter_passing (x : data_CParameter) : N :=
  match x with make_CParameter _ _ f_passing => f_passing end.

Definition CTemplateArgument_kind (x : data_CTemplateArgument) : N :=
  match x with make_CTemplateArgument f_kind _ _ => f_kind end.
Definition CTemplateArgument_integral (x : data_CTemplateArgument) : Z :=
  match x with make_CTemplateArgument _ f_integral _ => f_integral end.
Definition CTemplateArgument_spelling (x : data_CTemplateArgument) : string :=
  match x with make_CTemplateArgument _ _ f_spelling => f_spelling end.

Definition CDiagnostic_severity (x : data_CDiagnostic) : N :=
  match x with make_CDiagnostic f_severity _ _ _ => f_severity end.
Definition CDiagnostic_category (x : data_CDiagnostic) : N :=
  match x with make_CDiagnostic _ f_category _ _ => f_category end.
Definition CDiagnostic_message (x : data_CDiagnostic) : string :=
  match x with make_CDiagnostic _ _ f_message _ => f_message end.
Definition CDiagnostic_location (x : data_CDiagnostic) : data_Location :=
  match x with make_CDiagnostic _ _ _ f_location => f_location end.

Definition COverride_usr (x : data_COverride) : string :=
  match x with make_COverride f_usr _ _ _ => f_usr end.
Definition COverride_qualified_name (x : data_COverride) : string :=
  match x with make_COverride _ f_qualified_name _ _ => f_qualified_name end.
Definition COverride_location (x : data_COverride) : data_Location :=
  match x with make_COverride _ _ f_location _ => f_location end.
Definition COverride_overridden (x : data_COverride) : (list string) :=
  match x with make_COverride _ _ _ f_overridden => f_overridden end.

Definition CTranslationUnit_functions (x : data_CTranslationUnit) : (list data_CFunction) :=
  match x with make_CTranslationUnit f_functions _ _ _ _ _ => f_functions end.
Definition CTranslationUnit_overrides (x : data_CTranslationUnit) : (list data_COverride) :=
  match x with make_CTranslationUnit _ f_overrides _ _ _ _ => f_overrides end.
Definition CTranslationUnit_diagnostics (x : data_CTranslationUnit) : (list data_CDiagnostic) :=
  match x with make_CTranslationUnit _ _ f_diagnostics _ _ _ => f_diagnostics end.
Definition CTranslationUnit_has_errors (x : data_CTranslationUnit) : bool :=
  match x with make_CTranslationUnit _ _ _ f_has_errors _ _ => f_has_errors end.
Definition CTranslationUnit_target (x : data_CTranslationUnit) : string :=
  match x with make_CTranslationUnit _ _ _ _ f_target _ => f_target end.
Definition CTranslationUnit_abi_runtime_digest (x : data_CTranslationUnit) : string :=
  match x with make_CTranslationUnit _ _ _ _ _ f_abi_runtime_digest => f_abi_runtime_digest end.

Definition CCaseArm_label (x : data_CCaseArm) : (option N) :=
  match x with make_CCaseArm f_label _ => f_label end.
Definition CCaseArm_binders (x : data_CCaseArm) : N :=
  match x with make_CCaseArm _ f_binders => f_binders end.

Definition CDispatch_f_abstract (x : data_CDispatch) : bool :=
  match x with make_CDispatch f_f_abstract _ _ _ => f_f_abstract end.
Definition CDispatch_overridden (x : data_CDispatch) : (list string) :=
  match x with make_CDispatch _ f_overridden _ _ => f_overridden end.
Definition CDispatch_receiver (x : data_CDispatch) : N :=
  match x with make_CDispatch _ _ f_receiver _ => f_receiver end.
Definition CDispatch_receiver_maps (x : data_CDispatch) : (list (option (list N))) :=
  match x with make_CDispatch _ _ _ f_receiver_maps => f_receiver_maps end.

Definition CExposedCall_callee_usr (x : data_CExposedCall) : string :=
  match x with make_CExposedCall f_callee_usr _ _ _ _ _ _ => f_callee_usr end.
Definition CExposedCall_callee (x : data_CExposedCall) : string :=
  match x with make_CExposedCall _ f_callee _ _ _ _ _ => f_callee end.
Definition CExposedCall_local (x : data_CExposedCall) : string :=
  match x with make_CExposedCall _ _ f_local _ _ _ _ => f_local end.
Definition CExposedCall_location (x : data_CExposedCall) : data_Location :=
  match x with make_CExposedCall _ _ _ f_location _ _ _ => f_location end.
Definition CExposedCall_construct (x : data_CExposedCall) : string :=
  match x with make_CExposedCall _ _ _ _ f_construct _ _ => f_construct end.
Definition CExposedCall_try_line (x : data_CExposedCall) : N :=
  match x with make_CExposedCall _ _ _ _ _ f_try_line _ => f_try_line end.
Definition CExposedCall_initialized (x : data_CExposedCall) : string :=
  match x with make_CExposedCall _ _ _ _ _ _ f_initialized => f_initialized end.

Definition CSplitSubject_marker (x : data_CSplitSubject) : string :=
  match x with make_CSplitSubject f_marker _ => f_marker end.
Definition CSplitSubject_f_type (x : data_CSplitSubject) : data_CType :=
  match x with make_CSplitSubject _ f_f_type => f_f_type end.

Definition CGhostError_message (x : data_CGhostError) : string :=
  match x with make_CGhostError f_message _ _ => f_message end.
Definition CGhostError_note (x : data_CGhostError) : string :=
  match x with make_CGhostError _ f_note _ => f_note end.
Definition CGhostError_location (x : data_CGhostError) : data_Location :=
  match x with make_CGhostError _ _ f_location => f_location end.

Definition CGhostCall_callee_usr (x : data_CGhostCall) : string :=
  match x with make_CGhostCall f_callee_usr _ _ _ => f_callee_usr end.
Definition CGhostCall_callee (x : data_CGhostCall) : string :=
  match x with make_CGhostCall _ f_callee _ _ => f_callee end.
Definition CGhostCall_ghost (x : data_CGhostCall) : string :=
  match x with make_CGhostCall _ _ f_ghost _ => f_ghost end.
Definition CGhostCall_location (x : data_CGhostCall) : data_Location :=
  match x with make_CGhostCall _ _ _ f_location => f_location end.

Definition CFunction_usr (x : data_CFunction) : string :=
  match x with make_CFunction f_usr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_usr end.
Definition CFunction_name (x : data_CFunction) : string :=
  match x with make_CFunction _ f_name _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_name end.
Definition CFunction_qualified_name (x : data_CFunction) : string :=
  match x with make_CFunction _ _ f_qualified_name _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_qualified_name end.
Definition CFunction_parameters (x : data_CFunction) : (list data_CParameter) :=
  match x with make_CFunction _ _ _ f_parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_parameters end.
Definition CFunction_result (x : data_CFunction) : data_CType :=
  match x with make_CFunction _ _ _ _ f_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_result end.
Definition CFunction_location (x : data_CFunction) : data_Location :=
  match x with make_CFunction _ _ _ _ _ f_location _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_location end.
Definition CFunction_has_body (x : data_CFunction) : bool :=
  match x with make_CFunction _ _ _ _ _ _ f_has_body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_has_body end.
Definition CFunction_analysis_offset (x : data_CFunction) : N :=
  match x with make_CFunction _ _ _ _ _ _ _ f_analysis_offset _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_analysis_offset end.
Definition CFunction_external_linkage (x : data_CFunction) : bool :=
  match x with make_CFunction _ _ _ _ _ _ _ _ f_external_linkage _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_external_linkage end.
Definition CFunction_linkage_name (x : data_CFunction) : string :=
  match x with make_CFunction _ _ _ _ _ _ _ _ _ f_linkage_name _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_linkage_name end.
Definition CFunction_vague_linkage (x : data_CFunction) : bool :=
  match x with make_CFunction _ _ _ _ _ _ _ _ _ _ f_vague_linkage _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_vague_linkage end.
Definition CFunction_primary_usr (x : data_CFunction) : string :=
  match x with make_CFunction _ _ _ _ _ _ _ _ _ _ _ f_primary_usr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_primary_usr end.
Definition CFunction_template_arguments (x : data_CFunction) : (list data_CTemplateArgument) :=
  match x with make_CFunction _ _ _ _ _ _ _ _ _ _ _ _ f_template_arguments _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_template_arguments end.
Definition CFunction_returned_value (x : data_CFunction) : (option data_CExpr) :=
  match x with make_CFunction _ _ _ _ _ _ _ _ _ _ _ _ _ f_returned_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_returned_value end.
Definition CFunction_capabilities (x : data_CFunction) : (list data_CCapability) :=
  match x with make_CFunction _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_capabilities _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_capabilities end.
Definition CFunction_body_rejection (x : data_CFunction) : (option string) :=
  match x with make_CFunction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_body_rejection _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_body_rejection end.
Definition CFunction_written_effect (x : data_CFunction) : (option string) :=
  match x with make_CFunction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_written_effect _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_written_effect end.
Definition CFunction_hidden_state (x : data_CFunction) : (option string) :=
  match x with make_CFunction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_hidden_state _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_hidden_state end.
Definition CFunction_member_rejection (x : data_CFunction) : (option string) :=
  match x with make_CFunction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_member_rejection _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_member_rejection end.
Definition CFunction_dispatch (x : data_CFunction) : (option data_CDispatch) :=
  match x with make_CFunction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_dispatch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_dispatch end.
Definition CFunction_constructed (x : data_CFunction) : (option N) :=
  match x with make_CFunction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_constructed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_constructed end.
Definition CFunction_object_premises (x : data_CFunction) : (list data_CExpr) :=
  match x with make_CFunction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_object_premises _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_object_premises end.
Definition CFunction_destructed (x : data_CFunction) : (option N) :=
  match x with make_CFunction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_destructed _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_destructed end.
Definition CFunction_exposed_calls (x : data_CFunction) : (list data_CExposedCall) :=
  match x with make_CFunction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_exposed_calls _ _ _ _ _ _ _ _ _ _ _ _ _ => f_exposed_calls end.
Definition CFunction_unsafe_throwing (x : data_CFunction) : (list data_CExposedCall) :=
  match x with make_CFunction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_unsafe_throwing _ _ _ _ _ _ _ _ _ _ _ _ => f_unsafe_throwing end.
Definition CFunction_throwing_sites (x : data_CFunction) : (list data_CExposedCall) :=
  match x with make_CFunction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_throwing_sites _ _ _ _ _ _ _ _ _ _ _ => f_throwing_sites end.
Definition CFunction_initialized_members (x : data_CFunction) : (list bool) :=
  match x with make_CFunction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_initialized_members _ _ _ _ _ _ _ _ _ _ => f_initialized_members end.
Definition CFunction_loop_invariants (x : data_CFunction) : (list string) :=
  match x with make_CFunction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_loop_invariants _ _ _ _ _ _ _ _ _ => f_loop_invariants end.
Definition CFunction_path_contradictions (x : data_CFunction) : (list string) :=
  match x with make_CFunction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_path_contradictions _ _ _ _ _ _ _ _ => f_path_contradictions end.
Definition CFunction_path_splits (x : data_CFunction) : (list data_CSplitSubject) :=
  match x with make_CFunction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_path_splits _ _ _ _ _ _ _ => f_path_splits end.
Definition CFunction_unsafe_regions (x : data_CFunction) : (list string) :=
  match x with make_CFunction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_unsafe_regions _ _ _ _ _ _ => f_unsafe_regions end.
Definition CFunction_ghost_errors (x : data_CFunction) : (list data_CGhostError) :=
  match x with make_CFunction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_ghost_errors _ _ _ _ _ => f_ghost_errors end.
Definition CFunction_ghost_calls (x : data_CFunction) : (list data_CGhostCall) :=
  match x with make_CFunction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_ghost_calls _ _ _ _ => f_ghost_calls end.
Definition CFunction_library_models (x : data_CFunction) : (list N) :=
  match x with make_CFunction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_library_models _ _ _ => f_library_models end.
Definition CFunction_resource_program (x : data_CFunction) : bool :=
  match x with make_CFunction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_resource_program _ _ => f_resource_program end.
Definition CFunction_resource_refusal (x : data_CFunction) : bool :=
  match x with make_CFunction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_resource_refusal _ => f_resource_refusal end.
Definition CFunction_abi_snapshot (x : data_CFunction) : (option (list string)) :=
  match x with make_CFunction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_abi_snapshot => f_abi_snapshot end.

Definition Location_file (x : data_Location) : string :=
  match x with make_Location f_file _ _ => f_file end.
Definition Location_line (x : data_Location) : N :=
  match x with make_Location _ f_line _ => f_line end.
Definition Location_column (x : data_Location) : N :=
  match x with make_Location _ _ f_column => f_column end.

Definition ByteSpan_offset (x : data_ByteSpan) : N :=
  match x with make_ByteSpan f_offset _ => f_offset end.
Definition ByteSpan_length (x : data_ByteSpan) : N :=
  match x with make_ByteSpan _ f_length => f_length end.

Definition Range_begin (x : data_Range) : data_Location :=
  match x with make_Range f_begin _ => f_begin end.
Definition Range_span (x : data_Range) : data_ByteSpan :=
  match x with make_Range _ f_span => f_span end.

Definition Component_name (x : data_Component) : string :=
  match x with make_Component f_name _ _ => f_name end.
Definition Component_declaration (x : data_Component) : data_Location :=
  match x with make_Component _ f_declaration _ => f_declaration end.
Definition Component_accessible (x : data_Component) : bool :=
  match x with make_Component _ _ f_accessible => f_accessible end.

Definition LibraryCall_container (x : data_LibraryCall) : N :=
  match x with make_LibraryCall f_container _ _ => f_container end.
Definition LibraryCall_operation (x : data_LibraryCall) : N :=
  match x with make_LibraryCall _ f_operation _ => f_operation end.
Definition LibraryCall_projection (x : data_LibraryCall) : N :=
  match x with make_LibraryCall _ _ f_projection => f_projection end.

Definition VInt_width (x : data_VInt) : N :=
  match x with make_VInt f_width _ => f_width end.
Definition VInt_is_signed (x : data_VInt) : bool :=
  match x with make_VInt _ f_is_signed => f_is_signed end.




Definition VFloat_width (x : data_VFloat) : N :=
  match x with make_VFloat f_width => f_width end.

Definition VValue_projections (x : data_VValue) : (list data_VType) :=
  match x with make_VValue f_projections => f_projections end.

Definition VRefinement_name (x : data_VRefinement) : string :=
  match x with make_VRefinement f_name _ _ _ => f_name end.
Definition VRefinement_arguments (x : data_VRefinement) : (list Z) :=
  match x with make_VRefinement _ f_arguments _ _ => f_arguments end.
Definition VRefinement_f_identity (x : data_VRefinement) : string :=
  match x with make_VRefinement _ _ f_f_identity _ => f_f_identity end.
Definition VRefinement_bindings (x : data_VRefinement) : list data_BoundIndex :=
  match x with make_VRefinement _ _ _ bs => bs end.

Definition VEnumerator_name (x : data_VEnumerator) : string :=
  match x with make_VEnumerator f_name _ => f_name end.
Definition VEnumerator_value (x : data_VEnumerator) : Z :=
  match x with make_VEnumerator _ f_value => f_value end.

Definition VRepresentation_f_identity (x : data_VRepresentation) : string :=
  match x with make_VRepresentation f_f_identity _ _ _ _ _ => f_f_identity end.
Definition VRepresentation_name (x : data_VRepresentation) : string :=
  match x with make_VRepresentation _ f_name _ _ _ _ => f_name end.
Definition VRepresentation_enumerators (x : data_VRepresentation) : (list data_VEnumerator) :=
  match x with make_VRepresentation _ _ f_enumerators _ _ _ => f_enumerators end.
Definition VRepresentation_kind (x : data_VRepresentation) : N :=
  match x with make_VRepresentation _ _ _ f_kind _ _ => f_kind end.
Definition VRepresentation_components (x : data_VRepresentation) : (list data_Component) :=
  match x with make_VRepresentation _ _ _ _ f_components _ => f_components end.
Definition VRepresentation_rejection (x : data_VRepresentation) : string :=
  match x with make_VRepresentation _ _ _ _ _ f_rejection => f_rejection end.

Definition VType_node (x : data_VType) : data_VTypeNode :=
  match x with make_VType f_node _ _ => f_node end.
Definition VType_refinements (x : data_VType) : (list data_VRefinement) :=
  match x with make_VType _ f_refinements _ => f_refinements end.
Definition VType_representation (x : data_VType) : data_VRepresentation :=
  match x with make_VType _ _ f_representation => f_representation end.

Definition VPlaceRoot_kind (x : data_VPlaceRoot) : N :=
  match x with make_VPlaceRoot f_kind _ _ => f_kind end.
Definition VPlaceRoot_id (x : data_VPlaceRoot) : N :=
  match x with make_VPlaceRoot _ f_id _ => f_id end.
Definition VPlaceRoot_version (x : data_VPlaceRoot) : N :=
  match x with make_VPlaceRoot _ _ f_version => f_version end.

Definition VPlaceStep_kind (x : data_VPlaceStep) : N :=
  match x with make_VPlaceStep f_kind _ _ => f_kind end.
Definition VPlaceStep_index (x : data_VPlaceStep) : N :=
  match x with make_VPlaceStep _ f_index _ => f_index end.
Definition VPlaceStep_symbol (x : data_VPlaceStep) : N :=
  match x with make_VPlaceStep _ _ f_symbol => f_symbol end.

Definition VPlace_root (x : data_VPlace) : data_VPlaceRoot :=
  match x with make_VPlace f_root _ _ => f_root end.
Definition VPlace_path (x : data_VPlace) : (list data_VPlaceStep) :=
  match x with make_VPlace _ f_path _ => f_path end.
Definition VPlace_spelling (x : data_VPlace) : string :=
  match x with make_VPlace _ _ f_spelling => f_spelling end.

Definition VParameter_name (x : data_VParameter) : string :=
  match x with make_VParameter f_name _ _ => f_name end.
Definition VParameter_f_type (x : data_VParameter) : data_VType :=
  match x with make_VParameter _ f_f_type _ => f_f_type end.
Definition VParameter_passing (x : data_VParameter) : N :=
  match x with make_VParameter _ _ f_passing => f_passing end.

Definition VParameterRef_parameter (x : data_VParameterRef) : N :=
  match x with make_VParameterRef f_parameter _ => f_parameter end.
Definition VParameterRef_name (x : data_VParameterRef) : string :=
  match x with make_VParameterRef _ f_name => f_name end.

Definition VIntLiteral_value (x : data_VIntLiteral) : Z :=
  match x with make_VIntLiteral f_value => f_value end.

Definition VCallEffect_argument (x : data_VCallEffect) : N :=
  match x with make_VCallEffect f_argument _ _ => f_argument end.
Definition VCallEffect_version (x : data_VCallEffect) : N :=
  match x with make_VCallEffect _ f_version _ => f_version end.
Definition VCallEffect_declared (x : data_VCallEffect) : data_VType :=
  match x with make_VCallEffect _ _ f_declared => f_declared end.

Definition VCall_callee_usr (x : data_VCall) : string :=
  match x with make_VCall f_callee_usr _ _ _ _ _ _ _ _ => f_callee_usr end.
Definition VCall_callee_name (x : data_VCall) : string :=
  match x with make_VCall _ f_callee_name _ _ _ _ _ _ _ => f_callee_name end.
Definition VCall_arguments (x : data_VCall) : (list data_VExpr) :=
  match x with make_VCall _ _ f_arguments _ _ _ _ _ _ => f_arguments end.
Definition VCall_effects (x : data_VCall) : (list data_VCallEffect) :=
  match x with make_VCall _ _ _ f_effects _ _ _ _ _ => f_effects end.
Definition VCall_library (x : data_VCall) : (option data_LibraryCall) :=
  match x with make_VCall _ _ _ _ f_library _ _ _ _ => f_library end.
Definition VCall_validation (x : data_VCall) : (option string) :=
  match x with make_VCall _ _ _ _ _ f_validation _ _ _ => f_validation end.
Definition VCall_dispatch (x : data_VCall) : (list string) :=
  match x with make_VCall _ _ _ _ _ _ f_dispatch _ _ => f_dispatch end.
Definition VCall_formal_membership (x : data_VCall) : (option string) :=
  match x with make_VCall _ _ _ _ _ _ _ f_formal_membership _ => f_formal_membership end.
Definition VCall_dependent_equality (x : data_VCall) : bool :=
  match x with make_VCall _ _ _ _ _ _ _ _ f_dependent_equality => f_dependent_equality end.

Definition VBinary_op (x : data_VBinary) : N :=
  match x with make_VBinary f_op _ _ => f_op end.
Definition VBinary_operands (x : data_VBinary) : (list data_VExpr) :=
  match x with make_VBinary _ f_operands _ => f_operands end.
Definition VBinary_every_operand (x : data_VBinary) : bool :=
  match x with make_VBinary _ _ f_every_operand => f_every_operand end.

Definition VNegation_operands (x : data_VNegation) : (list data_VExpr) :=
  match x with make_VNegation f_operands => f_operands end.

Definition VConditional_operands (x : data_VConditional) : (list data_VExpr) :=
  match x with make_VConditional f_operands => f_operands end.

Definition VPlaceVersion_version (x : data_VPlaceVersion) : N :=
  match x with make_VPlaceVersion f_version _ _ _ => f_version end.
Definition VPlaceVersion_place (x : data_VPlaceVersion) : data_VPlace :=
  match x with make_VPlaceVersion _ f_place _ _ => f_place end.
Definition VPlaceVersion_operands (x : data_VPlaceVersion) : (list data_VExpr) :=
  match x with make_VPlaceVersion _ _ f_operands _ => f_operands end.
Definition VPlaceVersion_declared (x : data_VPlaceVersion) : data_VType :=
  match x with make_VPlaceVersion _ _ _ f_declared => f_declared end.

Definition VPlaceRef_version (x : data_VPlaceRef) : N :=
  match x with make_VPlaceRef f_version _ => f_version end.
Definition VPlaceRef_place (x : data_VPlaceRef) : data_VPlace :=
  match x with make_VPlaceRef _ f_place => f_place end.

Definition VLoop_loop (x : data_VLoop) : N :=
  match x with make_VLoop f_loop _ _ _ _ _ => f_loop end.
Definition VLoop_heads (x : data_VLoop) : (list N) :=
  match x with make_VLoop _ f_heads _ _ _ _ => f_heads end.
Definition VLoop_places (x : data_VLoop) : (list data_VPlace) :=
  match x with make_VLoop _ _ f_places _ _ _ => f_places end.
Definition VLoop_invariants (x : data_VLoop) : N :=
  match x with make_VLoop _ _ _ f_invariants _ _ => f_invariants end.
Definition VLoop_measures (x : data_VLoop) : N :=
  match x with make_VLoop _ _ _ _ f_measures _ => f_measures end.
Definition VLoop_operands (x : data_VLoop) : (list data_VExpr) :=
  match x with make_VLoop _ _ _ _ _ f_operands => f_operands end.

Definition VIterate_loop (x : data_VIterate) : N :=
  match x with make_VIterate f_loop _ => f_loop end.
Definition VIterate_operands (x : data_VIterate) : (list data_VExpr) :=
  match x with make_VIterate _ f_operands => f_operands end.

Definition VProjection_index (x : data_VProjection) : N :=
  match x with make_VProjection f_index _ => f_index end.
Definition VProjection_operands (x : data_VProjection) : (list data_VExpr) :=
  match x with make_VProjection _ f_operands => f_operands end.

Definition VElement_operands (x : data_VElement) : (list data_VExpr) :=
  match x with make_VElement f_operands => f_operands end.

Definition VFormalEquality_operand_type (x : data_VFormalEquality) : data_VType :=
  match x with make_VFormalEquality f_operand_type _ => f_operand_type end.
Definition VFormalEquality_operands (x : data_VFormalEquality) : (list data_VExpr) :=
  match x with make_VFormalEquality _ f_operands => f_operands end.

Definition VUniversal_binders (x : data_VUniversal) : (list data_VType) :=
  match x with make_VUniversal f_binders _ => f_binders end.
Definition VUniversal_body (x : data_VUniversal) : (list data_VExpr) :=
  match x with make_VUniversal _ f_body => f_body end.

Definition VImplication_operands (x : data_VImplication) : (list data_VExpr) :=
  match x with make_VImplication f_operands => f_operands end.

Definition VConnective_kind (x : data_VConnective) : N :=
  match x with make_VConnective f_kind _ => f_kind end.
Definition VConnective_operands (x : data_VConnective) : (list data_VExpr) :=
  match x with make_VConnective _ f_operands => f_operands end.

Definition VReturnState_operands (x : data_VReturnState) : (list data_VExpr) :=
  match x with make_VReturnState f_operands => f_operands end.

Definition VUnknownVersion_version (x : data_VUnknownVersion) : N :=
  match x with make_VUnknownVersion f_version _ _ _ _ => f_version end.
Definition VUnknownVersion_place (x : data_VUnknownVersion) : data_VPlace :=
  match x with make_VUnknownVersion _ f_place _ _ _ => f_place end.
Definition VUnknownVersion_value_type (x : data_VUnknownVersion) : data_VType :=
  match x with make_VUnknownVersion _ _ f_value_type _ _ => f_value_type end.
Definition VUnknownVersion_operands (x : data_VUnknownVersion) : (list data_VExpr) :=
  match x with make_VUnknownVersion _ _ _ f_operands _ => f_operands end.
Definition VUnknownVersion_confined (x : data_VUnknownVersion) : bool :=
  match x with make_VUnknownVersion _ _ _ _ f_confined => f_confined end.

Definition VElementBound_extent (x : data_VElementBound) : (list data_VExpr) :=
  match x with make_VElementBound f_extent _ => f_extent end.
Definition VElementBound_operands (x : data_VElementBound) : (list data_VExpr) :=
  match x with make_VElementBound _ f_operands => f_operands end.

Definition VPathContradiction_f_proof (x : data_VPathContradiction) : (option N) :=
  match x with make_VPathContradiction f_f_proof _ _ _ => f_f_proof end.
Definition VPathContradiction_evidence (x : data_VPathContradiction) : string :=
  match x with make_VPathContradiction _ f_evidence _ _ => f_evidence end.
Definition VPathContradiction_operands (x : data_VPathContradiction) : (list data_VExpr) :=
  match x with make_VPathContradiction _ _ f_operands _ => f_operands end.
Definition VPathContradiction_omitted (x : data_VPathContradiction) : (option string) :=
  match x with make_VPathContradiction _ _ _ f_omitted => f_omitted end.

Definition VCaseArm_descriptor (x : data_VCaseArm) : (option N) :=
  match x with make_VCaseArm f_descriptor _ _ => f_descriptor end.
Definition VCaseArm_label (x : data_VCaseArm) : string :=
  match x with make_VCaseArm _ f_label _ => f_label end.
Definition VCaseArm_location (x : data_VCaseArm) : data_Location :=
  match x with make_VCaseArm _ _ f_location => f_location end.

Definition VCaseSplit_product (x : data_VCaseSplit) : bool :=
  match x with make_VCaseSplit f_product _ _ _ _ => f_product end.
Definition VCaseSplit_residual (x : data_VCaseSplit) : bool :=
  match x with make_VCaseSplit _ f_residual _ _ _ => f_residual end.
Definition VCaseSplit_discriminators (x : data_VCaseSplit) : N :=
  match x with make_VCaseSplit _ _ f_discriminators _ _ => f_discriminators end.
Definition VCaseSplit_arms (x : data_VCaseSplit) : (list data_VCaseArm) :=
  match x with make_VCaseSplit _ _ _ f_arms _ => f_arms end.
Definition VCaseSplit_operands (x : data_VCaseSplit) : (list data_VExpr) :=
  match x with make_VCaseSplit _ _ _ _ f_operands => f_operands end.

Definition VUnsafeRegion_operands (x : data_VUnsafeRegion) : (list data_VExpr) :=
  match x with make_VUnsafeRegion f_operands => f_operands end.

Definition VMinus_operands (x : data_VMinus) : (list data_VExpr) :=
  match x with make_VMinus f_operands => f_operands end.

Definition VConversion_operands (x : data_VConversion) : (list data_VExpr) :=
  match x with make_VConversion f_operands _ _ _ => f_operands end.
Definition VConversion_written (x : data_VConversion) : bool :=
  match x with make_VConversion _ f_written _ _ => f_written end.
Definition VConversion_stored (x : data_VConversion) : bool :=
  match x with make_VConversion _ _ f_stored _ => f_stored end.
Definition VConversion_enumerated (x : data_VConversion) : bool :=
  match x with make_VConversion _ _ _ f_enumerated => f_enumerated end.

Definition VAggregate_operands (x : data_VAggregate) : (list data_VExpr) :=
  match x with make_VAggregate f_operands => f_operands end.

Definition VExceptionalExit_operands (x : data_VExceptionalExit) : (list data_VExpr) :=
  match x with make_VExceptionalExit f_operands => f_operands end.

Definition VExceptionalEdge_operands (x : data_VExceptionalEdge) : (list data_VExpr) :=
  match x with make_VExceptionalEdge f_operands => f_operands end.

Definition VExistential_binders (x : data_VExistential) : (list data_VType) :=
  match x with make_VExistential f_binders _ => f_binders end.
Definition VExistential_body (x : data_VExistential) : (list data_VExpr) :=
  match x with make_VExistential _ f_body => f_body end.

Definition VInitializedRead_operands (x : data_VInitializedRead) : (list data_VExpr) :=
  match x with make_VInitializedRead f_operands _ => f_operands end.
Definition VInitializedRead_site (x : data_VInitializedRead) : N :=
  match x with make_VInitializedRead _ f_site => f_site end.

Definition VEntryValue_operands (x : data_VEntryValue) : (list data_VExpr) :=
  match x with make_VEntryValue f_operands => f_operands end.

Definition VFloating_op (x : data_VFloating) : N :=
  match x with make_VFloating f_op _ _ => f_op end.
Definition VFloating_bits (x : data_VFloating) : N :=
  match x with make_VFloating _ f_bits _ => f_bits end.
Definition VFloating_operands (x : data_VFloating) : (list data_VExpr) :=
  match x with make_VFloating _ _ f_operands => f_operands end.

Definition VExpr_id_value (x : data_VExpr) : N :=
  match x with make_VExpr f_id_value _ _ _ => f_id_value end.
Definition VExpr_f_type (x : data_VExpr) : data_VType :=
  match x with make_VExpr _ f_f_type _ _ => f_f_type end.
Definition VExpr_provenance_range (x : data_VExpr) : data_Range :=
  match x with make_VExpr _ _ f_provenance_range _ => f_provenance_range end.
Definition VExpr_node (x : data_VExpr) : data_VExprNode :=
  match x with make_VExpr _ _ _ f_node => f_node end.

Definition VCapability_kind (x : data_VCapability) : N :=
  match x with make_VCapability f_kind _ _ _ _ _ _ => f_kind end.
Definition VCapability_origin (x : data_VCapability) : N :=
  match x with make_VCapability _ f_origin _ _ _ _ _ => f_origin end.
Definition VCapability_place (x : data_VCapability) : data_VPlace :=
  match x with make_VCapability _ _ f_place _ _ _ _ => f_place end.
Definition VCapability_extent (x : data_VCapability) : (list data_VExpr) :=
  match x with make_VCapability _ _ _ f_extent _ _ _ => f_extent end.
Definition VCapability_nullable (x : data_VCapability) : bool :=
  match x with make_VCapability _ _ _ _ f_nullable _ _ => f_nullable end.
Definition VCapability_location (x : data_VCapability) : data_Location :=
  match x with make_VCapability _ _ _ _ _ f_location _ => f_location end.
Definition VCapability_trusted_law (x : data_VCapability) : string :=
  match x with make_VCapability _ _ _ _ _ _ f_trusted_law => f_trusted_law end.

Definition VContract_preconditions (x : data_VContract) : (list data_VExpr) :=
  match x with make_VContract f_preconditions _ _ _ _ _ => f_preconditions end.
Definition VContract_capabilities (x : data_VContract) : (list data_VCapability) :=
  match x with make_VContract _ f_capabilities _ _ _ _ => f_capabilities end.
Definition VContract_postcondition (x : data_VContract) : data_VExpr :=
  match x with make_VContract _ _ f_postcondition _ _ _ => f_postcondition end.
Definition VContract_range (x : data_VContract) : data_Range :=
  match x with make_VContract _ _ _ f_range _ _ => f_range end.
Definition VContract_measures (x : data_VContract) : (list data_VExpr) :=
  match x with make_VContract _ _ _ _ f_measures _ => f_measures end.
Definition VContract_measure_range (x : data_VContract) : data_Range :=
  match x with make_VContract _ _ _ _ _ f_measure_range => f_measure_range end.

Definition VDispatch_f_abstract (x : data_VDispatch) : bool :=
  match x with make_VDispatch f_f_abstract _ _ _ => f_f_abstract end.
Definition VDispatch_overridden (x : data_VDispatch) : (list string) :=
  match x with make_VDispatch _ f_overridden _ _ => f_overridden end.
Definition VDispatch_receiver (x : data_VDispatch) : N :=
  match x with make_VDispatch _ _ f_receiver _ => f_receiver end.
Definition VDispatch_receiver_maps (x : data_VDispatch) : (list (option (list N))) :=
  match x with make_VDispatch _ _ _ f_receiver_maps => f_receiver_maps end.

Definition VFunction_id_value (x : data_VFunction) : N :=
  match x with make_VFunction f_id_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_id_value end.
Definition VFunction_symbol_usr (x : data_VFunction) : string :=
  match x with make_VFunction _ f_symbol_usr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_symbol_usr end.
Definition VFunction_qualified_name (x : data_VFunction) : string :=
  match x with make_VFunction _ _ f_qualified_name _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_qualified_name end.
Definition VFunction_parameters (x : data_VFunction) : (list data_VParameter) :=
  match x with make_VFunction _ _ _ f_parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_parameters end.
Definition VFunction_result (x : data_VFunction) : data_VType :=
  match x with make_VFunction _ _ _ _ f_result _ _ _ _ _ _ _ _ _ _ _ _ _ => f_result end.
Definition VFunction_purity (x : data_VFunction) : N :=
  match x with make_VFunction _ _ _ _ _ f_purity _ _ _ _ _ _ _ _ _ _ _ _ => f_purity end.
Definition VFunction_contract (x : data_VFunction) : (option data_VContract) :=
  match x with make_VFunction _ _ _ _ _ _ f_contract _ _ _ _ _ _ _ _ _ _ _ => f_contract end.
Definition VFunction_redeclared_contracts (x : data_VFunction) : (list data_VContract) :=
  match x with make_VFunction _ _ _ _ _ _ _ f_redeclared_contracts _ _ _ _ _ _ _ _ _ _ => f_redeclared_contracts end.
Definition VFunction_returned_value (x : data_VFunction) : (option data_VExpr) :=
  match x with make_VFunction _ _ _ _ _ _ _ _ f_returned_value _ _ _ _ _ _ _ _ _ => f_returned_value end.
Definition VFunction_f_definition (x : data_VFunction) : (option data_VExpr) :=
  match x with make_VFunction _ _ _ _ _ _ _ _ _ f_f_definition _ _ _ _ _ _ _ _ => f_f_definition end.
Definition VFunction_dispatch (x : data_VFunction) : (option data_VDispatch) :=
  match x with make_VFunction _ _ _ _ _ _ _ _ _ _ f_dispatch _ _ _ _ _ _ _ => f_dispatch end.
Definition VFunction_constructed (x : data_VFunction) : (option N) :=
  match x with make_VFunction _ _ _ _ _ _ _ _ _ _ _ f_constructed _ _ _ _ _ _ => f_constructed end.
Definition VFunction_object_premises (x : data_VFunction) : (list data_VExpr) :=
  match x with make_VFunction _ _ _ _ _ _ _ _ _ _ _ _ f_object_premises _ _ _ _ _ => f_object_premises end.
Definition VFunction_defined_elsewhere (x : data_VFunction) : bool :=
  match x with make_VFunction _ _ _ _ _ _ _ _ _ _ _ _ _ f_defined_elsewhere _ _ _ _ => f_defined_elsewhere end.
Definition VFunction_external_linkage (x : data_VFunction) : bool :=
  match x with make_VFunction _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_external_linkage _ _ _ => f_external_linkage end.
Definition VFunction_linkage_name (x : data_VFunction) : string :=
  match x with make_VFunction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_linkage_name _ _ => f_linkage_name end.
Definition VFunction_library_models (x : data_VFunction) : (list N) :=
  match x with make_VFunction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_library_models _ => f_library_models end.
Definition VFunction_range (x : data_VFunction) : data_Range :=
  match x with make_VFunction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_range => f_range end.

Definition VLaw_id_value (x : data_VLaw) : N :=
  match x with make_VLaw f_id_value _ _ _ _ _ _ _ _ _ => f_id_value end.
Definition VLaw_name (x : data_VLaw) : string :=
  match x with make_VLaw _ f_name _ _ _ _ _ _ _ _ => f_name end.
Definition VLaw_parameters (x : data_VLaw) : (list data_VParameter) :=
  match x with make_VLaw _ _ f_parameters _ _ _ _ _ _ _ => f_parameters end.
Definition VLaw_proposition (x : data_VLaw) : data_VExpr :=
  match x with make_VLaw _ _ _ f_proposition _ _ _ _ _ _ => f_proposition end.
Definition VLaw_premise (x : data_VLaw) : (option data_VExpr) :=
  match x with make_VLaw _ _ _ _ f_premise _ _ _ _ _ => f_premise end.
Definition VLaw_range (x : data_VLaw) : data_Range :=
  match x with make_VLaw _ _ _ _ _ f_range _ _ _ _ => f_range end.
Definition VLaw_proposition_range (x : data_VLaw) : data_Range :=
  match x with make_VLaw _ _ _ _ _ _ f_proposition_range _ _ _ => f_proposition_range end.
Definition VLaw_premise_range (x : data_VLaw) : data_Range :=
  match x with make_VLaw _ _ _ _ _ _ _ f_premise_range _ _ => f_premise_range end.
Definition VLaw_trusted (x : data_VLaw) : bool :=
  match x with make_VLaw _ _ _ _ _ _ _ _ f_trusted _ => f_trusted end.
Definition VLaw_dependent_parameters (x : data_VLaw) : (list data_VExpr) :=
  match x with make_VLaw _ _ _ _ _ _ _ _ _ f_dependent_parameters => f_dependent_parameters end.

Definition VMemoryAssumption_name (x : data_VMemoryAssumption) : string :=
  match x with make_VMemoryAssumption f_name _ _ _ _ _ => f_name end.
Definition VMemoryAssumption_parameters (x : data_VMemoryAssumption) : (list data_VParameter) :=
  match x with make_VMemoryAssumption _ f_parameters _ _ _ _ => f_parameters end.
Definition VMemoryAssumption_premise (x : data_VMemoryAssumption) : (option data_VExpr) :=
  match x with make_VMemoryAssumption _ _ f_premise _ _ _ => f_premise end.
Definition VMemoryAssumption_capabilities (x : data_VMemoryAssumption) : (list data_VCapability) :=
  match x with make_VMemoryAssumption _ _ _ f_capabilities _ _ => f_capabilities end.
Definition VMemoryAssumption_range (x : data_VMemoryAssumption) : data_Range :=
  match x with make_VMemoryAssumption _ _ _ _ f_range _ => f_range end.
Definition VMemoryAssumption_dependent_parameters (x : data_VMemoryAssumption) : (list data_VExpr) :=
  match x with make_VMemoryAssumption _ _ _ _ _ f_dependent_parameters => f_dependent_parameters end.

Definition VProofRef_proof_value (x : data_VProofRef) : N :=
  match x with make_VProofRef f_proof_value => f_proof_value end.

Definition VHypothesisRef_assumption (x : data_VHypothesisRef) : N :=
  match x with make_VHypothesisRef f_assumption => f_assumption end.

Definition VTrustedLawRef_law_value (x : data_VTrustedLawRef) : N :=
  match x with make_VTrustedLawRef f_law_value => f_law_value end.

Definition VLawRef_law_value (x : data_VLawRef) : N :=
  match x with make_VLawRef f_law_value => f_law_value end.

Definition VReference_node (x : data_VReference) : data_VRefNode :=
  match x with make_VReference f_node _ => f_node end.
Definition VReference_name (x : data_VReference) : string :=
  match x with make_VReference _ f_name => f_name end.


Definition VExactStep_evidence (x : data_VExactStep) : data_VReference :=
  match x with make_VExactStep f_evidence _ => f_evidence end.
Definition VExactStep_arguments (x : data_VExactStep) : (list data_VExpr) :=
  match x with make_VExactStep _ f_arguments => f_arguments end.

Definition VApplyStep_evidence (x : data_VApplyStep) : data_VReference :=
  match x with make_VApplyStep f_evidence _ => f_evidence end.
Definition VApplyStep_arguments (x : data_VApplyStep) : (list data_VExpr) :=
  match x with make_VApplyStep _ f_arguments => f_arguments end.

Definition VAssumeStep_name (x : data_VAssumeStep) : string :=
  match x with make_VAssumeStep f_name _ => f_name end.
Definition VAssumeStep_proposition (x : data_VAssumeStep) : data_VExpr :=
  match x with make_VAssumeStep _ f_proposition => f_proposition end.

Definition VRewriteStep_evidence (x : data_VRewriteStep) : data_VReference :=
  match x with make_VRewriteStep f_evidence _ => f_evidence end.
Definition VRewriteStep_arguments (x : data_VRewriteStep) : (list data_VExpr) :=
  match x with make_VRewriteStep _ f_arguments => f_arguments end.

Definition VContradictionStep_evidence (x : data_VContradictionStep) : data_VReference :=
  match x with make_VContradictionStep f_evidence _ => f_evidence end.
Definition VContradictionStep_arguments (x : data_VContradictionStep) : (list data_VExpr) :=
  match x with make_VContradictionStep _ f_arguments => f_arguments end.

Definition VProofCaseArm_descriptor (x : data_VProofCaseArm) : (option N) :=
  match x with make_VProofCaseArm f_descriptor _ _ _ _ => f_descriptor end.
Definition VProofCaseArm_label (x : data_VProofCaseArm) : string :=
  match x with make_VProofCaseArm _ f_label _ _ _ => f_label end.
Definition VProofCaseArm_omitted (x : data_VProofCaseArm) : bool :=
  match x with make_VProofCaseArm _ _ f_omitted _ _ => f_omitted end.
Definition VProofCaseArm_steps (x : data_VProofCaseArm) : (list data_VProofStep) :=
  match x with make_VProofCaseArm _ _ _ f_steps _ => f_steps end.
Definition VProofCaseArm_location (x : data_VProofCaseArm) : data_Location :=
  match x with make_VProofCaseArm _ _ _ _ f_location => f_location end.

Definition VCasesStep_subject (x : data_VCasesStep) : data_VExpr :=
  match x with make_VCasesStep f_subject _ => f_subject end.
Definition VCasesStep_arms (x : data_VCasesStep) : (list data_VProofCaseArm) :=
  match x with make_VCasesStep _ f_arms => f_arms end.

Definition VProductStep_subject (x : data_VProductStep) : data_VExpr :=
  match x with make_VProductStep f_subject _ => f_subject end.
Definition VProductStep_steps (x : data_VProductStep) : (list data_VProofStep) :=
  match x with make_VProductStep _ f_steps => f_steps end.

Definition VInductionStep_level (x : data_VInductionStep) : N :=
  match x with make_VInductionStep f_level _ _ _ _ _ _ _ => f_level end.
Definition VInductionStep_subject (x : data_VInductionStep) : string :=
  match x with make_VInductionStep _ f_subject _ _ _ _ _ _ => f_subject end.
Definition VInductionStep_f_type (x : data_VInductionStep) : data_VType :=
  match x with make_VInductionStep _ _ f_f_type _ _ _ _ _ => f_f_type end.
Definition VInductionStep_automatic (x : data_VInductionStep) : bool :=
  match x with make_VInductionStep _ _ _ f_automatic _ _ _ _ => f_automatic end.
Definition VInductionStep_zero (x : data_VInductionStep) : (list data_VProofStep) :=
  match x with make_VInductionStep _ _ _ _ f_zero _ _ _ => f_zero end.
Definition VInductionStep_successor (x : data_VInductionStep) : (list data_VProofStep) :=
  match x with make_VInductionStep _ _ _ _ _ f_successor _ _ => f_successor end.
Definition VInductionStep_zero_location (x : data_VInductionStep) : data_Location :=
  match x with make_VInductionStep _ _ _ _ _ _ f_zero_location _ => f_zero_location end.
Definition VInductionStep_successor_location (x : data_VInductionStep) : data_Location :=
  match x with make_VInductionStep _ _ _ _ _ _ _ f_successor_location => f_successor_location end.

Definition VLetStep_name (x : data_VLetStep) : string :=
  match x with make_VLetStep f_name _ _ _ _ => f_name end.
Definition VLetStep_proposition (x : data_VLetStep) : data_VExpr :=
  match x with make_VLetStep _ f_proposition _ _ _ => f_proposition end.
Definition VLetStep_evidence (x : data_VLetStep) : (option data_VReference) :=
  match x with make_VLetStep _ _ f_evidence _ _ => f_evidence end.
Definition VLetStep_arguments (x : data_VLetStep) : (list data_VExpr) :=
  match x with make_VLetStep _ _ _ f_arguments _ => f_arguments end.
Definition VLetStep_body (x : data_VLetStep) : (list data_VProofStep) :=
  match x with make_VLetStep _ _ _ _ f_body => f_body end.

Definition VProofStep_node (x : data_VProofStep) : data_VStepNode :=
  match x with make_VProofStep f_node _ => f_node end.
Definition VProofStep_location (x : data_VProofStep) : data_Location :=
  match x with make_VProofStep _ f_location => f_location end.

Definition VProof_id_value (x : data_VProof) : N :=
  match x with make_VProof f_id_value _ _ _ _ _ _ _ => f_id_value end.
Definition VProof_name (x : data_VProof) : string :=
  match x with make_VProof _ f_name _ _ _ _ _ _ => f_name end.
Definition VProof_law (x : data_VProof) : (option N) :=
  match x with make_VProof _ _ f_law _ _ _ _ _ => f_law end.
Definition VProof_parameters (x : data_VProof) : (list data_VParameter) :=
  match x with make_VProof _ _ _ f_parameters _ _ _ _ => f_parameters end.
Definition VProof_proposition (x : data_VProof) : data_VExpr :=
  match x with make_VProof _ _ _ _ f_proposition _ _ _ => f_proposition end.
Definition VProof_steps (x : data_VProof) : (list data_VProofStep) :=
  match x with make_VProof _ _ _ _ _ f_steps _ _ => f_steps end.
Definition VProof_range (x : data_VProof) : data_Range :=
  match x with make_VProof _ _ _ _ _ _ f_range _ => f_range end.
Definition VProof_dependent_parameters (x : data_VProof) : (list data_VExpr) :=
  match x with make_VProof _ _ _ _ _ _ _ f_dependent_parameters => f_dependent_parameters end.

Definition VRefinementDecl_name (x : data_VRefinementDecl) : string :=
  match x with make_VRefinementDecl f_name _ _ _ _ _ _ => f_name end.
Definition VRefinementDecl_base (x : data_VRefinementDecl) : data_VType :=
  match x with make_VRefinementDecl _ f_base _ _ _ _ _ => f_base end.
Definition VRefinementDecl_indices (x : data_VRefinementDecl) : (list data_VParameter) :=
  match x with make_VRefinementDecl _ _ f_indices _ _ _ _ => f_indices end.
Definition VRefinementDecl_predicate (x : data_VRefinementDecl) : data_VExpr :=
  match x with make_VRefinementDecl _ _ _ f_predicate _ _ _ => f_predicate end.
Definition VRefinementDecl_range (x : data_VRefinementDecl) : data_Range :=
  match x with make_VRefinementDecl _ _ _ _ f_range _ _ => f_range end.
Definition VRefinementDecl_predicate_range (x : data_VRefinementDecl) : data_Range :=
  match x with make_VRefinementDecl _ _ _ _ _ f_predicate_range _ => f_predicate_range end.
Definition VRefinementDecl_f_identity (x : data_VRefinementDecl) : string :=
  match x with make_VRefinementDecl _ _ _ _ _ _ f_f_identity => f_f_identity end.

Definition VModule_functions (x : data_VModule) : (list data_VFunction) :=
  match x with make_VModule f_functions _ _ _ _ => f_functions end.
Definition VModule_laws (x : data_VModule) : (list data_VLaw) :=
  match x with make_VModule _ f_laws _ _ _ => f_laws end.
Definition VModule_memory_assumptions (x : data_VModule) : (list data_VMemoryAssumption) :=
  match x with make_VModule _ _ f_memory_assumptions _ _ => f_memory_assumptions end.
Definition VModule_proofs (x : data_VModule) : (list data_VProof) :=
  match x with make_VModule _ _ _ f_proofs _ => f_proofs end.
Definition VModule_refinements (x : data_VModule) : (list data_VRefinementDecl) :=
  match x with make_VModule _ _ _ _ f_refinements => f_refinements end.

Definition KIntType_width (x : data_KIntType) : N :=
  match x with make_KIntType f_width _ => f_width end.
Definition KIntType_signedness (x : data_KIntType) : N :=
  match x with make_KIntType _ f_signedness => f_signedness end.

Definition KValueType_f_identity (x : data_KValueType) : string :=
  match x with make_KValueType f_f_identity _ => f_f_identity end.
Definition KValueType_projections (x : data_KValueType) : (list data_KType) :=
  match x with make_KValueType _ f_projections => f_projections end.

Definition KIndexedType_element (x : data_KIndexedType) : (list data_KType) :=
  match x with make_KIndexedType f_element _ => f_element end.
Definition KIndexedType_extent (x : data_KIndexedType) : Z :=
  match x with make_KIndexedType _ f_extent => f_extent end.

Definition KFloatType_format (x : data_KFloatType) : N :=
  match x with make_KFloatType f_format => f_format end.

Definition KType_node (x : data_KType) : data_KTypeNode :=
  match x with make_KType f_node => f_node end.

Definition KVar_index_value (x : data_KVar) : N :=
  match x with make_KVar f_index_value => f_index_value end.

Definition KLiteral_f_type (x : data_KLiteral) : data_KIntType :=
  match x with make_KLiteral f_f_type _ => f_f_type end.
Definition KLiteral_value (x : data_KLiteral) : Z :=
  match x with make_KLiteral _ f_value => f_value end.

Definition KCall_callee_value (x : data_KCall) : N :=
  match x with make_KCall f_callee_value _ => f_callee_value end.
Definition KCall_arguments (x : data_KCall) : (list data_KTerm) :=
  match x with make_KCall _ f_arguments => f_arguments end.

Definition KPrim_op (x : data_KPrim) : N :=
  match x with make_KPrim f_op _ _ => f_op end.
Definition KPrim_f_type (x : data_KPrim) : data_KIntType :=
  match x with make_KPrim _ f_f_type _ => f_f_type end.
Definition KPrim_arguments (x : data_KPrim) : (list data_KTerm) :=
  match x with make_KPrim _ _ f_arguments => f_arguments end.

Definition KProjection_domain (x : data_KProjection) : data_KType :=
  match x with make_KProjection f_domain _ _ => f_domain end.
Definition KProjection_index (x : data_KProjection) : N :=
  match x with make_KProjection _ f_index _ => f_index end.
Definition KProjection_arguments (x : data_KProjection) : (list data_KTerm) :=
  match x with make_KProjection _ _ f_arguments => f_arguments end.

Definition KElement_domain (x : data_KElement) : data_KType :=
  match x with make_KElement f_domain _ => f_domain end.
Definition KElement_arguments (x : data_KElement) : (list data_KTerm) :=
  match x with make_KElement _ f_arguments => f_arguments end.

Definition KFloatLiteral_format (x : data_KFloatLiteral) : N :=
  match x with make_KFloatLiteral f_format _ => f_format end.
Definition KFloatLiteral_bits (x : data_KFloatLiteral) : N :=
  match x with make_KFloatLiteral _ f_bits => f_bits end.

Definition KFloatPrim_op (x : data_KFloatPrim) : N :=
  match x with make_KFloatPrim f_op _ _ => f_op end.
Definition KFloatPrim_f_type (x : data_KFloatPrim) : data_KType :=
  match x with make_KFloatPrim _ f_f_type _ => f_f_type end.
Definition KFloatPrim_arguments (x : data_KFloatPrim) : (list data_KTerm) :=
  match x with make_KFloatPrim _ _ f_arguments => f_arguments end.

Definition KTerm_node (x : data_KTerm) : data_KTermNode :=
  match x with make_KTerm f_node => f_node end.

Definition KEq_f_type (x : data_KEq) : data_KType :=
  match x with make_KEq f_f_type _ _ => f_f_type end.
Definition KEq_lhs (x : data_KEq) : data_KTerm :=
  match x with make_KEq _ f_lhs _ => f_lhs end.
Definition KEq_rhs (x : data_KEq) : data_KTerm :=
  match x with make_KEq _ _ f_rhs => f_rhs end.

Definition KForall_binder (x : data_KForall) : data_KType :=
  match x with make_KForall f_binder _ => f_binder end.
Definition KForall_body (x : data_KForall) : data_KProp :=
  match x with make_KForall _ f_body => f_body end.

Definition KImplies_premise (x : data_KImplies) : data_KProp :=
  match x with make_KImplies f_premise _ => f_premise end.
Definition KImplies_conclusion (x : data_KImplies) : data_KProp :=
  match x with make_KImplies _ f_conclusion => f_conclusion end.

Definition KAnd_left (x : data_KAnd) : data_KProp :=
  match x with make_KAnd f_left _ => f_left end.
Definition KAnd_right (x : data_KAnd) : data_KProp :=
  match x with make_KAnd _ f_right => f_right end.

Definition KOr_left (x : data_KOr) : data_KProp :=
  match x with make_KOr f_left _ => f_left end.
Definition KOr_right (x : data_KOr) : data_KProp :=
  match x with make_KOr _ f_right => f_right end.


Definition KExists_binder (x : data_KExists) : data_KType :=
  match x with make_KExists f_binder _ => f_binder end.
Definition KExists_body (x : data_KExists) : data_KProp :=
  match x with make_KExists _ f_body => f_body end.

Definition KProp_node (x : data_KProp) : data_KPropNode :=
  match x with make_KProp f_node => f_node end.

Definition KFarkas_multipliers (x : data_KFarkas) : (list data_Coefficient) :=
  match x with make_KFarkas f_multipliers => f_multipliers end.

Definition KSplit_terms (x : data_KSplit) : (list data_Coefficient) :=
  match x with make_KSplit f_terms _ _ _ => f_terms end.
Definition KSplit_constant (x : data_KSplit) : Z :=
  match x with make_KSplit _ f_constant _ _ => f_constant end.
Definition KSplit_at_most_zero (x : data_KSplit) : data_KCertificate :=
  match x with make_KSplit _ _ f_at_most_zero _ => f_at_most_zero end.
Definition KSplit_at_least_one (x : data_KSplit) : data_KCertificate :=
  match x with make_KSplit _ _ _ f_at_least_one => f_at_least_one end.

Definition KDisjunctionCases_disjunction (x : data_KDisjunctionCases) : N :=
  match x with make_KDisjunctionCases f_disjunction _ _ => f_disjunction end.
Definition KDisjunctionCases_first (x : data_KDisjunctionCases) : data_KCertificate :=
  match x with make_KDisjunctionCases _ f_first _ => f_first end.
Definition KDisjunctionCases_second (x : data_KDisjunctionCases) : data_KCertificate :=
  match x with make_KDisjunctionCases _ _ f_second => f_second end.

Definition KCertificate_node (x : data_KCertificate) : data_KCertNode :=
  match x with make_KCertificate f_node => f_node end.


Definition KAllI_binder (x : data_KAllI) : data_KType :=
  match x with make_KAllI f_binder _ => f_binder end.
Definition KAllI_body (x : data_KAllI) : data_KProof :=
  match x with make_KAllI _ f_body => f_body end.

Definition KAllE_quantified (x : data_KAllE) : data_KProp :=
  match x with make_KAllE f_quantified _ _ => f_quantified end.
Definition KAllE_evidence (x : data_KAllE) : data_KProof :=
  match x with make_KAllE _ f_evidence _ => f_evidence end.
Definition KAllE_argument (x : data_KAllE) : data_KTerm :=
  match x with make_KAllE _ _ f_argument => f_argument end.

Definition KHyp_index_value (x : data_KHyp) : N :=
  match x with make_KHyp f_index_value => f_index_value end.

Definition KImpI_premise (x : data_KImpI) : data_KProp :=
  match x with make_KImpI f_premise _ => f_premise end.
Definition KImpI_body (x : data_KImpI) : data_KProof :=
  match x with make_KImpI _ f_body => f_body end.

Definition KImpE_implication (x : data_KImpE) : data_KProp :=
  match x with make_KImpE f_implication _ _ => f_implication end.
Definition KImpE_evidence (x : data_KImpE) : data_KProof :=
  match x with make_KImpE _ f_evidence _ => f_evidence end.
Definition KImpE_premise (x : data_KImpE) : data_KProof :=
  match x with make_KImpE _ _ f_premise => f_premise end.

Definition KEqE_f_type (x : data_KEqE) : data_KType :=
  match x with make_KEqE f_f_type _ _ _ _ _ => f_f_type end.
Definition KEqE_lhs (x : data_KEqE) : data_KTerm :=
  match x with make_KEqE _ f_lhs _ _ _ _ => f_lhs end.
Definition KEqE_rhs (x : data_KEqE) : data_KTerm :=
  match x with make_KEqE _ _ f_rhs _ _ _ => f_rhs end.
Definition KEqE_motive (x : data_KEqE) : data_KProp :=
  match x with make_KEqE _ _ _ f_motive _ _ => f_motive end.
Definition KEqE_equality (x : data_KEqE) : data_KProof :=
  match x with make_KEqE _ _ _ _ f_equality _ => f_equality end.
Definition KEqE_evidence (x : data_KEqE) : data_KProof :=
  match x with make_KEqE _ _ _ _ _ f_evidence => f_evidence end.

Definition KCondE_f_type (x : data_KCondE) : data_KType :=
  match x with make_KCondE f_f_type _ _ _ _ _ _ => f_f_type end.
Definition KCondE_condition (x : data_KCondE) : data_KTerm :=
  match x with make_KCondE _ f_condition _ _ _ _ _ => f_condition end.
Definition KCondE_when_true (x : data_KCondE) : data_KTerm :=
  match x with make_KCondE _ _ f_when_true _ _ _ _ => f_when_true end.
Definition KCondE_when_false (x : data_KCondE) : data_KTerm :=
  match x with make_KCondE _ _ _ f_when_false _ _ _ => f_when_false end.
Definition KCondE_motive (x : data_KCondE) : data_KProp :=
  match x with make_KCondE _ _ _ _ f_motive _ _ => f_motive end.
Definition KCondE_true_case (x : data_KCondE) : data_KProof :=
  match x with make_KCondE _ _ _ _ _ f_true_case _ => f_true_case end.
Definition KCondE_false_case (x : data_KCondE) : data_KProof :=
  match x with make_KCondE _ _ _ _ _ _ f_false_case => f_false_case end.

Definition KArithmeticFact_proposition (x : data_KArithmeticFact) : data_KProp :=
  match x with make_KArithmeticFact f_proposition _ => f_proposition end.
Definition KArithmeticFact_evidence (x : data_KArithmeticFact) : data_KProof :=
  match x with make_KArithmeticFact _ f_evidence => f_evidence end.

Definition KLinear_facts (x : data_KLinear) : (list data_KArithmeticFact) :=
  match x with make_KLinear f_facts _ => f_facts end.
Definition KLinear_certificate (x : data_KLinear) : data_KCertificate :=
  match x with make_KLinear _ f_certificate => f_certificate end.

Definition KAndI_left (x : data_KAndI) : data_KProof :=
  match x with make_KAndI f_left _ => f_left end.
Definition KAndI_right (x : data_KAndI) : data_KProof :=
  match x with make_KAndI _ f_right => f_right end.

Definition KAndE_conjunction (x : data_KAndE) : data_KProp :=
  match x with make_KAndE f_conjunction _ _ => f_conjunction end.
Definition KAndE_evidence (x : data_KAndE) : data_KProof :=
  match x with make_KAndE _ f_evidence _ => f_evidence end.
Definition KAndE_right (x : data_KAndE) : bool :=
  match x with make_KAndE _ _ f_right => f_right end.

Definition KOrI_evidence (x : data_KOrI) : data_KProof :=
  match x with make_KOrI f_evidence _ => f_evidence end.
Definition KOrI_right (x : data_KOrI) : bool :=
  match x with make_KOrI _ f_right => f_right end.

Definition KOrE_disjunction (x : data_KOrE) : data_KProp :=
  match x with make_KOrE f_disjunction _ _ _ => f_disjunction end.
Definition KOrE_evidence (x : data_KOrE) : data_KProof :=
  match x with make_KOrE _ f_evidence _ _ => f_evidence end.
Definition KOrE_left_case (x : data_KOrE) : data_KProof :=
  match x with make_KOrE _ _ f_left_case _ => f_left_case end.
Definition KOrE_right_case (x : data_KOrE) : data_KProof :=
  match x with make_KOrE _ _ _ f_right_case => f_right_case end.

Definition KFalseE_evidence (x : data_KFalseE) : data_KProof :=
  match x with make_KFalseE f_evidence => f_evidence end.

Definition KInd_binder (x : data_KInd) : data_KType :=
  match x with make_KInd f_binder _ _ => f_binder end.
Definition KInd_base (x : data_KInd) : data_KProof :=
  match x with make_KInd _ f_base _ => f_base end.
Definition KInd_step (x : data_KInd) : data_KProof :=
  match x with make_KInd _ _ f_step => f_step end.

Definition KExI_binder (x : data_KExI) : data_KType :=
  match x with make_KExI f_binder _ _ _ => f_binder end.
Definition KExI_witness (x : data_KExI) : data_KTerm :=
  match x with make_KExI _ f_witness _ _ => f_witness end.
Definition KExI_body (x : data_KExI) : data_KProp :=
  match x with make_KExI _ _ f_body _ => f_body end.
Definition KExI_evidence (x : data_KExI) : data_KProof :=
  match x with make_KExI _ _ _ f_evidence => f_evidence end.

Definition KExE_existential (x : data_KExE) : data_KProp :=
  match x with make_KExE f_existential _ _ => f_existential end.
Definition KExE_evidence (x : data_KExE) : data_KProof :=
  match x with make_KExE _ f_evidence _ => f_evidence end.
Definition KExE_consequence (x : data_KExE) : data_KProof :=
  match x with make_KExE _ _ f_consequence => f_consequence end.

Definition KFloatFact_row (x : data_KFloatFact) : N :=
  match x with make_KFloatFact f_row _ => f_row end.
Definition KFloatFact_types (x : data_KFloatFact) : (list data_KType) :=
  match x with make_KFloatFact _ f_types => f_types end.

Definition KIntFact_row (x : data_KIntFact) : N :=
  match x with make_KIntFact f_row _ => f_row end.
Definition KIntFact_types (x : data_KIntFact) : (list data_KType) :=
  match x with make_KIntFact _ f_types => f_types end.

Definition KProof_node (x : data_KProof) : data_KProofNode :=
  match x with make_KProof f_node => f_node end.

Definition KDefinition_id_value (x : data_KDefinition) : N :=
  match x with make_KDefinition f_id_value _ _ _ _ => f_id_value end.
Definition KDefinition_name (x : data_KDefinition) : string :=
  match x with make_KDefinition _ f_name _ _ _ => f_name end.
Definition KDefinition_parameters (x : data_KDefinition) : (list data_KType) :=
  match x with make_KDefinition _ _ f_parameters _ _ => f_parameters end.
Definition KDefinition_result (x : data_KDefinition) : data_KType :=
  match x with make_KDefinition _ _ _ f_result _ => f_result end.
Definition KDefinition_body (x : data_KDefinition) : data_KTerm :=
  match x with make_KDefinition _ _ _ _ f_body => f_body end.

Definition OPremise_law_value (x : data_OPremise) : N :=
  match x with make_OPremise f_law_value _ _ _ _ _ => f_law_value end.
Definition OPremise_name (x : data_OPremise) : string :=
  match x with make_OPremise _ f_name _ _ _ _ => f_name end.
Definition OPremise_identity_digest (x : data_OPremise) : string :=
  match x with make_OPremise _ _ f_identity_digest _ _ _ => f_identity_digest end.
Definition OPremise_location (x : data_OPremise) : data_Location :=
  match x with make_OPremise _ _ _ f_location _ _ => f_location end.
Definition OPremise_proposition (x : data_OPremise) : data_KProp :=
  match x with make_OPremise _ _ _ _ f_proposition _ => f_proposition end.
Definition OPremise_direct (x : data_OPremise) : bool :=
  match x with make_OPremise _ _ _ _ _ f_direct => f_direct end.

Definition OProofUse_name (x : data_OProofUse) : string :=
  match x with make_OProofUse f_name _ => f_name end.
Definition OProofUse_location (x : data_OProofUse) : data_Location :=
  match x with make_OProofUse _ f_location => f_location end.

Definition OLawUse_name (x : data_OLawUse) : string :=
  match x with make_OLawUse f_name _ => f_name end.
Definition OLawUse_location (x : data_OLawUse) : data_Location :=
  match x with make_OLawUse _ f_location => f_location end.

Definition ORecordedLaw_law_value (x : data_ORecordedLaw) : N :=
  match x with make_ORecordedLaw law _ _ _ => law end.
Definition ORecordedLaw_source (x : data_ORecordedLaw) : string :=
  match x with make_ORecordedLaw _ source _ _ => source end.
Definition ORecordedLaw_assumptions (x : data_ORecordedLaw) : list data_OPremise :=
  match x with make_ORecordedLaw _ _ assumptions _ => assumptions end.
Definition ORecordedLaw_term (x : data_ORecordedLaw) : data_KProof :=
  match x with make_ORecordedLaw _ _ _ term => term end.

Definition OObligation_id_digest (x : data_OObligation) : string :=
  match x with make_OObligation f_id_digest _ _ _ _ _ _ _ _ _ _ _ _ _ => f_id_digest end.
Definition OObligation_origin (x : data_OObligation) : N :=
  match x with make_OObligation _ f_origin _ _ _ _ _ _ _ _ _ _ _ _ => f_origin end.
Definition OObligation_subject (x : data_OObligation) : string :=
  match x with make_OObligation _ _ f_subject _ _ _ _ _ _ _ _ _ _ _ => f_subject end.
Definition OObligation_law (x : data_OObligation) : (option N) :=
  match x with make_OObligation _ _ _ f_law _ _ _ _ _ _ _ _ _ _ => f_law end.
Definition OObligation_f_proof (x : data_OObligation) : (option N) :=
  match x with make_OObligation _ _ _ _ f_f_proof _ _ _ _ _ _ _ _ _ => f_f_proof end.
Definition OObligation_trusted (x : data_OObligation) : bool :=
  match x with make_OObligation _ _ _ _ _ f_trusted _ _ _ _ _ _ _ _ => f_trusted end.
Definition OObligation_goal (x : data_OObligation) : data_KProp :=
  match x with make_OObligation _ _ _ _ _ _ f_goal _ _ _ _ _ _ _ => f_goal end.
Definition OObligation_range (x : data_OObligation) : data_Range :=
  match x with make_OObligation _ _ _ _ _ _ _ f_range _ _ _ _ _ _ => f_range end.
Definition OObligation_evidence (x : data_OObligation) : (option data_KProof) :=
  match x with make_OObligation _ _ _ _ _ _ _ _ f_evidence _ _ _ _ _ => f_evidence end.
Definition OObligation_assumptions (x : data_OObligation) : (list data_OPremise) :=
  match x with make_OObligation _ _ _ _ _ _ _ _ _ f_assumptions _ _ _ _ => f_assumptions end.
Definition OObligation_uses (x : data_OObligation) : (list data_OUse) :=
  match x with make_OObligation _ _ _ _ _ _ _ _ _ _ f_uses _ _ _ => f_uses end.
Definition OObligation_refusal (x : data_OObligation) : (option string) :=
  match x with make_OObligation _ _ _ _ _ _ _ _ _ _ _ f_refusal _ _ => f_refusal end.
Definition OObligation_explanation (x : data_OObligation) : (list string) :=
  match x with make_OObligation _ _ _ _ _ _ _ _ _ _ _ _ f_explanation _ => f_explanation end.
Definition OObligation_binder_names (x : data_OObligation) : (list string) :=
  match x with make_OObligation _ _ _ _ _ _ _ _ _ _ _ _ _ f_binder_names => f_binder_names end.

Definition OPathClaim_obligation (x : data_OPathClaim) : N :=
  match x with make_OPathClaim f_obligation _ _ _ _ _ => f_obligation end.
Definition OPathClaim_f_proof (x : data_OPathClaim) : (option N) :=
  match x with make_OPathClaim _ f_f_proof _ _ _ _ => f_f_proof end.
Definition OPathClaim_evidence (x : data_OPathClaim) : string :=
  match x with make_OPathClaim _ _ f_evidence _ _ _ => f_evidence end.
Definition OPathClaim_arguments (x : data_OPathClaim) : (list data_KTerm) :=
  match x with make_OPathClaim _ _ _ f_arguments _ _ => f_arguments end.
Definition OPathClaim_argument_types (x : data_OPathClaim) : (list data_KType) :=
  match x with make_OPathClaim _ _ _ _ f_argument_types _ => f_argument_types end.
Definition OPathClaim_location (x : data_OPathClaim) : data_Location :=
  match x with make_OPathClaim _ _ _ _ _ f_location => f_location end.

Definition OWrittenProof_id_value (x : data_OWrittenProof) : N :=
  match x with make_OWrittenProof f_id_value _ _ _ _ _ _ _ _ => f_id_value end.
Definition OWrittenProof_name (x : data_OWrittenProof) : string :=
  match x with make_OWrittenProof _ f_name _ _ _ _ _ _ _ => f_name end.
Definition OWrittenProof_law (x : data_OWrittenProof) : (option N) :=
  match x with make_OWrittenProof _ _ f_law _ _ _ _ _ _ => f_law end.
Definition OWrittenProof_goal (x : data_OWrittenProof) : data_KProp :=
  match x with make_OWrittenProof _ _ _ f_goal _ _ _ _ _ => f_goal end.
Definition OWrittenProof_closes_law (x : data_OWrittenProof) : bool :=
  match x with make_OWrittenProof _ _ _ _ f_closes_law _ _ _ _ => f_closes_law end.
Definition OWrittenProof_assumptions (x : data_OWrittenProof) : (list data_OPremise) :=
  match x with make_OWrittenProof _ _ _ _ _ f_assumptions _ _ _ => f_assumptions end.
Definition OWrittenProof_uses (x : data_OWrittenProof) : (list data_OUse) :=
  match x with make_OWrittenProof _ _ _ _ _ _ f_uses _ _ => f_uses end.
Definition OWrittenProof_term (x : data_OWrittenProof) : data_KProof :=
  match x with make_OWrittenProof _ _ _ _ _ _ _ f_term _ => f_term end.
Definition OWrittenProof_range (x : data_OWrittenProof) : data_Range :=
  match x with make_OWrittenProof _ _ _ _ _ _ _ _ f_range => f_range end.

Definition ORefinement_name (x : data_ORefinement) : string :=
  match x with make_ORefinement f_name _ _ _ _ _ _ _ => f_name end.
Definition ORefinement_parameters (x : data_ORefinement) : (list data_KType) :=
  match x with make_ORefinement _ f_parameters _ _ _ _ _ _ => f_parameters end.
Definition ORefinement_predicate (x : data_ORefinement) : data_KProp :=
  match x with make_ORefinement _ _ f_predicate _ _ _ _ _ => f_predicate end.
Definition ORefinement_f_identity (x : data_ORefinement) : string :=
  match x with make_ORefinement _ _ _ f_f_identity _ _ _ _ => f_f_identity end.
Definition ORefinement_statement (x : data_ORefinement) : string :=
  match x with make_ORefinement _ _ _ _ f_statement _ _ _ => f_statement end.
Definition ORefinement_unvalidatable (x : data_ORefinement) : (option string) :=
  match x with make_ORefinement _ _ _ _ _ f_unvalidatable _ _ => f_unvalidatable end.
Definition ORefinement_index_requirements (x : data_ORefinement) : (option data_KProp) :=
  match x with make_ORefinement _ _ _ _ _ _ f_index_requirements _ => f_index_requirements end.
Definition ORefinement_verification_carrier (x : data_ORefinement) : (option data_VType) :=
  match x with make_ORefinement _ _ _ _ _ _ _ f_verification_carrier => f_verification_carrier end.

Definition OMemoryAssumption_name (x : data_OMemoryAssumption) : string :=
  match x with make_OMemoryAssumption f_name _ _ _ => f_name end.
Definition OMemoryAssumption_identity_digest (x : data_OMemoryAssumption) : string :=
  match x with make_OMemoryAssumption _ f_identity_digest _ _ => f_identity_digest end.
Definition OMemoryAssumption_location (x : data_OMemoryAssumption) : data_Location :=
  match x with make_OMemoryAssumption _ _ f_location _ => f_location end.
Definition OMemoryAssumption_statement (x : data_OMemoryAssumption) : string :=
  match x with make_OMemoryAssumption _ _ _ f_statement => f_statement end.

Definition OGuarded_function (x : data_OGuarded) : string :=
  match x with make_OGuarded f_function _ _ _ _ _ _ => f_function end.
Definition OGuarded_name (x : data_OGuarded) : string :=
  match x with make_OGuarded _ f_name _ _ _ _ _ => f_name end.
Definition OGuarded_definition_value (x : data_OGuarded) : N :=
  match x with make_OGuarded _ _ f_definition_value _ _ _ _ => f_definition_value end.
Definition OGuarded_parameters (x : data_OGuarded) : (list data_KType) :=
  match x with make_OGuarded _ _ _ f_parameters _ _ _ => f_parameters end.
Definition OGuarded_precondition (x : data_OGuarded) : data_KProp :=
  match x with make_OGuarded _ _ _ _ f_precondition _ _ => f_precondition end.
Definition OGuarded_statement (x : data_OGuarded) : string :=
  match x with make_OGuarded _ _ _ _ _ f_statement _ => f_statement end.
Definition OGuarded_characterized (x : data_OGuarded) : bool :=
  match x with make_OGuarded _ _ _ _ _ _ f_characterized => f_characterized end.

Definition OCharacterization_function (x : data_OCharacterization) : string :=
  match x with make_OCharacterization f_function _ => f_function end.
Definition OCharacterization_contract (x : data_OCharacterization) : N :=
  match x with make_OCharacterization _ f_contract => f_contract end.

Definition OObservedWritten_definitions (x : data_OObservedWritten) : (list data_KDefinition) :=
  match x with make_OObservedWritten f_definitions _ _ => f_definitions end.
Definition OObservedWritten_f_proof (x : data_OObservedWritten) : data_OWrittenProof :=
  match x with make_OObservedWritten _ f_f_proof _ => f_f_proof end.
Definition OObservedWritten_accepted (x : data_OObservedWritten) : bool :=
  match x with make_OObservedWritten _ _ f_accepted => f_accepted end.

Definition OObservedAuxiliary_definitions (x : data_OObservedAuxiliary) : (list data_KDefinition) :=
  match x with make_OObservedAuxiliary f_definitions _ _ _ _ _ => f_definitions end.
Definition OObservedAuxiliary_origin (x : data_OObservedAuxiliary) : string :=
  match x with make_OObservedAuxiliary _ f_origin _ _ _ _ => f_origin end.
Definition OObservedAuxiliary_goal (x : data_OObservedAuxiliary) : data_KProp :=
  match x with make_OObservedAuxiliary _ _ f_goal _ _ _ => f_goal end.
Definition OObservedAuxiliary_f_proof (x : data_OObservedAuxiliary) : data_KProof :=
  match x with make_OObservedAuxiliary _ _ _ f_f_proof _ _ => f_f_proof end.
Definition OObservedAuxiliary_location (x : data_OObservedAuxiliary) : data_Location :=
  match x with make_OObservedAuxiliary _ _ _ _ f_location _ => f_location end.
Definition OObservedAuxiliary_accepted (x : data_OObservedAuxiliary) : bool :=
  match x with make_OObservedAuxiliary _ _ _ _ _ f_accepted => f_accepted end.

Definition OValidation_refinement (x : data_OValidation) : string :=
  match x with make_OValidation f_refinement _ _ => f_refinement end.
Definition OValidation_predicate (x : data_OValidation) : string :=
  match x with make_OValidation _ f_predicate _ => f_predicate end.
Definition OValidation_location (x : data_OValidation) : data_Location :=
  match x with make_OValidation _ _ f_location => f_location end.

Definition OCallPrecondition_obligation (x : data_OCallPrecondition) : N :=
  match x with make_OCallPrecondition f_obligation _ => f_obligation end.
Definition OCallPrecondition_reasoning_goal (x : data_OCallPrecondition) : data_KProp :=
  match x with make_OCallPrecondition _ f_reasoning_goal => f_reasoning_goal end.

Definition OCall_callee_value (x : data_OCall) : N :=
  match x with make_OCall f_callee_value _ _ _ _ _ _ _ => f_callee_value end.
Definition OCall_callee_name (x : data_OCall) : string :=
  match x with make_OCall _ f_callee_name _ _ _ _ _ _ => f_callee_name end.
Definition OCall_arguments (x : data_OCall) : (list data_KTerm) :=
  match x with make_OCall _ _ f_arguments _ _ _ _ _ => f_arguments end.
Definition OCall_value (x : data_OCall) : data_KTerm :=
  match x with make_OCall _ _ _ f_value _ _ _ _ => f_value end.
Definition OCall_result (x : data_OCall) : data_KType :=
  match x with make_OCall _ _ _ _ f_result _ _ _ => f_result end.
Definition OCall_postcondition (x : data_OCall) : data_KProp :=
  match x with make_OCall _ _ _ _ _ f_postcondition _ _ => f_postcondition end.
Definition OCall_preconditions (x : data_OCall) : (list data_OCallPrecondition) :=
  match x with make_OCall _ _ _ _ _ _ f_preconditions _ => f_preconditions end.
Definition OCall_conditions (x : data_OCall) : N :=
  match x with make_OCall _ _ _ _ _ _ _ f_conditions => f_conditions end.

Definition OPathCondition_actual (x : data_OPathCondition) : data_KProp :=
  match x with make_OPathCondition f_actual _ _ => f_actual end.
Definition OPathCondition_f_abstract (x : data_OPathCondition) : data_KProp :=
  match x with make_OPathCondition _ f_f_abstract _ => f_f_abstract end.
Definition OPathCondition_calls (x : data_OPathCondition) : N :=
  match x with make_OPathCondition _ _ f_calls => f_calls end.

Definition OReturnPath_conditions (x : data_OReturnPath) : (list data_OPathCondition) :=
  match x with make_OReturnPath f_conditions _ _ _ _ => f_conditions end.
Definition OReturnPath_calls (x : data_OReturnPath) : (list data_OCall) :=
  match x with make_OReturnPath _ f_calls _ _ _ => f_calls end.
Definition OReturnPath_returned_value (x : data_OReturnPath) : data_KTerm :=
  match x with make_OReturnPath _ _ f_returned_value _ _ => f_returned_value end.
Definition OReturnPath_obligation (x : data_OReturnPath) : N :=
  match x with make_OReturnPath _ _ _ f_obligation _ => f_obligation end.
Definition OReturnPath_reasoning_goal (x : data_OReturnPath) : data_KProp :=
  match x with make_OReturnPath _ _ _ _ f_reasoning_goal => f_reasoning_goal end.

Definition OCondition_obligation (x : data_OCondition) : N :=
  match x with make_OCondition f_obligation _ => f_obligation end.
Definition OCondition_callees (x : data_OCondition) : (list N) :=
  match x with make_OCondition _ f_callees => f_callees end.

Definition OLibrary_symbol (x : data_OLibrary) : string :=
  match x with make_OLibrary f_symbol _ _ _ _ _ _ => f_symbol end.
Definition OLibrary_name (x : data_OLibrary) : string :=
  match x with make_OLibrary _ f_name _ _ _ _ _ => f_name end.
Definition OLibrary_library (x : data_OLibrary) : data_LibraryCall :=
  match x with make_OLibrary _ _ f_library _ _ _ _ => f_library end.
Definition OLibrary_parameters (x : data_OLibrary) : (list data_KType) :=
  match x with make_OLibrary _ _ _ f_parameters _ _ _ => f_parameters end.
Definition OLibrary_result (x : data_OLibrary) : data_KType :=
  match x with make_OLibrary _ _ _ _ f_result _ _ => f_result end.
Definition OLibrary_preconditions (x : data_OLibrary) : (list data_KProp) :=
  match x with make_OLibrary _ _ _ _ _ f_preconditions _ => f_preconditions end.
Definition OLibrary_postcondition (x : data_OLibrary) : (option data_KProp) :=
  match x with make_OLibrary _ _ _ _ _ _ f_postcondition => f_postcondition end.

Definition OApplication_callee (x : data_OApplication) : N :=
  match x with make_OApplication f_callee _ _ => f_callee end.
Definition OApplication_result (x : data_OApplication) : data_KType :=
  match x with make_OApplication _ f_result _ => f_result end.
Definition OApplication_arguments (x : data_OApplication) : (list data_KTerm) :=
  match x with make_OApplication _ _ f_arguments => f_arguments end.

Definition OApplications_applied (x : data_OApplications) : (list data_OApplication) :=
  match x with make_OApplications f_applied _ => f_applied end.
Definition OApplications_premises (x : data_OApplications) : N :=
  match x with make_OApplications _ f_premises => f_premises end.

Definition APremise_f_identity (x : data_APremise) : string :=
  match x with make_APremise f_f_identity _ _ _ => f_f_identity end.
Definition APremise_name (x : data_APremise) : string :=
  match x with make_APremise _ f_name _ _ => f_name end.
Definition APremise_file (x : data_APremise) : string :=
  match x with make_APremise _ _ f_file _ => f_file end.
Definition APremise_line (x : data_APremise) : N :=
  match x with make_APremise _ _ _ f_line => f_line end.

Definition AModel_f_identity (x : data_AModel) : string :=
  match x with make_AModel f_f_identity _ => f_f_identity end.
Definition AModel_name (x : data_AModel) : string :=
  match x with make_AModel _ f_name => f_name end.

Definition AUnsafe_file (x : data_AUnsafe) : string :=
  match x with make_AUnsafe f_file _ _ => f_file end.
Definition AUnsafe_line (x : data_AUnsafe) : N :=
  match x with make_AUnsafe _ f_line _ => f_line end.
Definition AUnsafe_column (x : data_AUnsafe) : N :=
  match x with make_AUnsafe _ _ f_column => f_column end.

Definition ARuntimeCheck_file (x : data_ARuntimeCheck) : string :=
  match x with make_ARuntimeCheck f_file _ _ _ _ => f_file end.
Definition ARuntimeCheck_line (x : data_ARuntimeCheck) : N :=
  match x with make_ARuntimeCheck _ f_line _ _ _ => f_line end.
Definition ARuntimeCheck_column (x : data_ARuntimeCheck) : N :=
  match x with make_ARuntimeCheck _ _ f_column _ _ => f_column end.
Definition ARuntimeCheck_refinement (x : data_ARuntimeCheck) : string :=
  match x with make_ARuntimeCheck _ _ _ f_refinement _ => f_refinement end.
Definition ARuntimeCheck_predicate (x : data_ARuntimeCheck) : string :=
  match x with make_ARuntimeCheck _ _ _ _ f_predicate => f_predicate end.

Definition ADependency_symbol (x : data_ADependency) : string :=
  match x with make_ADependency f_symbol _ => f_symbol end.
Definition ADependency_entry (x : data_ADependency) : string :=
  match x with make_ADependency _ f_entry => f_entry end.

Definition AEntry_symbol (x : data_AEntry) : string :=
  match x with make_AEntry f_symbol _ _ _ _ _ _ _ _ _ _ _ _ => f_symbol end.
Definition AEntry_name (x : data_AEntry) : string :=
  match x with make_AEntry _ f_name _ _ _ _ _ _ _ _ _ _ _ => f_name end.
Definition AEntry_statement (x : data_AEntry) : string :=
  match x with make_AEntry _ _ f_statement _ _ _ _ _ _ _ _ _ _ => f_statement end.
Definition AEntry_contract (x : data_AEntry) : string :=
  match x with make_AEntry _ _ _ f_contract _ _ _ _ _ _ _ _ _ => f_contract end.
Definition AEntry_correctness (x : data_AEntry) : N :=
  match x with make_AEntry _ _ _ _ f_correctness _ _ _ _ _ _ _ _ => f_correctness end.
Definition AEntry_linkage (x : data_AEntry) : string :=
  match x with make_AEntry _ _ _ _ _ f_linkage _ _ _ _ _ _ _ => f_linkage end.
Definition AEntry_object (x : data_AEntry) : string :=
  match x with make_AEntry _ _ _ _ _ _ f_object _ _ _ _ _ _ => f_object end.
Definition AEntry_exported (x : data_AEntry) : bool :=
  match x with make_AEntry _ _ _ _ _ _ _ f_exported _ _ _ _ _ => f_exported end.
Definition AEntry_premises (x : data_AEntry) : (list data_APremise) :=
  match x with make_AEntry _ _ _ _ _ _ _ _ f_premises _ _ _ _ => f_premises end.
Definition AEntry_models (x : data_AEntry) : (list data_AModel) :=
  match x with make_AEntry _ _ _ _ _ _ _ _ _ f_models _ _ _ => f_models end.
Definition AEntry_unsafe (x : data_AEntry) : (list data_AUnsafe) :=
  match x with make_AEntry _ _ _ _ _ _ _ _ _ _ f_unsafe _ _ => f_unsafe end.
Definition AEntry_runtime (x : data_AEntry) : (list data_ARuntimeCheck) :=
  match x with make_AEntry _ _ _ _ _ _ _ _ _ _ _ f_runtime _ => f_runtime end.
Definition AEntry_depends (x : data_AEntry) : (list data_ADependency) :=
  match x with make_AEntry _ _ _ _ _ _ _ _ _ _ _ _ f_depends => f_depends end.

Definition OImportedContract_origin (x : data_OImportedContract) : string :=
  match x with make_OImportedContract f_origin _ _ _ _ _ _ => f_origin end.
Definition OImportedContract_entry (x : data_OImportedContract) : string :=
  match x with make_OImportedContract _ f_entry _ _ _ _ _ => f_entry end.
Definition OImportedContract_premises (x : data_OImportedContract) : (list data_APremise) :=
  match x with make_OImportedContract _ _ f_premises _ _ _ _ => f_premises end.
Definition OImportedContract_models (x : data_OImportedContract) : (list data_AModel) :=
  match x with make_OImportedContract _ _ _ f_models _ _ _ => f_models end.
Definition OImportedContract_unsafe (x : data_OImportedContract) : (list data_AUnsafe) :=
  match x with make_OImportedContract _ _ _ _ f_unsafe _ _ => f_unsafe end.
Definition OImportedContract_depends (x : data_OImportedContract) : (list data_ADependency) :=
  match x with make_OImportedContract _ _ _ _ _ f_depends _ => f_depends end.
Definition OImportedContract_runtime (x : data_OImportedContract) : (list data_ARuntimeCheck) :=
  match x with make_OImportedContract _ _ _ _ _ _ f_runtime => f_runtime end.

Definition OContract_name (x : data_OContract) : string :=
  match x with make_OContract f_name _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_name end.
Definition OContract_symbol (x : data_OContract) : string :=
  match x with make_OContract _ f_symbol _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_symbol end.
Definition OContract_description (x : data_OContract) : string :=
  match x with make_OContract _ _ f_description _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_description end.
Definition OContract_imported (x : data_OContract) : (option data_OImportedContract) :=
  match x with make_OContract _ _ _ f_imported _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_imported end.
Definition OContract_parameters (x : data_OContract) : (list data_KType) :=
  match x with make_OContract _ _ _ _ f_parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_parameters end.
Definition OContract_preconditions (x : data_OContract) : (list data_KProp) :=
  match x with make_OContract _ _ _ _ _ f_preconditions _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_preconditions end.
Definition OContract_postcondition (x : data_OContract) : data_KProp :=
  match x with make_OContract _ _ _ _ _ _ f_postcondition _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_postcondition end.
Definition OContract_owed_at_return (x : data_OContract) : data_KProp :=
  match x with make_OContract _ _ _ _ _ _ _ f_owed_at_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_owed_at_return end.
Definition OContract_precondition_applications (x : data_OContract) : (list data_OApplications) :=
  match x with make_OContract _ _ _ _ _ _ _ _ f_precondition_applications _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_precondition_applications end.
Definition OContract_postcondition_applications (x : data_OContract) : data_OApplications :=
  match x with make_OContract _ _ _ _ _ _ _ _ _ f_postcondition_applications _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_postcondition_applications end.
Definition OContract_result (x : data_OContract) : data_KType :=
  match x with make_OContract _ _ _ _ _ _ _ _ _ _ f_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_result end.
Definition OContract_returned_value (x : data_OContract) : data_KTerm :=
  match x with make_OContract _ _ _ _ _ _ _ _ _ _ _ f_returned_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_returned_value end.
Definition OContract_named_value (x : data_OContract) : data_KTerm :=
  match x with make_OContract _ _ _ _ _ _ _ _ _ _ _ _ f_named_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_named_value end.
Definition OContract_theorem (x : data_OContract) : data_KProp :=
  match x with make_OContract _ _ _ _ _ _ _ _ _ _ _ _ _ f_theorem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_theorem end.
Definition OContract_paths (x : data_OContract) : (list data_OReturnPath) :=
  match x with make_OContract _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_paths _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_paths end.
Definition OContract_obligation (x : data_OContract) : N :=
  match x with make_OContract _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_obligation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_obligation end.
Definition OContract_conditions (x : data_OContract) : (list data_OCondition) :=
  match x with make_OContract _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_conditions _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_conditions end.
Definition OContract_unsafe_regions (x : data_OContract) : (list data_Location) :=
  match x with make_OContract _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_unsafe_regions _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_unsafe_regions end.
Definition OContract_unmeasured_loops (x : data_OContract) : (list data_Location) :=
  match x with make_OContract _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_unmeasured_loops _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_unmeasured_loops end.
Definition OContract_partial_callees (x : data_OContract) : (list N) :=
  match x with make_OContract _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_partial_callees _ _ _ _ _ _ _ _ _ _ _ _ _ => f_partial_callees end.
Definition OContract_recursion (x : data_OContract) : (list N) :=
  match x with make_OContract _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_recursion _ _ _ _ _ _ _ _ _ _ _ _ => f_recursion end.
Definition OContract_library_models (x : data_OContract) : (list N) :=
  match x with make_OContract _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_library_models _ _ _ _ _ _ _ _ _ _ _ => f_library_models end.
Definition OContract_validations (x : data_OContract) : (list data_OValidation) :=
  match x with make_OContract _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_validations _ _ _ _ _ _ _ _ _ _ => f_validations end.
Definition OContract_function_value (x : data_OContract) : N :=
  match x with make_OContract _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_function_value _ _ _ _ _ _ _ _ _ => f_function_value end.
Definition OContract_entry_values (x : data_OContract) : bool :=
  match x with make_OContract _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_entry_values _ _ _ _ _ _ _ _ => f_entry_values end.
Definition OContract_floating (x : data_OContract) : bool :=
  match x with make_OContract _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_floating _ _ _ _ _ _ _ => f_floating end.
Definition OContract_partial (x : data_OContract) : bool :=
  match x with make_OContract _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_partial _ _ _ _ _ _ => f_partial end.
Definition OContract_total (x : data_OContract) : bool :=
  match x with make_OContract _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_total _ _ _ _ _ => f_total end.
Definition OContract_f_abstract (x : data_OContract) : bool :=
  match x with make_OContract _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_f_abstract _ _ _ _ => f_f_abstract end.
Definition OContract_returns (x : data_OContract) : bool :=
  match x with make_OContract _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_returns _ _ _ => f_returns end.
Definition OContract_f_identity (x : data_OContract) : string :=
  match x with make_OContract _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_f_identity _ _ => f_f_identity end.
Definition OContract_statement (x : data_OContract) : (option string) :=
  match x with make_OContract _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_statement _ => f_statement end.
Definition OContract_interface_statement (x : data_OContract) : (option string) :=
  match x with make_OContract _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_interface_statement => f_interface_statement end.

Definition OProgram_context_definitions (x : data_OProgram) : (list data_KDefinition) :=
  match x with make_OProgram f_context_definitions _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_context_definitions end.
Definition OProgram_obligations (x : data_OProgram) : (list data_OObligation) :=
  match x with make_OProgram _ f_obligations _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_obligations end.
Definition OProgram_guarded (x : data_OProgram) : (list data_OGuarded) :=
  match x with make_OProgram _ _ f_guarded _ _ _ _ _ _ _ _ _ _ _ _ _ => f_guarded end.
Definition OProgram_shaped (x : data_OProgram) : (list string) :=
  match x with make_OProgram _ _ _ f_shaped _ _ _ _ _ _ _ _ _ _ _ _ => f_shaped end.
Definition OProgram_characterized (x : data_OProgram) : (list data_OCharacterization) :=
  match x with make_OProgram _ _ _ _ f_characterized _ _ _ _ _ _ _ _ _ _ _ => f_characterized end.
Definition OProgram_characterized_preconditions (x : data_OProgram) : (list data_OGuarded) :=
  match x with make_OProgram _ _ _ _ _ f_characterized_preconditions _ _ _ _ _ _ _ _ _ _ => f_characterized_preconditions end.
Definition OProgram_uncharacterized (x : data_OProgram) : (list data_StringPair) :=
  match x with make_OProgram _ _ _ _ _ _ f_uncharacterized _ _ _ _ _ _ _ _ _ => f_uncharacterized end.
Definition OProgram_memory_assumptions (x : data_OProgram) : (list data_OMemoryAssumption) :=
  match x with make_OProgram _ _ _ _ _ _ _ f_memory_assumptions _ _ _ _ _ _ _ _ => f_memory_assumptions end.
Definition OProgram_proofs (x : data_OProgram) : (list data_OWrittenProof) :=
  match x with make_OProgram _ _ _ _ _ _ _ _ f_proofs _ _ _ _ _ _ _ => f_proofs end.
Definition OProgram_contracts (x : data_OProgram) : (list data_OContract) :=
  match x with make_OProgram _ _ _ _ _ _ _ _ _ f_contracts _ _ _ _ _ _ => f_contracts end.
Definition OProgram_refinements (x : data_OProgram) : (list data_ORefinement) :=
  match x with make_OProgram _ _ _ _ _ _ _ _ _ _ f_refinements _ _ _ _ _ => f_refinements end.
Definition OProgram_library (x : data_OProgram) : (list data_OLibrary) :=
  match x with make_OProgram _ _ _ _ _ _ _ _ _ _ _ f_library _ _ _ _ => f_library end.
Definition OProgram_path_claims (x : data_OProgram) : (list data_OPathClaim) :=
  match x with make_OProgram _ _ _ _ _ _ _ _ _ _ _ _ f_path_claims _ _ _ => f_path_claims end.
Definition OProgram_refused_proofs (x : data_OProgram) : (list N) :=
  match x with make_OProgram _ _ _ _ _ _ _ _ _ _ _ _ _ f_refused_proofs _ _ => f_refused_proofs end.
Definition OProgram_replay_written_checks (x : data_OProgram) : (list data_OObservedWritten) :=
  match x with make_OProgram _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_replay_written_checks _ => f_replay_written_checks end.
Definition OProgram_replay_auxiliary_checks (x : data_OProgram) : (list data_OObservedAuxiliary) :=
  match x with make_OProgram _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_replay_auxiliary_checks => f_replay_auxiliary_checks end.

Definition OProgramWithRecordedLaws_program (x : data_OProgramWithRecordedLaws) : data_OProgram :=
  match x with make_OProgramWithRecordedLaws p _ _ => p end.
Definition OProgramWithRecordedLaws_recorded_laws (x : data_OProgramWithRecordedLaws) : list data_ORecordedLaw :=
  match x with make_OProgramWithRecordedLaws _ r rs => r :: rs end.

Definition OVerdict_status (x : data_OVerdict) : N :=
  match x with make_OVerdict f_status _ _ => f_status end.
Definition OVerdict_reason (x : data_OVerdict) : string :=
  match x with make_OVerdict _ f_reason _ => f_reason end.
Definition OVerdict_premises (x : data_OVerdict) : (list data_OPremise) :=
  match x with make_OVerdict _ _ f_premises => f_premises end.

Definition OResult_obligation (x : data_OResult) : data_OObligation :=
  match x with make_OResult f_obligation _ _ _ => f_obligation end.
Definition OResult_verdict (x : data_OResult) : data_OVerdict :=
  match x with make_OResult _ f_verdict _ _ => f_verdict end.
Definition OResult_strategy (x : data_OResult) : string :=
  match x with make_OResult _ _ f_strategy _ => f_strategy end.
Definition OResult_counterexample (x : data_OResult) : string :=
  match x with make_OResult _ _ _ f_counterexample => f_counterexample end.

Definition OUnsafeDependency_location (x : data_OUnsafeDependency) : data_Location :=
  match x with make_OUnsafeDependency f_location _ => f_location end.
Definition OUnsafeDependency_direct (x : data_OUnsafeDependency) : bool :=
  match x with make_OUnsafeDependency _ f_direct => f_direct end.

Definition ORuntimeCheck_location (x : data_ORuntimeCheck) : data_Location :=
  match x with make_ORuntimeCheck f_location _ _ _ _ => f_location end.
Definition ORuntimeCheck_refinement (x : data_ORuntimeCheck) : string :=
  match x with make_ORuntimeCheck _ f_refinement _ _ _ => f_refinement end.
Definition ORuntimeCheck_predicate (x : data_ORuntimeCheck) : string :=
  match x with make_ORuntimeCheck _ _ f_predicate _ _ => f_predicate end.
Definition ORuntimeCheck_function (x : data_ORuntimeCheck) : string :=
  match x with make_ORuntimeCheck _ _ _ f_function _ => f_function end.
Definition ORuntimeCheck_direct (x : data_ORuntimeCheck) : bool :=
  match x with make_ORuntimeCheck _ _ _ _ f_direct => f_direct end.

Definition OImportedDependency_name (x : data_OImportedDependency) : string :=
  match x with make_OImportedDependency f_name _ _ _ _ _ _ _ _ _ _ => f_name end.
Definition OImportedDependency_symbol (x : data_OImportedDependency) : string :=
  match x with make_OImportedDependency _ f_symbol _ _ _ _ _ _ _ _ _ => f_symbol end.
Definition OImportedDependency_origin (x : data_OImportedDependency) : string :=
  match x with make_OImportedDependency _ _ f_origin _ _ _ _ _ _ _ _ => f_origin end.
Definition OImportedDependency_entry (x : data_OImportedDependency) : string :=
  match x with make_OImportedDependency _ _ _ f_entry _ _ _ _ _ _ _ => f_entry end.
Definition OImportedDependency_total (x : data_OImportedDependency) : bool :=
  match x with make_OImportedDependency _ _ _ _ f_total _ _ _ _ _ _ => f_total end.
Definition OImportedDependency_premises (x : data_OImportedDependency) : (list data_APremise) :=
  match x with make_OImportedDependency _ _ _ _ _ f_premises _ _ _ _ _ => f_premises end.
Definition OImportedDependency_models (x : data_OImportedDependency) : (list data_AModel) :=
  match x with make_OImportedDependency _ _ _ _ _ _ f_models _ _ _ _ => f_models end.
Definition OImportedDependency_unsafe (x : data_OImportedDependency) : (list data_AUnsafe) :=
  match x with make_OImportedDependency _ _ _ _ _ _ _ f_unsafe _ _ _ => f_unsafe end.
Definition OImportedDependency_depends (x : data_OImportedDependency) : (list data_ADependency) :=
  match x with make_OImportedDependency _ _ _ _ _ _ _ _ f_depends _ _ => f_depends end.
Definition OImportedDependency_direct (x : data_OImportedDependency) : bool :=
  match x with make_OImportedDependency _ _ _ _ _ _ _ _ _ f_direct _ => f_direct end.
Definition OImportedDependency_runtime (x : data_OImportedDependency) : (list data_ARuntimeCheck) :=
  match x with make_OImportedDependency _ _ _ _ _ _ _ _ _ _ f_runtime => f_runtime end.

Definition OLibraryDependency_model (x : data_OLibraryDependency) : N :=
  match x with make_OLibraryDependency f_model _ => f_model end.
Definition OLibraryDependency_direct (x : data_OLibraryDependency) : bool :=
  match x with make_OLibraryDependency _ f_direct => f_direct end.

Definition OClaimUse_kind (x : data_OClaimUse) : N :=
  match x with make_OClaimUse f_kind _ _ => f_kind end.
Definition OClaimUse_name (x : data_OClaimUse) : string :=
  match x with make_OClaimUse _ f_name _ => f_name end.
Definition OClaimUse_location (x : data_OClaimUse) : data_Location :=
  match x with make_OClaimUse _ _ f_location => f_location end.

Definition OClaimClosure_kind (x : data_OClaimClosure) : N :=
  match x with make_OClaimClosure f_kind _ _ _ _ _ _ _ _ _ _ _ _ _ => f_kind end.
Definition OClaimClosure_subject (x : data_OClaimClosure) : string :=
  match x with make_OClaimClosure _ f_subject _ _ _ _ _ _ _ _ _ _ _ _ => f_subject end.
Definition OClaimClosure_location (x : data_OClaimClosure) : data_Location :=
  match x with make_OClaimClosure _ _ f_location _ _ _ _ _ _ _ _ _ _ _ => f_location end.
Definition OClaimClosure_identity_digest (x : data_OClaimClosure) : string :=
  match x with make_OClaimClosure _ _ _ f_identity_digest _ _ _ _ _ _ _ _ _ _ => f_identity_digest end.
Definition OClaimClosure_premises (x : data_OClaimClosure) : (list data_OPremise) :=
  match x with make_OClaimClosure _ _ _ _ f_premises _ _ _ _ _ _ _ _ _ => f_premises end.
Definition OClaimClosure_unsafe (x : data_OClaimClosure) : (list data_OUnsafeDependency) :=
  match x with make_OClaimClosure _ _ _ _ _ f_unsafe _ _ _ _ _ _ _ _ => f_unsafe end.
Definition OClaimClosure_total (x : data_OClaimClosure) : bool :=
  match x with make_OClaimClosure _ _ _ _ _ _ f_total _ _ _ _ _ _ _ => f_total end.
Definition OClaimClosure_imported (x : data_OClaimClosure) : (list data_OImportedDependency) :=
  match x with make_OClaimClosure _ _ _ _ _ _ _ f_imported _ _ _ _ _ _ => f_imported end.
Definition OClaimClosure_symbol (x : data_OClaimClosure) : string :=
  match x with make_OClaimClosure _ _ _ _ _ _ _ _ f_symbol _ _ _ _ _ => f_symbol end.
Definition OClaimClosure_library (x : data_OClaimClosure) : (list data_OLibraryDependency) :=
  match x with make_OClaimClosure _ _ _ _ _ _ _ _ _ f_library _ _ _ _ => f_library end.
Definition OClaimClosure_runtime (x : data_OClaimClosure) : (list data_ORuntimeCheck) :=
  match x with make_OClaimClosure _ _ _ _ _ _ _ _ _ _ f_runtime _ _ _ => f_runtime end.
Definition OClaimClosure_uses (x : data_OClaimClosure) : (list data_OClaimUse) :=
  match x with make_OClaimClosure _ _ _ _ _ _ _ _ _ _ _ f_uses _ _ => f_uses end.
Definition OClaimClosure_vacuous (x : data_OClaimClosure) : bool :=
  match x with make_OClaimClosure _ _ _ _ _ _ _ _ _ _ _ _ f_vacuous _ => f_vacuous end.
Definition OClaimClosure_floating_environment (x : data_OClaimClosure) : (option bool) :=
  match x with make_OClaimClosure _ _ _ _ _ _ _ _ _ _ _ _ _ f_floating_environment => f_floating_environment end.

Definition OTrustClosure_claims (x : data_OTrustClosure) : (list data_OClaimClosure) :=
  match x with make_OTrustClosure f_claims _ _ _ _ _ => f_claims end.
Definition OTrustClosure_assumptions (x : data_OTrustClosure) : (list data_OPremise) :=
  match x with make_OTrustClosure _ f_assumptions _ _ _ _ => f_assumptions end.
Definition OTrustClosure_memory_assumptions (x : data_OTrustClosure) : (list data_OMemoryAssumption) :=
  match x with make_OTrustClosure _ _ f_memory_assumptions _ _ _ => f_memory_assumptions end.
Definition OTrustClosure_imports (x : data_OTrustClosure) : (list data_OImportedDependency) :=
  match x with make_OTrustClosure _ _ _ f_imports _ _ => f_imports end.
Definition OTrustClosure_runtime_sites (x : data_OTrustClosure) : (list data_ORuntimeCheck) :=
  match x with make_OTrustClosure _ _ _ _ f_runtime_sites _ => f_runtime_sites end.
Definition OTrustClosure_faults (x : data_OTrustClosure) : (list string) :=
  match x with make_OTrustClosure _ _ _ _ _ f_faults => f_faults end.

Definition ErasureReport_erased_spans (x : data_ErasureReport) : N :=
  match x with make_ErasureReport f_erased_spans _ _ _ _ _ _ _ _ _ => f_erased_spans end.
Definition ErasureReport_erased_bytes (x : data_ErasureReport) : N :=
  match x with make_ErasureReport _ f_erased_bytes _ _ _ _ _ _ _ _ => f_erased_bytes end.
Definition ErasureReport_lowered_spans (x : data_ErasureReport) : N :=
  match x with make_ErasureReport _ _ f_lowered_spans _ _ _ _ _ _ _ => f_lowered_spans end.
Definition ErasureReport_lowered_bytes (x : data_ErasureReport) : N :=
  match x with make_ErasureReport _ _ _ f_lowered_bytes _ _ _ _ _ _ => f_lowered_bytes end.
Definition ErasureReport_only_deletions (x : data_ErasureReport) : bool :=
  match x with make_ErasureReport _ _ _ _ f_only_deletions _ _ _ _ _ => f_only_deletions end.
Definition ErasureReport_spans_erased (x : data_ErasureReport) : bool :=
  match x with make_ErasureReport _ _ _ _ _ f_spans_erased _ _ _ _ => f_spans_erased end.
Definition ErasureReport_directives_kept (x : data_ErasureReport) : bool :=
  match x with make_ErasureReport _ _ _ _ _ _ f_directives_kept _ _ _ => f_directives_kept end.
Definition ErasureReport_lines_preserved (x : data_ErasureReport) : bool :=
  match x with make_ErasureReport _ _ _ _ _ _ _ f_lines_preserved _ _ => f_lines_preserved end.
Definition ErasureReport_columns_preserved (x : data_ErasureReport) : bool :=
  match x with make_ErasureReport _ _ _ _ _ _ _ _ f_columns_preserved _ => f_columns_preserved end.
Definition ErasureReport_lowerings_canonical (x : data_ErasureReport) : bool :=
  match x with make_ErasureReport _ _ _ _ _ _ _ _ _ f_lowerings_canonical => f_lowerings_canonical end.

Definition AbiPair_symbol (x : data_AbiPair) : string :=
  match x with make_AbiPair f_symbol _ _ _ _ => f_symbol end.
Definition AbiPair_analysis_linkage (x : data_AbiPair) : string :=
  match x with make_AbiPair _ f_analysis_linkage _ _ _ => f_analysis_linkage end.
Definition AbiPair_runtime_linkage (x : data_AbiPair) : string :=
  match x with make_AbiPair _ _ f_runtime_linkage _ _ => f_runtime_linkage end.
Definition AbiPair_analysis (x : data_AbiPair) : (list string) :=
  match x with make_AbiPair _ _ _ f_analysis _ => f_analysis end.
Definition AbiPair_runtime (x : data_AbiPair) : (list string) :=
  match x with make_AbiPair _ _ _ _ f_runtime => f_runtime end.

Definition Coefficient_first (x : data_Coefficient) : N :=
  match x with make_Coefficient f_first _ => f_first end.
Definition Coefficient_second (x : data_Coefficient) : Z :=
  match x with make_Coefficient _ f_second => f_second end.

Definition StringPair_first (x : data_StringPair) : string :=
  match x with make_StringPair f_first _ => f_first end.
Definition StringPair_second (x : data_StringPair) : string :=
  match x with make_StringPair _ f_second => f_second end.

Definition RuntimeLowering_span (x : data_RuntimeLowering) : data_ByteSpan :=
  match x with make_RuntimeLowering f_span _ => f_span end.
Definition RuntimeLowering_text (x : data_RuntimeLowering) : string :=
  match x with make_RuntimeLowering _ f_text => f_text end.

Definition ErasurePlan_erased (x : data_ErasurePlan) : (list data_ByteSpan) :=
  match x with make_ErasurePlan f_erased _ _ => f_erased end.
Definition ErasurePlan_directives (x : data_ErasurePlan) : (list data_ByteSpan) :=
  match x with make_ErasurePlan _ f_directives _ => f_directives end.
Definition ErasurePlan_lowerings (x : data_ErasurePlan) : (list data_RuntimeLowering) :=
  match x with make_ErasurePlan _ _ f_lowerings => f_lowerings end.

Definition Compilation_version (x : data_Compilation) : N :=
  match x with make_Compilation f_version _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_version end.
Definition Compilation_source_path (x : data_Compilation) : string :=
  match x with make_Compilation _ f_source_path _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_source_path end.
Definition Compilation_target (x : data_Compilation) : string :=
  match x with make_Compilation _ _ f_target _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_target end.
Definition Compilation_arguments (x : data_Compilation) : (list string) :=
  match x with make_Compilation _ _ _ f_arguments _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_arguments end.
Definition Compilation_source (x : data_Compilation) : string :=
  match x with make_Compilation _ _ _ _ f_source _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_source end.
Definition Compilation_analysis (x : data_Compilation) : string :=
  match x with make_Compilation _ _ _ _ _ f_analysis _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_analysis end.
Definition Compilation_runtime (x : data_Compilation) : string :=
  match x with make_Compilation _ _ _ _ _ _ f_runtime _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_runtime end.
Definition Compilation_f_module (x : data_Compilation) : data_VModule :=
  match x with make_Compilation _ _ _ _ _ _ _ f_f_module _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_f_module end.
Definition Compilation_program (x : data_Compilation) : data_OProgramNode :=
  match x with make_Compilation _ _ _ _ _ _ _ _ f_program _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_program end.
Definition Compilation_results (x : data_Compilation) : (list data_OResult) :=
  match x with make_Compilation _ _ _ _ _ _ _ _ _ f_results _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_results end.
Definition Compilation_accepted (x : data_Compilation) : (list (option data_KProof)) :=
  match x with make_Compilation _ _ _ _ _ _ _ _ _ _ f_accepted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_accepted end.
Definition Compilation_closure (x : data_Compilation) : data_OTrustClosure :=
  match x with make_Compilation _ _ _ _ _ _ _ _ _ _ _ f_closure _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_closure end.
Definition Compilation_exports (x : data_Compilation) : (list data_AEntry) :=
  match x with make_Compilation _ _ _ _ _ _ _ _ _ _ _ _ f_exports _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_exports end.
Definition Compilation_abi (x : data_Compilation) : (list data_AbiPair) :=
  match x with make_Compilation _ _ _ _ _ _ _ _ _ _ _ _ _ f_abi _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f_abi end.
Definition Compilation_erasure (x : data_Compilation) : data_ErasureReport :=
  match x with make_Compilation _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_erasure _ _ _ _ _ _ _ _ _ _ _ _ _ => f_erasure end.
Definition Compilation_inventory (x : data_Compilation) : string :=
  match x with make_Compilation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_inventory _ _ _ _ _ _ _ _ _ _ _ _ => f_inventory end.
Definition Compilation_evidence (x : data_Compilation) : string :=
  match x with make_Compilation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_evidence _ _ _ _ _ _ _ _ _ _ _ => f_evidence end.
Definition Compilation_kernel_version (x : data_Compilation) : string :=
  match x with make_Compilation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_kernel_version _ _ _ _ _ _ _ _ _ _ => f_kernel_version end.
Definition Compilation_formal_version (x : data_Compilation) : string :=
  match x with make_Compilation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_formal_version _ _ _ _ _ _ _ _ _ => f_formal_version end.
Definition Compilation_clang (x : data_Compilation) : string :=
  match x with make_Compilation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_clang _ _ _ _ _ _ _ _ => f_clang end.
Definition Compilation_analysis_arguments (x : data_Compilation) : (list string) :=
  match x with make_Compilation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_analysis_arguments _ _ _ _ _ _ _ => f_analysis_arguments end.
Definition Compilation_language (x : data_Compilation) : N :=
  match x with make_Compilation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_language _ _ _ _ _ _ => f_language end.
Definition Compilation_profile (x : data_Compilation) : N :=
  match x with make_Compilation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_profile _ _ _ _ _ => f_profile end.
Definition Compilation_erasure_plan (x : data_Compilation) : data_ErasurePlan :=
  match x with make_Compilation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_erasure_plan _ _ _ _ => f_erasure_plan end.
Definition Compilation_resolved_ast (x : data_Compilation) : data_CTranslationUnit :=
  match x with make_Compilation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_resolved_ast _ _ _ => f_resolved_ast end.
Definition Compilation_contract_probes (x : data_Compilation) : (list (list string)) :=
  match x with make_Compilation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_contract_probes _ _ => f_contract_probes end.
Definition Compilation_law_probes (x : data_Compilation) : (list (list string)) :=
  match x with make_Compilation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_law_probes _ => f_law_probes end.
Definition Compilation_proof_probes (x : data_Compilation) : (list (list string)) :=
  match x with make_Compilation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f_proof_probes => f_proof_probes end.

End CompilationTypedData.

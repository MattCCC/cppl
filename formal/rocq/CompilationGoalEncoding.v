(* Export independently owed core goals using the same structured kernel
   vocabulary as observations. This output is a request for evidence, never
   a proof. A checked encoding must decode to the exact original proposition. *)
From Stdlib Require Import List String Bool Arith NArith ZArith.
From CppL Require Import Syntax RefinementWire CompilationKernelDecode CompilationCertification.
Import ListNotations RefinementWire.
Local Open Scope string_scope.
Module CompilationGoalEncoding.
Definition number (n : nat) := DNat (N.of_nat n).
Definition text (s : string) := DBytes (encode_bytes s).
Definition signedness (s : bool) := DNat (if s then 0 else 1)%N.
Definition int_type w s := DRecord "KIntType" [number w;signedness s].
Definition format f := DNat (match f with Binary32 => 0 | Binary64 => 1 end)%N.
Definition primitive o := DNat (match o with
  | AddWrap => 0 | OEq => 1 | ONe => 2 | OLt => 3 | OLe => 4 | OGt => 5 | OGe => 6
  | ONot => 7 | OSelect => 8 | SubWrap => 9 | MulWrap => 10 | AddFits => 11
  | SubFits => 12 | MulFits => 13 | OQuot => 14 | ORem => 15 | OConvert => 16 end)%N.
Definition float_primitive o := DNat (match o with
  | FAdd => 0 | FSub => 1 | FMul => 2 | FDiv => 3 | FNeg => 4 | FEq => 5 | FLt => 6
  | FLe => 7 | FUnord => 8 | IsNan => 9 | IsInf => 10 | IsFinite => 11 | Signbit => 12
  | FOfInt => 13 | FTrunc => 14 | FConvert => 15 end)%N.
Fixpoint encode_type t := DRecord "KType" [match t with
  | TInt w s => int_type w s
  | TValue name ts => DRecord "KValueType" [text name;DList (map encode_type ts)]
  | TIndexed t n => DRecord "KIndexedType" [DList [encode_type t];DInt (Z.of_nat n)]
  | TFloat f => DRecord "KFloatType" [format f] end].
Fixpoint encode_term t := DRecord "KTerm" [match t with
  | Var n => DRecord "KVar" [number n]
  | Lit w s z => DRecord "KLiteral" [int_type w s;DInt z]
  | Call d ts => DRecord "KCall" [number d;DList (map encode_term ts)]
  | Prim o w s ts => DRecord "KPrim" [primitive o;int_type w s;DList (map encode_term ts)]
  | Proj t i x => DRecord "KProjection" [encode_type t;number i;DList [encode_term x]]
  | Elem t a b => DRecord "KElement" [encode_type t;DList [encode_term a;encode_term b]]
  | FLit f z => DRecord "KFloatLiteral" [format f;DNat (Z.to_N z)]
  | FPrim o t ts => DRecord "KFloatPrim" [float_primitive o;encode_type t;DList (map encode_term ts)] end].
Fixpoint encode_prop p := DRecord "KProp" [match p with
  | PEq t a b => DRecord "KEq" [encode_type t;encode_term a;encode_term b]
  | PAll t q => DRecord "KForall" [encode_type t;encode_prop q]
  | PEx t q => DRecord "KExists" [encode_type t;encode_prop q]
  | PImp a b => DRecord "KImplies" [encode_prop a;encode_prop b]
  | PAnd a b => DRecord "KAnd" [encode_prop a;encode_prop b]
  | POr a b => DRecord "KOr" [encode_prop a;encode_prop b]
  | PFalse => DRecord "KFalsity" [] end].
Definition checked_encode fuel p :=
  let d := encode_prop p in
  match CompilationKernelDecode.decode_prop fuel d with
  | Some q => if prop_eqb p q then Some d else None
  | None => None end.
Theorem checked_encode_exact : forall fuel p d,
  checked_encode fuel p = Some d -> CompilationKernelDecode.decode_prop fuel d = Some p.
Proof.
  intros fuel p d E. unfold checked_encode in E.
  destruct (CompilationKernelDecode.decode_prop fuel (encode_prop p)) as [q|] eqn:Q; [|discriminate].
  destruct (prop_eqb p q) eqn:B; [|discriminate]. apply prop_eqb_eq in B. subst q.
  inversion E; subst. exact Q.
Qed.
Definition claim_tag c := match CompilationCertification.kind c with
  | CompilationCertification.LawClaim => "law"
  | CompilationCertification.WrittenClaim => "proof"
  | CompilationCertification.DefinednessClaim => "definedness"
  | CompilationCertification.ResultClaim => "result" end.
Definition encode_claim fuel c := option_map
  (fun p => DRecord "RefinementClaim" [text (claim_tag c);text (CompilationCertification.subject c);p])
  (checked_encode fuel (CompilationCertification.proposition c)).
Fixpoint encode_claims fuel cs := match cs with
  | [] => Some []
  | c::rest => bind (encode_claim fuel c) (fun d => option_map (cons d) (encode_claims fuel rest)) end.
Theorem encode_claims_length : forall fuel cs ds,
  encode_claims fuel cs = Some ds -> List.length ds = List.length cs.
Proof.
  intros fuel cs. induction cs as [|c cs IH]; intros ds E; simpl in E.
  - inversion E; reflexivity.
  - destruct (encode_claim fuel c); [|discriminate]. destruct (encode_claims fuel cs); [|discriminate].
    inversion E; subst. simpl. f_equal. eauto.
Qed.
Theorem encode_claims_at : forall fuel cs ds i c,
  encode_claims fuel cs = Some ds -> nth_error cs i = Some c -> exists d,
    nth_error ds i = Some (DRecord "RefinementClaim" [text (claim_tag c);text (CompilationCertification.subject c);d]) /\
    CompilationKernelDecode.decode_prop fuel d = Some (CompilationCertification.proposition c).
Proof.
  intros fuel cs. induction cs as [|a cs IH]; intros ds [|i] c E N; simpl in *; try discriminate.
  all: destruct (encode_claim fuel a) as [x|] eqn:X; [|discriminate];
    destruct (encode_claims fuel cs) as [xs|] eqn:R; [|discriminate]; inversion E; subst ds.
  - inversion N; subst a. unfold encode_claim in X.
    destruct (checked_encode fuel (CompilationCertification.proposition c)) as [d|] eqn:D; [|discriminate].
    inversion X; subst x. exists d. simpl. split; [reflexivity|now apply checked_encode_exact in D].
  - eapply IH; eauto.
Qed.
Definition export_goals fuel snapshot := bind (CompilationCertification.independently_owed fuel snapshot)
  (fun o => option_map (fun ds => DRecord "RefinementGoals" [DList ds]) (encode_claims fuel (CompilationCertification.claims o))).
End CompilationGoalEncoding.

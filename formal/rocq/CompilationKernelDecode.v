(* Decode the actual kernel objects into the existing core syntax. No
   proposition is recovered from a diagnostic string. Enum translation is
   explicit because C++ declaration order and Rocq declaration order differ.
   Depth is a refusal bound; the decoder cannot invent a missing child. *)
From Stdlib Require Import List String Bool Arith NArith ZArith Lia.
From CppL Require Import Syntax Certificate Checker EvidenceArguments EvidenceReplay
  RefinementWire CompilationSnapshotSchema.
Import ListNotations RefinementWire.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Module CompilationKernelDecode.
Local Notation "x <- a ;; b" := (RefinementWire.bind a (fun x => b))
  (at level 100, a at next level, right associativity).
Definition nat32 (d : datum) : option nat :=
  match d with DNat n => if (n <? 4294967296)%N then Some (N.to_nat n) else None | _ => None end.
Definition nat16 (d : datum) : option nat :=
  match d with DNat n => if (n <? 65536)%N then Some (N.to_nat n) else None | _ => None end.
Definition bits64 (d : datum) : option Z :=
  match d with DNat n => if (n <? 18446744073709551616)%N then Some (Z.of_N n) else None | _ => None end.
Definition wide (d : datum) : option Z :=
  match d with DInt z =>
    if ((- (2^127) <=? z) && (z <? 2^127))%Z then Some z else None
  | _ => None end.
Definition decode_signed (d : datum) : option bool :=
  match d with DNat 0%N => Some true | DNat 1%N => Some false | _ => None end.
Definition decode_format (d : datum) : option fmt :=
  match d with DNat 0%N => Some Binary32 | DNat 1%N => Some Binary64 | _ => None end.
Definition primitive_table : list op :=
  [AddWrap; OEq; ONe; OLt; OLe; OGt; OGe; ONot; OSelect;
   SubWrap; MulWrap; AddFits; SubFits; MulFits; OQuot; ORem; OConvert].
Definition float_table : list fop :=
  [FAdd; FSub; FMul; FDiv; FNeg; FEq; FLt; FLe; FUnord;
   IsNan; IsInf; IsFinite; Signbit; FOfInt; FTrunc; FConvert].
Definition enum_value {A} (table : list A) (d : datum) : option A :=
  match d with DNat n => if (n <? N.of_nat (List.length table))%N then nth_error table (N.to_nat n) else None | _ => None end.
Definition decode_int_type d : option (nat * bool) :=
  match d with DRecord "KIntType" [width; sign] =>
    pair (nat16 width) (decode_signed sign) | _ => None end.
Fixpoint decode_type fuel d : option ty :=
  match fuel with
  | O => None
  | S k => match d with
    | DRecord "KType" [DRecord "KIntType" [width; sign]] =>
        w <- nat16 width ;; s <- decode_signed sign ;; Some (TInt w s)
    | DRecord "KType" [DRecord "KValueType" [name; projections]] =>
        id <- bytes name ;; ts <- list_of (decode_type k) projections ;; Some (TValue id ts)
    | DRecord "KType" [DRecord "KIndexedType" [DList [element]; extent]] =>
        t <- decode_type k element ;; z <- wide extent ;;
        if (0 <=? z)%Z then Some (TIndexed t (Z.to_nat z)) else None
    | DRecord "KType" [DRecord "KFloatType" [format]] => option_map TFloat (decode_format format)
    | _ => None end
  end.
Fixpoint decode_term fuel d : option term :=
  match fuel with
  | O => None
  | S k => match d with
    | DRecord "KTerm" [DRecord "KVar" [index]] => option_map Var (nat32 index)
    | DRecord "KTerm" [DRecord "KLiteral" [t; v]] =>
        ws <- decode_int_type t ;; z <- wide v ;; Some (Lit (fst ws) (snd ws) z)
    | DRecord "KTerm" [DRecord "KCall" [callee; arguments]] =>
        id <- nat32 callee ;; ts <- list_of (decode_term k) arguments ;; Some (Call id ts)
    | DRecord "KTerm" [DRecord "KPrim" [op; t; arguments]] =>
        o <- enum_value primitive_table op ;; ws <- decode_int_type t ;;
        ts <- list_of (decode_term k) arguments ;; Some (Prim o (fst ws) (snd ws) ts)
    | DRecord "KTerm" [DRecord "KProjection" [domain; index; DList [subject]]] =>
        t <- decode_type k domain ;; i <- nat32 index ;; x <- decode_term k subject ;; Some (Proj t i x)
    | DRecord "KTerm" [DRecord "KElement" [domain; DList [subject; index]]] =>
        t <- decode_type k domain ;; x <- decode_term k subject ;; i <- decode_term k index ;; Some (Elem t x i)
    | DRecord "KTerm" [DRecord "KFloatLiteral" [format; bits]] =>
        f <- decode_format format ;; z <- bits64 bits ;; Some (FLit f z)
    | DRecord "KTerm" [DRecord "KFloatPrim" [op; t; arguments]] =>
        o <- enum_value float_table op ;; ty <- decode_type k t ;;
        ts <- list_of (decode_term k) arguments ;; Some (FPrim o ty ts)
    | _ => None end
  end.
Fixpoint decode_prop fuel d : option prop :=
  match fuel with
  | O => None
  | S k => match d with
    | DRecord "KProp" [DRecord "KEq" [t; lhs; rhs]] =>
        ty <- decode_type k t ;; x <- decode_term k lhs ;; y <- decode_term k rhs ;; Some (PEq ty x y)
    | DRecord "KProp" [DRecord "KForall" [t; body]] =>
        ty <- decode_type k t ;; p <- decode_prop k body ;; Some (PAll ty p)
    | DRecord "KProp" [DRecord "KExists" [t; body]] =>
        ty <- decode_type k t ;; p <- decode_prop k body ;; Some (PEx ty p)
    | DRecord "KProp" [DRecord "KImplies" [a; b]] =>
        p <- decode_prop k a ;; q <- decode_prop k b ;; Some (PImp p q)
    | DRecord "KProp" [DRecord "KAnd" [a; b]] =>
        p <- decode_prop k a ;; q <- decode_prop k b ;; Some (PAnd p q)
    | DRecord "KProp" [DRecord "KOr" [a; b]] =>
        p <- decode_prop k a ;; q <- decode_prop k b ;; Some (POr p q)
    | DRecord "KProp" [DRecord "KFalsity" []] => Some PFalse
    | _ => None end
  end.
Definition decode_coeff d : option (nat * Z) :=
  match d with DRecord "Coefficient" [i; z] => pair (nat32 i) (wide z) | _ => None end.
Fixpoint decode_certificate fuel d : option certificate :=
  match fuel with
  | O => None
  | S k => match d with
    | DRecord "KCertificate" [DRecord "KFarkas" [coeffs]] =>
        option_map FarkasSum (list_of decode_coeff coeffs)
    | DRecord "KCertificate" [DRecord "KSplit" [coeffs; constant; below; above]] =>
        cs <- list_of decode_coeff coeffs ;; c <- wide constant ;;
        l <- decode_certificate k below ;; r <- decode_certificate k above ;; Some (IntegerSplit cs c l r)
    | DRecord "KCertificate" [DRecord "KDisjunctionCases" [i; a; b]] =>
        j <- nat32 i ;; x <- decode_certificate k a ;; y <- decode_certificate k b ;; Some (DisjunctionCases j x y)
    | _ => None end
  end.
Fixpoint decode_evidence fuel d : option (evid certificate) :=
  match fuel with
  | O => None
  | S k =>
    let evidence := decode_evidence k in
    let proposition := decode_prop k in
    let term := decode_term k in
    let typ := decode_type k in
    let fact d := match d with DRecord "KArithmeticFact" [p;e] => pair (proposition p) (evidence e) | _ => None end in
    match d with
    | DRecord "KProof" [DRecord "KRefl" []] => Some ERefl
    | DRecord "KProof" [DRecord "KAllI" [t;e]] =>
        ty <- typ t ;; p <- evidence e ;; Some (EAllI ty p)
    | DRecord "KProof" [DRecord "KAllE" [p;e;t]] =>
        q <- proposition p ;; a <- evidence e ;; b <- term t ;; Some (EAllE q a b)
    | DRecord "KProof" [DRecord "KHyp" [i]] => option_map EHyp (nat32 i)
    | DRecord "KProof" [DRecord "KImpI" [p;e]] =>
        q <- proposition p ;; a <- evidence e ;; Some (EImpI q a)
    | DRecord "KProof" [DRecord "KImpE" [p;e;h]] =>
        q <- proposition p ;; a <- evidence e ;; b <- evidence h ;; Some (EImpE q a b)
    | DRecord "KProof" [DRecord "KEqE" [t;lhs;rhs;motive;eq;body]] =>
        ty <- typ t ;; l <- term lhs ;; r <- term rhs ;; m <- proposition motive ;;
        a <- evidence eq ;; b <- evidence body ;; Some (EEqE ty l r m a b)
    | DRecord "KProof" [DRecord "KCondE" [t;c;yes;no;motive;ec;ed]] =>
        ty <- typ t ;; cond <- term c ;; l <- term yes ;; r <- term no ;; m <- proposition motive ;;
        a <- evidence ec ;; b <- evidence ed ;; Some (ECond ty cond l r m a b)
    | DRecord "KProof" [DRecord "KLinear" [facts;cert]] =>
        fs <- list_of fact facts ;; c <- decode_certificate k cert ;; Some (ELin fs c)
    | DRecord "KProof" [DRecord "KAndI" [e;h]] =>
        a <- evidence e ;; b <- evidence h ;; Some (EAndI a b)
    | DRecord "KProof" [DRecord "KAndE" [p;e;take_right]] =>
        q <- proposition p ;; a <- evidence e ;; r <- boolean take_right ;; Some (EAndE q a r)
    | DRecord "KProof" [DRecord "KOrI" [e;take_right]] =>
        a <- evidence e ;; r <- boolean take_right ;; Some (EOrI a r)
    | DRecord "KProof" [DRecord "KOrE" [p;e;l;r]] =>
        q <- proposition p ;; a <- evidence e ;; b <- evidence l ;; c <- evidence r ;; Some (EOrE q a b c)
    | DRecord "KProof" [DRecord "KFalseE" [e]] => option_map EFalseE (evidence e)
    | DRecord "KProof" [DRecord "KInd" [t;zero;step]] =>
        ty <- typ t ;; a <- evidence zero ;; b <- evidence step ;; Some (EInd ty a b)
    | DRecord "KProof" [DRecord "KExI" [t;witness;body;e]] =>
        ty <- typ t ;; w <- term witness ;; p <- proposition body ;; a <- evidence e ;; Some (EExI ty w p a)
    | DRecord "KProof" [DRecord "KExE" [p;e;h]] =>
        q <- proposition p ;; a <- evidence e ;; b <- evidence h ;; Some (EExE q a b)
    | DRecord "KProof" [DRecord "KFloatFact" [row;ts]] =>
        i <- nat32 row ;; tys <- list_of typ ts ;; Some (EFloat i tys)
    | DRecord "KProof" [DRecord "KIntFact" [row;ts]] =>
        i <- nat32 row ;; tys <- list_of typ ts ;; Some (EInt i tys)
    | _ => None end
  end.
Definition decode_definition fuel d : option replay_definition :=
  match d with DRecord "KDefinition" [id;_;parameters;result;body] =>
    i <- nat32 id ;; ps <- list_of (decode_type fuel) parameters ;;
    ty <- decode_type fuel result ;; t <- decode_term fuel body ;;
    Some (ReplayDefinition i ps ty t)
  | _ => None end.
Definition decode_premise fuel d : option (string * prop) :=
  match d with DRecord "OPremise" [_;name;_;_;proposition;_] =>
    pair (bytes name) (decode_prop fuel proposition) | _ => None end.

(* Bounds and arities are enforced before invoking the existing checker.
   The checker still owns validity, typing, substitutions and all proofs. *)
Lemma nat32_exact : forall d n, nat32 d = Some n ->
  d = DNat (N.of_nat n) /\ (N.of_nat n < 4294967296)%N.
Proof.
  intros d n E. destruct d as [tag xs|xs| |x|m|z|b|bs]; cbn [nat32] in E; try discriminate.
  destruct (m <? 4294967296)%N eqn:B; [|discriminate]. inversion E; subst.
  rewrite N2Nat.id. split; [reflexivity|now apply N.ltb_lt].
Qed.
Lemma decode_enum_exact : forall A (table : list A) d v,
  enum_value table d = Some v -> exists n, d = DNat n /\ nth_error table (N.to_nat n) = Some v.
Proof.
  intros A table d v E. destruct d as [tag fs|fs| |x|n|z|b|bs]; cbn [enum_value] in E; try discriminate.
  destruct (n <? N.of_nat (List.length table))%N eqn:B; [|discriminate]. eauto.
Qed.
Theorem decode_type_int_exact : forall fuel w s ty,
  decode_type (S fuel) (DRecord "KType" [DRecord "KIntType" [w;s]]) = Some ty ->
  exists width sign, nat16 w = Some width /\ decode_signed s = Some sign /\ ty = TInt width sign.
Proof.
  intros. cbn [decode_type RefinementWire.bind] in H.
  destruct (nat16 w) as [width|] eqn:W; [|discriminate].
  destruct (decode_signed s) as [sign|] eqn:S; [|discriminate]. inversion H; subst. eauto.
Qed.
Theorem decode_type_indexed_exact : forall fuel elem extent ty,
  decode_type (S fuel) (DRecord "KType" [DRecord "KIndexedType" [DList [elem];extent]]) = Some ty ->
  exists t z, decode_type fuel elem = Some t /\ wide extent = Some z /\ (0 <= z)%Z /\ ty = TIndexed t (Z.to_nat z).
Proof.
  intros. cbn [decode_type RefinementWire.bind] in H.
  destruct (decode_type fuel elem) as [t|] eqn:T; [|discriminate].
  destruct (wide extent) as [z|] eqn:Z0; [|discriminate]. cbn [RefinementWire.bind] in H. destruct (0 <=? z)%Z eqn:B; [|discriminate].
  inversion H; subst. exists t,z. repeat split; try reflexivity. now apply Z.leb_le.
Qed.
Theorem decode_projection_exact : forall fuel domain index subject t,
  decode_term (S fuel) (DRecord "KTerm" [DRecord "KProjection" [domain;index;DList [subject]]]) = Some t ->
  exists ty i u, decode_type fuel domain = Some ty /\ nat32 index = Some i /\ decode_term fuel subject = Some u /\ t = Proj ty i u.
Proof.
  intros. cbn [decode_term RefinementWire.bind] in H.
  destruct (decode_type fuel domain) as [ty|] eqn:T; [|discriminate].
  destruct (nat32 index) as [i|] eqn:I; [|discriminate].
  destruct (decode_term fuel subject) as [u|] eqn:U; [|discriminate]. inversion H; subst. eauto 8.
Qed.
Theorem decode_element_exact : forall fuel domain subject index t,
  decode_term (S fuel) (DRecord "KTerm" [DRecord "KElement" [domain;DList [subject;index]]]) = Some t ->
  exists ty u i, decode_type fuel domain = Some ty /\ decode_term fuel subject = Some u /\ decode_term fuel index = Some i /\ t = Elem ty u i.
Proof.
  intros. cbn [decode_term RefinementWire.bind] in H.
  destruct (decode_type fuel domain) as [ty|] eqn:T; [|discriminate].
  destruct (decode_term fuel subject) as [u|] eqn:U; [|discriminate].
  destruct (decode_term fuel index) as [i|] eqn:I; [|discriminate]. inversion H; subst. eauto 8.
Qed.
Theorem decode_forall_exact : forall fuel t body p,
  decode_prop (S fuel) (DRecord "KProp" [DRecord "KForall" [t;body]]) = Some p ->
  exists ty q, decode_type fuel t = Some ty /\ decode_prop fuel body = Some q /\ p = PAll ty q.
Proof.
  intros. cbn [decode_prop RefinementWire.bind] in H.
  destruct (decode_type fuel t) as [ty|] eqn:T; [|discriminate].
  destruct (decode_prop fuel body) as [q|] eqn:Q; [|discriminate]. inversion H; subst. eauto.
Qed.
Theorem decode_induction_exact : forall fuel t z s e,
  decode_evidence (S fuel) (DRecord "KProof" [DRecord "KInd" [t;z;s]]) = Some e ->
  exists ty zero step, decode_type fuel t = Some ty /\ decode_evidence fuel z = Some zero /\
    decode_evidence fuel s = Some step /\ e = EInd ty zero step.
Proof.
  intros. cbn [decode_evidence RefinementWire.bind] in H.
  destruct (decode_type fuel t) as [ty|] eqn:T; [|discriminate].
  destruct (decode_evidence fuel z) as [zero|] eqn:Z0; [|discriminate].
  destruct (decode_evidence fuel s) as [step|] eqn:S; [|discriminate]. inversion H; subst. eauto 8.
Qed.
Theorem decode_definition_exact : forall fuel id name ps rt body def,
  decode_definition fuel (DRecord "KDefinition" [id;name;ps;rt;body]) = Some def ->
  exists i ts ty b, nat32 id = Some i /\ list_of (decode_type fuel) ps = Some ts /\
    decode_type fuel rt = Some ty /\ decode_term fuel body = Some b /\ def = ReplayDefinition i ts ty b.
Proof.
  intros. cbn [decode_definition RefinementWire.bind] in H.
  destruct (nat32 id) as [i|] eqn:I; [|discriminate].
  destruct (list_of (decode_type fuel) ps) as [ts|] eqn:Ps; [|discriminate].
  destruct (decode_type fuel rt) as [ty|] eqn:T; [|discriminate].
  destruct (decode_term fuel body) as [b|] eqn:B; [|discriminate]. inversion H; subst. eauto 10.
Qed.
End CompilationKernelDecode.

(* Induction over the C++ syntax trees, with a hypothesis for every tree a
   constructor holds in a list. *)
From Stdlib Require Import String List ZArith Bool.
From CppL Require Import NativeCxxSyntax.
Import ListNotations.

Definition held {A} (R : A -> Prop) (o : option A) : Prop := match o with Some a => R a | None => True end.

Section Induction.

Variables (E : expr -> Prop) (S : stmt -> Prop) (I : init -> Prop) (C : condition -> Prop).

Hypothesis HInt : forall z s, E (EInt z s).
Hypothesis HBool : forall b, E (EBool b).
Hypothesis HStr : forall s, E (EStr s).
Hypothesis HChr : forall z, E (EChr z).
Hypothesis HNull : E ENull.
Hypothesis HThis : E EThis.
Hypothesis HId : forall x ts, E (EId x ts).
Hypothesis HMember : forall a f, E a -> E (EMember a f).
Hypothesis HArrow : forall a f, E a -> E (EArrow a f).
Hypothesis HIndex : forall a b, E a -> E b -> E (EIndex a b).
Hypothesis HCall : forall f es, E f -> Forall E es -> E (ECall f es).
Hypothesis HBraced : forall t es, Forall E es -> E (EBraced t es).
Hypothesis HList : forall es, Forall E es -> E (EList es).
Hypothesis HUn : forall o a, E a -> E (EUn o a).
Hypothesis HBin : forall o a b, E a -> E b -> E (EBin o a b).
Hypothesis HAssign : forall a b, E a -> E b -> E (EAssign a b).
Hypothesis HOpAssign : forall o a b, E a -> E b -> E (EOpAssign o a b).
Hypothesis HCond : forall c a b, E c -> E a -> E b -> E (ECond c a b).
Hypothesis HCast : forall t a, E a -> E (ECast t a).
Hypothesis HExpand : forall a, E a -> E (EExpand a).
Hypothesis HLambda : forall cs ps r b, S b -> E (ELambda cs ps r b).
Hypothesis HFunction : forall i, E (EFunction i).
Hypothesis HMethod : forall a t c i, E a -> E (EMethod a t c i).

Hypothesis HSkip : S SSkip.
Hypothesis HSeq : forall a b, S a -> S b -> S (SSeq a b).
Hypothesis HBlock : forall a, S a -> S (SBlock a).
Hypothesis HExpr : forall e, E e -> S (SExpr e).
Hypothesis HDecl : forall t x i, I i -> S (SDecl t x i).
Hypothesis HBind : forall t xs e, E e -> S (SBind t xs e).
Hypothesis HUsing : forall x t, S (SUsing x t).
Hypothesis HStaticAssert : S SStaticAssert.
Hypothesis HReturn : forall o, held E o -> S (SReturn o).
Hypothesis HReturnList : forall es, Forall E es -> S (SReturnList es).
Hypothesis HIf : forall k f c a b, S f -> C c -> S a -> S b -> S (SIf k f c a b).
Hypothesis HWhile : forall c a, C c -> S a -> S (SWhile c a).
Hypothesis HFor : forall f c e a, S f -> E c -> E e -> S a -> S (SFor f c e a).
Hypothesis HForRange : forall t xs e a, E e -> S a -> S (SForRange t xs e a).
Hypothesis HSwitch : forall e gs, E e -> Forall (fun g => S (snd g)) gs -> S (SSwitch e gs).
Hypothesis HBreak : S SBreak.
Hypothesis HContinue : S SContinue.
Hypothesis HThrow : forall o, held E o -> S (SThrow o).
Hypothesis HTry : forall a hs, S a -> Forall (fun h => S (snd h)) hs -> S (STry a hs).

Hypothesis HNone : I INone.
Hypothesis HEq : forall e, E e -> I (IEq e).
Hypothesis HParen : forall es, Forall E es -> I (IParen es).
Hypothesis HBrace : forall es, Forall E es -> I (IBrace es).

Hypothesis HTest : forall e, E e -> C (CExpr e).
Hypothesis HTestDecl : forall t x e, E e -> C (CDecl t x e).

Fixpoint expr_cases (e : expr) : E e :=
  let all := fix all (es : list expr) : Forall E es :=
    match es with [] => Forall_nil _ | e :: es => Forall_cons _ (expr_cases e) (all es) end in
  match e with
  | EInt z s => HInt z s
  | EBool b => HBool b
  | EStr s => HStr s
  | EChr z => HChr z
  | ENull => HNull
  | EThis => HThis
  | EId x ts => HId x ts
  | EMember a f => HMember a f (expr_cases a)
  | EArrow a f => HArrow a f (expr_cases a)
  | EIndex a b => HIndex a b (expr_cases a) (expr_cases b)
  | ECall f es => HCall f es (expr_cases f) (all es)
  | EBraced t es => HBraced t es (all es)
  | EList es => HList es (all es)
  | EUn o a => HUn o a (expr_cases a)
  | EBin o a b => HBin o a b (expr_cases a) (expr_cases b)
  | EAssign a b => HAssign a b (expr_cases a) (expr_cases b)
  | EOpAssign o a b => HOpAssign o a b (expr_cases a) (expr_cases b)
  | ECond c a b => HCond c a b (expr_cases c) (expr_cases a) (expr_cases b)
  | ECast t a => HCast t a (expr_cases a)
  | EExpand a => HExpand a (expr_cases a)
  | ELambda cs ps r b => HLambda cs ps r b (stmt_cases b)
  | EFunction i => HFunction i
  | EMethod a t c i => HMethod a t c i (expr_cases a)
  end
with stmt_cases (s : stmt) : S s :=
  let all := fix all (es : list expr) : Forall E es :=
    match es with [] => Forall_nil _ | e :: es => Forall_cons _ (expr_cases e) (all es) end in
  let maybe (o : option expr) : held E o := match o with Some e => expr_cases e | None => Logic.I end in
  match s with
  | SSkip => HSkip
  | SSeq a b => HSeq a b (stmt_cases a) (stmt_cases b)
  | SBlock a => HBlock a (stmt_cases a)
  | SExpr e => HExpr e (expr_cases e)
  | SDecl t x i => HDecl t x i (init_cases i)
  | SBind t xs e => HBind t xs e (expr_cases e)
  | SUsing x t => HUsing x t
  | SStaticAssert => HStaticAssert
  | SReturn o => HReturn o (maybe o)
  | SReturnList es => HReturnList es (all es)
  | SIf k f c a b => HIf k f c a b (stmt_cases f) (condition_cases c) (stmt_cases a) (stmt_cases b)
  | SWhile c a => HWhile c a (condition_cases c) (stmt_cases a)
  | SFor f c e a => HFor f c e a (stmt_cases f) (expr_cases c) (expr_cases e) (stmt_cases a)
  | SForRange t xs e a => HForRange t xs e a (expr_cases e) (stmt_cases a)
  | SSwitch e gs => HSwitch e gs (expr_cases e)
      ((fix groups (gs : list (list label * stmt)) : Forall (fun g => S (snd g)) gs :=
          match gs with
          | [] => Forall_nil _
          | (ls, b) :: gs => Forall_cons (ls, b) (stmt_cases b) (groups gs)
          end) gs)
  | SBreak => HBreak
  | SContinue => HContinue
  | SThrow o => HThrow o (maybe o)
  | STry a hs => HTry a hs (stmt_cases a)
      ((fix handlers (hs : list (option cty * stmt)) : Forall (fun h => S (snd h)) hs :=
          match hs with
          | [] => Forall_nil _
          | (t, b) :: hs => Forall_cons (t, b) (stmt_cases b) (handlers hs)
          end) hs)
  end
with init_cases (i : init) : I i :=
  let all := fix all (es : list expr) : Forall E es :=
    match es with [] => Forall_nil _ | e :: es => Forall_cons _ (expr_cases e) (all es) end in
  match i with
  | INone => HNone
  | IEq e => HEq e (expr_cases e)
  | IParen es => HParen es (all es)
  | IBrace es => HBrace es (all es)
  end
with condition_cases (c : condition) : C c :=
  match c with
  | CExpr e => HTest e (expr_cases e)
  | CDecl t x e => HTestDecl t x e (expr_cases e)
  end.

Theorem syntax_induction : (forall e, E e) /\ (forall s, S s) /\ (forall i, I i) /\ (forall c, C c).
Proof. exact (conj expr_cases (conj stmt_cases (conj init_cases condition_cases))). Qed.

End Induction.

(* The same traversal checks just stack discipline, or also the bodies
   carried by functions in the local environment. A recursive lambda
   captures its outer environment. The self link is added only at entry. *)
From Stdlib Require Import List String Bool ZArith.
From CppL Require Import NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxMachine
  NativeCxxSemantics NativeKernelProgram NativeUnrMachine NativeUnrMarks.
From CppL Require NativeUnrRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Abbreviation marks := NativeUnrRun.kernel_marks.

Class inspection := { inspect_bodies : bool }.
#[global] Instance stack_only : inspection | 100 := {| inspect_bodies := false |}.
Definition with_closures : inspection := {| inspect_bodies := true |}.

Definition ordinary (i : positive) := negb (mark_begins marks i || Pos.eqb i 88).

Definition check_scope := Scope [""] "" "kernel/src/check.cpp" [].

Definition safe_operand (r : rv) :=
  match r with RVal _ => True | RLoc p => path p <> [] | RMove _ => False end.

Definition push_form e :=
  match e with
  | EArrow a f => negb (iterator_here marks check_scope a) && negb (NativeCxxParser.member_of f (reference_fields kernel_tables))
  | EMember (EId x _) f => String.eqb x "fact" && negb (NativeCxxParser.member_of f (reference_fields kernel_tables))
  | EBraced _ _ => true
  | _ => false
  end.

Definition pushing i :=
  match mark_at marks i with
  | Some mk => match mark_role mk with Method m => String.eqb m "push_back" | _ => false end
  | None => false
  end.

Definition push_args (args : list rv) :=
  match args with [_; r] => safe_operand r | _ => True end.

Definition push_site (f : expr) (es : list expr) :=
  match f with
  | EMember (EId x _) m =>
      if String.eqb m "push_back" && existsb (String.eqb x) ["locals"; "facts"; "assumptions"]
      then match es with [e] => push_form e | _ => false end else true
  | _ => true
  end.

(* No lambda in the captured program declares a marked object. This
   test avoids ascribing a function's scope to unrelated code. *)
Definition unmarked_locals (s : stmt) :=
  forallb (fun b => match named_class (mk_classes marks) (snd b) with
                    | Some _ => false | None => true end) (stmt_binders s).

Section Inspection.
Context {review : inspection}.

Definition call_number i := ordinary i && negb (pushing i && inspect_bodies).

Definition calling i args (rest : Prop) :=
  if inspect_bodies then (pushing i = true -> push_args args) /\ rest else rest.

Lemma calling_checked : forall i args (rest : Prop),
  (inspect_bodies = true -> pushing i = true -> push_args args) -> rest -> calling i args rest.
Proof.
  intros i args rest Check Ret. unfold calling.
  destruct inspect_bodies; [exact (conj (Check eq_refl) Ret)|exact Ret].
Qed.

Lemma calling_rest : forall i args rest, calling i args rest -> rest.
Proof. intros i args rest. unfold calling. destruct inspect_bodies; [apply proj2|auto]. Qed.

Definition check_body (s : stmt) (code : bool) :=
  if inspect_bodies then unmarked_locals s && code else true.

Fixpoint numbers (e : expr) : bool :=
  match e with
  | ELambda _ _ _ body => check_body body (instructions body)
  | EFunction i => call_number i
  | EMethod a _ _ i => numbers a && call_number i
  | EMember a _ | EArrow a _ | EUn _ a | ECast _ a => numbers a
  | EIndex a b | EBin _ a b | EAssign a b | EOpAssign _ a b => numbers a && numbers b
  | ECond c a b => numbers c && numbers a && numbers b
  | ECall f es => numbers f && forallb numbers es && (if inspect_bodies then push_site f es else true)
  | EBraced _ es | EList es => forallb numbers es
  | _ => true
  end
with instructions (s : stmt) : bool :=
  match s with
  | SSeq a b => instructions a && instructions b
  | SBlock a => instructions a
  | SExpr e | SBind _ _ e | SReturn (Some e) => numbers e
  | SDecl _ _ i => init_ok i
  | SReturnList es => forallb numbers es
  | SIf _ first c a b => instructions first && condition_ok c && instructions a && instructions b
  | SWhile c a => condition_ok c && instructions a
  | SFor first c e a => instructions first && numbers c && numbers e && instructions a
  | SForRange _ _ e a => numbers e && instructions a
  | SSwitch e gs => numbers e && forallb (fun g => instructions (snd g)) gs
  | STry a hs => instructions a && forallb (fun h => instructions (snd h)) hs
  | _ => true
  end
with init_ok (i : init) : bool :=
  match i with INone => true | IEq e => numbers e | IBrace es | IParen es => forallb numbers es end
with condition_ok (c : condition) : bool :=
  match c with CExpr e | CDecl _ _ e => numbers e end.

Definition checked_text (s : stmt) := check_body s (instructions s).

Inductive authorized : lambda -> Prop :=
| Captured self sc kind ps body env :
    checked_text body = true ->
    (forall x f, assoc x env = Some (LFun f) -> inspect_bodies = true -> authorized f) ->
    authorized (Lambda self sc kind ps body env).

Definition allowed f := inspect_bodies = true -> authorized f.

Definition linked (env : links) :=
  forall x f, assoc x env = Some (LFun f) -> allowed f.

Definition applying f (rest : Prop) :=
  if inspect_bodies then authorized f /\ rest else rest.

Lemma applying_checked : forall f (rest : Prop), allowed f -> rest -> applying f rest.
Proof.
  intros f rest A R. unfold applying. destruct inspect_bodies eqn:B; [exact (conj (A B) R)|exact R].
Qed.

Lemma applying_rest : forall f rest, applying f rest -> rest.
Proof. intros f rest. unfold applying. destruct inspect_bodies; [apply proj2|auto]. Qed.

Lemma linked_empty : linked [].
Proof. intros x f H. discriminate. Qed.

Lemma linked_cons : forall x l env, linked env ->
  (match l with LFun f => allowed f | _ => True end) -> linked ((x,l)::env).
Proof.
  intros x l env E A y f. cbn [assoc]. destruct (String.eqb y x).
  - intro H. injection H as ->. exact A.
  - apply E.
Qed.

End Inspection.

(* The same traversal checks just stack discipline, or also the bodies
   carried by functions in the local environment. A recursive lambda
   captures its outer environment. The self link is added only at entry. *)
From Stdlib Require Import List String Bool ZArith.
From CppL Require Import NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxMachine
  NativeCxxSemantics NativeKernelProgram NativeUnrMachine NativeUnrMarks.
From CppL Require NativeUnrRun NativeCxxAllocationProgram.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Abbreviation marks := NativeUnrRun.kernel_marks.

Class inspection := { inspect_bodies : bool }.
#[global] Instance stack_only : inspection | 100 := {| inspect_bodies := false |}.
Definition with_closures : inspection := {| inspect_bodies := true |}.

(* The definition entry can be checked with a smaller set of calls.
   The two original inspections retain every entry. *)
Inductive traversal := Inspect (r : inspection) | WithoutCheck | SelectProof (allowed_proof : place -> Prop).
Definition WithoutPairs := SelectProof (fun _ => True).
Existing Class traversal.
Coercion Inspect : inspection >-> traversal.
#[global] Instance usual {r : inspection} : traversal | 100 := Inspect r.

Definition inspect_code {review : traversal} :=
  match review with Inspect r => @inspect_bodies r | WithoutCheck | SelectProof _ => true end.
Definition all_entries {review : traversal} :=
  match review with Inspect _ | SelectProof _ => true | WithoutCheck => false end.

Definition outside_check j := negb (Pos.eqb j 321 || Pos.eqb j 323).
(* This traversal checks check_under at its actual entry, preserving
   the binding of proof, instead of abstracting over all lexical scopes. *)
Definition body_selected {review : traversal} j :=
  match review with
  | SelectProof _ => negb (Pos.eqb j 321)
  | _ => outside_check j || all_entries
  end.
Definition entry_number i := fst (entry_of (mk_limit marks) i).
Definition included {review : traversal} i := outside_check (entry_number i) || all_entries.
Lemma include_all : forall (r : inspection) i, @included r i = true.
Proof. intros. unfold included. apply orb_true_r. Qed.

Class observation := { record_sizes : bool; record_exits : bool }.
#[global] Instance unobserved : observation | 100 := {| record_sizes := false; record_exits := false |}.
Definition with_sizes : observation := {| record_sizes := true; record_exits := false |}.
Definition with_exits : observation := {| record_sizes := false; record_exits := true |}.

(* UntilFacts stops before a matching facts declaration. UntilReserve
   follows the constructor and count operand up to the reserve, then
   resumes the inspection for subsequent calls at the same address. *)
Inductive monitor := Scan (o : observation) | UntilFacts (addr : nat) | UntilReserve (addr : nat).
Existing Class monitor.
Coercion Scan : observation >-> monitor.
#[global] Instance scanning {o : observation} : monitor | 100 := Scan o.
Definition records {watch : monitor} :=
  match watch with Scan o => @record_sizes o | UntilFacts _ | UntilReserve _ => true end.
Definition exits {watch : monitor} :=
  match watch with Scan o => @record_exits o | UntilFacts _ | UntilReserve _ => false end.
Definition paired {watch : monitor} :=
  match watch with Scan _ => false | UntilFacts _ | UntilReserve _ => true end.
Definition separate {watch : monitor} (r : rv) :=
  match watch with
  | Scan _ => True
  | UntilFacts addr | UntilReserve addr => forall p, r = RLoc p -> addr <> root p
  end.

Definition facts_open (a b : stmt) :=
  match a, b with
  | SDecl (TyName t [TyName c []]) x INone,
      SSeq (SExpr (ECall (EMember (EId y []) m) es)) _ =>
      String.eqb t "FrameBuffer" && String.eqb c "Proposition" &&
      String.eqb x "facts" && String.eqb y "facts" && String.eqb m "reserve"
  | _, _ => false
  end.

(* A marked reserve is only ever asked for the size of the facts
   field. Other calls named reserve need not be FrameBuffer members. *)
Definition size_site (f : expr) (es : list expr) :=
  match f with
  | EMember (EId x _) "reserve" =>
      if existsb (String.eqb x) ["locals"; "facts"; "assumptions"] then
        match es with
        | [ECall (EMember (EArrow (EId a []) f) m) []] =>
            String.eqb a "arithmetic" && String.eqb f "facts" && String.eqb m "size"
        | _ => false end
      else true
  | _ => true end.

Definition size_check {watch : monitor} (f : expr) es :=
  size_site f es &&
    match f with
    | EMember (EId x _) "reserve" =>
        negb (paired && existsb (String.eqb x) ["locals"; "facts"; "assumptions"])
    | _ => true end.

Definition pair_site (a b : stmt) :=
  facts_open a b &&
    match b with SSeq (SExpr (ECall f es)) _ => size_site f es | _ => false end.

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
Context {review : traversal} {watch : monitor}.

Definition tracing := inspect_code && records.
Definition call_number i := ordinary i && negb (pushing i && inspect_code) &&
  negb (Pos.eqb i 95 && tracing) && included i.

Definition calling i args (rest : Prop) :=
  let check := if inspect_code then (pushing i = true -> push_args args) /\ rest else rest in
  if all_entries then check else
    (mark_begins marks i = false /\ outside_check (entry_number i) = true) /\ check.

Lemma calling_valid : forall i args (rest : Prop),
  included i = true -> (all_entries = false -> mark_begins marks i = false) ->
  (inspect_code = true -> pushing i = true -> push_args args) -> rest -> calling i args rest.
Proof.
  intros i args rest InScope Plain Check Ret. unfold calling.
  assert (H : if inspect_code then (pushing i = true -> push_args args) /\ rest else rest).
  { destruct inspect_code; [exact (conj (Check eq_refl) Ret)|exact Ret]. }
  unfold included in InScope. destruct all_entries; [exact H|].
  rewrite orb_false_r in InScope. exact (conj (conj (Plain eq_refl) InScope) H).
Qed.

Lemma calling_rest : forall i args rest, calling i args rest -> rest.
Proof.
  intros i args rest. unfold calling.
  destruct all_entries, inspect_code; intros H; [exact (proj2 H)|exact H|exact (proj2 (proj2 H))|exact (proj2 H)].
Qed.

Lemma calling_map : forall i args (P Q : Prop), (P -> Q) -> calling i args P -> calling i args Q.
Proof.
  intros i args P Q Map H. unfold calling in *.
  destruct all_entries, inspect_code; intuition.
Qed.

Definition check_body (s : stmt) (code : bool) :=
  if inspect_code then unmarked_locals s && code else true.

Fixpoint numbers (e : expr) : bool :=
  match e with
  | ELambda _ _ _ body => check_body body (instructions body)
  | EFunction i => call_number i
  | EMethod a _ _ i => numbers a && call_number i
  | EMember a _ | EArrow a _ | EUn _ a | ECast _ a => numbers a
  | EIndex a b | EBin _ a b | EAssign a b | EOpAssign _ a b => numbers a && numbers b
  | ECond c a b => numbers c && numbers a && numbers b
  | ECall f es => numbers f && forallb numbers es && (if inspect_code then push_site f es else true) && (if tracing then size_check f es else true)
  | EBraced _ es | EList es => forallb numbers es
  | _ => true
  end
with instructions (s : stmt) : bool :=
  match s with
  | SSeq a b =>
      if paired && inspect_code && pair_site a b then
        match review with SelectProof _ => false | _ =>
          match b with SSeq _ tail => instructions tail | _ => false end end
      else instructions a && instructions b
  | SBlock a => instructions a
  | SExpr e | SBind _ _ e | SReturn (Some e) => numbers e
  | SDecl _ _ i => init_ok i
  | SReturnList es => forallb numbers es
  | SIf _ first c a b => instructions first && condition_ok c && instructions a && instructions b
  | SWhile c a => condition_ok c && instructions a
  | SFor first c e a => instructions first && numbers c && numbers e && instructions a
  | SForRange _ _ e a => numbers e && instructions a
  | SSwitch e gs => numbers e && forallb (fun g => instructions (snd g)) gs
  | STry a hs => instructions a && forallb (fun h => instructions (snd h)) hs &&
      (if exits then forallb (fun h => NativeCxxAllocationProgram.propagates (fst h)) hs else true)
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
    (forall x f, assoc x env = Some (LFun f) -> inspect_code = true -> authorized f) ->
    authorized (Lambda self sc kind ps body env).

Definition allowed f := inspect_code = true -> authorized f.

Definition linked (env : links) :=
  forall x f, assoc x env = Some (LFun f) -> allowed f.

Definition applying f (rest : Prop) :=
  if inspect_code then authorized f /\ rest else rest.

Lemma applying_checked : forall f (rest : Prop), allowed f -> rest -> applying f rest.
Proof.
  intros f rest A R. unfold applying. destruct inspect_code eqn:B; [exact (conj (A B) R)|exact R].
Qed.

Lemma applying_rest : forall f rest, applying f rest -> rest.
Proof. intros f rest. unfold applying. destruct inspect_code; [apply proj2|auto]. Qed.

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

Lemma calling_checked : forall {r : inspection} i args (rest : Prop),
  (@inspect_bodies r = true -> pushing i = true -> push_args args) -> rest -> @calling r i args rest.
Proof. intros r i args rest Guard Ret. exact (@calling_valid r i args rest (include_all r i) (fun E => False_rect _ (diff_true_false E)) Guard Ret). Qed.

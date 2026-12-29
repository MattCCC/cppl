(* The same traversal checks just stack discipline, or also the bodies
   carried by functions in the local environment. A recursive lambda
   captures its outer environment. The self link is added only at entry. *)
From Stdlib Require Import List String Bool ZArith.
From CppL Require Import NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxMachine
  NativeCxxSemantics NativeKernelProgram NativeUnrMachine NativeUnrMarks NativeKernelEncoding NativeKernelLinearState.
From CppL Require KernelEntry NativeUnrSource NativeKernelBoxes.
From CppL Require NativeUnrRun NativeCxxAllocationProgram.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Abbreviation marks := NativeUnrRun.kernel_marks.

Class inspection := { inspect_bodies : bool }.
#[global] Instance stack_only : inspection | 100 := {| inspect_bodies := false |}.
Definition with_closures : inspection := {| inspect_bodies := true |}.

(* A recursive check reads evidence from a fact or follows the node
   pointer of a rule. The public entry supplies proof itself. Record the
   fifth operand even when other operands run first. *)
Definition argument_name (x : string) :=
  negb (String.eqb x "std::is_same_v") &&
  negb (existsb (fun row => String.eqb x (snd row)) (tb_iterators (mk_tables marks))) &&
  negb (existsb (fun row => existsb (fun f => String.eqb x (fld_name f))
    (cls_fields (snd row))) (FMapPositive.PositiveMap.elements (nm_classes kernel_names))).

Definition argument_form e :=
  match e with
  | EUn UDeref (EMember (EId x []) f) => String.eqb x "fact" && String.eqb f "evidence"
  | EUn UDeref (EArrow (EId x []) f) =>
      argument_name x && negb (NativeCxxParser.member_of f (reference_fields kernel_tables)) &&
      match intern kernel_names f with Some _ => true | None => false end
  | _ => false end.

Definition argument_list es :=
  match es with [_;_;_;_;e;_;_] => argument_form e | _ => false end.

Definition evaluated sc env :=
  NativeUnrSource.eval kernel_names kernel_global kernel_layout kernel_tables marks sc env.
Definition source_binding env x p := exists t, assoc x env = Some (LObj t p) \/ assoc x env = Some (LRef t p).
Definition source_named env e :=
  match e with
  | EUn UDeref (EMember (EId x []) _) | EUn UDeref (EArrow (EId x []) _) =>
      exists p, source_binding env x p
  | _ => False end.
Definition source_box env e M b :=
  match e with
  | EUn UDeref (EMember (EId x []) _) =>
      exists p, source_binding env x p /\ b = NativeCxxValue.member p F_evidence
  | EUn UDeref (EArrow (EId x []) f) =>
      exists a p g, source_binding env x a /\ fetch M a = Some (VPtr (Some p)) /\
        intern kernel_names f = Some g /\ b = NativeCxxValue.member p g
  | _ => False end.
Definition opens_box M b r :=
  forall v, fetch M b = Some (box v) ->
    exists cl, lookup (root b) M = Some cl /\
      r = RLoc (extend (generation cl) (NativeCxxValue.member b F_own) POwn).
Definition operand_origin (seen : config -> Prop) env sc e r :=
  source_named env e /\ exists K s h, seen (Running (evaluated sc env e h) K s) /\
    forall b, source_box env e (memory s) b -> opens_box (memory s) b r.
Definition source_argument (seen : config -> Prop) (public : rv -> Prop) args :=
  List.length args = 7 -> forall r, nth_error args 4 = Some r ->
    public r \/ exists sc env e, argument_form e = true /\ operand_origin seen env sc e r.

Definition requirement := option (links -> expr -> Prop).
Definition requested (guard : requirement) env e :=
  match guard with Some check => check env e | None => True end.
Definition traced_argument (guard : requirement) (seen : config -> Prop) (public : rv -> Prop) args :=
  match guard with
  | None => source_argument seen public args
  | Some check => List.length args = 7 -> forall r, nth_error args 4 = Some r ->
      public r \/ exists sc env e, argument_form e = true /\ check env e /\ operand_origin seen env sc e r
  end.

(* The direct dereference cases use Part, except for borrowed
   pointers and iterators. A class object must use operator*. *)
Definition plain_subject w :=
  match w with
  | VObj c _ => negb (Pos.eqb c C_Box)
  | VPtr (Some _) | VIter _ _ => false
  | _ => true end.
Definition opens_part M b r :=
  forall w, fetch M b = Some w -> plain_subject w = true ->
    exists gen st, r = RLoc (extend gen b st).

(* In the guarded traversal an empty Box transfers control to the
   exception path. The continuation of operator* is never entered. *)
Definition protected_origin (seen : config -> Prop) env sc e r :=
  source_named env e /\ exists K s h, seen (Running (evaluated sc env e h) K s) /\
    (forall b, source_box env e (memory s) b -> opens_box (memory s) b r) /\
    (forall b, source_box env e (memory s) b -> fetch (memory s) b <> Some NativeKernelBoxes.empty_box) /\
    (forall b, source_box env e (memory s) b -> opens_part (memory s) b r).
Definition recorded_argument (guard : requirement) (seen : config -> Prop) (public : rv -> Prop) args :=
  match guard with
  | None => source_argument seen public args
  | Some check => List.length args = 7 -> forall r, nth_error args 4 = Some r ->
      public r \/ exists sc env e, argument_form e = true /\ check env e /\ protected_origin seen env sc e r
  end.
Lemma forget_protection : forall seen env sc e r,
  protected_origin seen env sc e r -> operand_origin seen env sc e r.
Proof.
  intros * [Names (K & s & h & Seen & Opens & _)]. split; [exact Names|].
  exists K,s,h. exact (conj Seen Opens).
Qed.

(* The definition entry can be checked with a smaller set of calls.
   The two original inspections retain every entry. *)
Record updates := Updates {
  writable_at : nat -> Prop;
  key_at : nat -> Prop
}.
Coercion writable_at : updates >-> Funclass.

Definition non_index v :=
  match v with VInt _ _ | VUninit _ => false | _ => true end.
Definition put_number i := Pos.eqb i 136 || Pos.eqb i 137.
Definition put_method m := String.eqb m "try_emplace" || String.eqb m "emplace".
Definition put_arguments (sites : updates) (i : positive) args :=
  match args with
  | RLoc p :: tail => NativeCxxValue.path p = [PField F_values_] ->
      i = 137%positive /\
      forall q rest, tail = RLoc q :: rest -> q = at_cell (root q) /\ key_at sites (root q)
  | _ => True end.

Inductive traversal := Inspect (r : inspection) | WithoutCheck | SelectProof (allowed_proof : place -> Prop)
  | TraceAt (seen : config -> Prop) (public : rv -> Prop) (guard : requirement)
  | TraceExchange (home : nat -> Prop)
  | TraceUpdates (writable : updates) (local_check : stmt -> bool)
  | ClientRegion.
Definition TraceArguments seen public := TraceAt seen public None.
Definition WithoutPairs := SelectProof (fun _ => True).
Existing Class traversal.
Coercion Inspect : inspection >-> traversal.
#[global] Instance usual {r : inspection} : traversal | 100 := Inspect r.

Definition inspect_code {review : traversal} :=
  match review with Inspect r => @inspect_bodies r | WithoutCheck | ClientRegion | SelectProof _ | TraceAt _ _ _ | TraceExchange _ | TraceUpdates _ _ => true end.
Definition all_entries {review : traversal} :=
  match review with Inspect _ | SelectProof _ | TraceAt _ _ _ | TraceExchange _ | TraceUpdates _ _ => true | WithoutCheck | ClientRegion => false end.

(* Check a call tree without container dispatch. A helper may enter only
   functions in plain scopes. The two boundary functions call into the
   container clients. Closure of the selected bodies is checked below
   by the same traversal as the public entries. *)
Definition plain_scope (sc : scope) :=
  let t := mk_tables marks in
  negb (existsb (fun row => scope_eqb sc (fst (fst row))) (mk_objects marks) ||
        existsb (fun row => scope_eqb sc (fst row)) (tb_places t) ||
        existsb (fun row => scope_eqb sc (fst row)) (tb_iterators t) ||
        existsb (fun row => scope_eqb sc (fst row)) (tb_given t)).
Definition client_number (i : positive) :=
  match mark_at marks i, table_at marks i, kernel_function i with
  | None,None,Some f => negb (Pos.eqb i 318 || Pos.eqb i 465) &&
      Pos.ltb i (mk_limit marks) && plain_scope (scope_of f)
  | _,_,_ => false
  end.
Definition client_only {review : traversal} := match review with ClientRegion => true | _ => false end.
Definition valid_scope {review : traversal} (sc : scope) := client_only = true -> plain_scope sc = true.
Definition valid_code {review : traversal} (code : N) := client_only = true -> code = 0%N.
Lemma unrestricted {review : traversal} : all_entries = true -> client_only = false.
Proof. destruct review; reflexivity || discriminate. Qed.

Definition outside_check j := negb (Pos.eqb j 321 || Pos.eqb j 323).
(* This traversal checks check_under at its actual entry, preserving
   the source_binding of proof, instead of abstracting over all lexical scopes. *)
Definition body_selected {review : traversal} j :=
  match review with
  | ClientRegion => client_number j
  | SelectProof _ => negb (Pos.eqb j 321)
  | TraceAt _ _ _ => outside_check j
  | TraceUpdates _ _ => Pos.eqb j KernelEntry.entry_point
  | TraceExchange _ => negb (Pos.eqb j 321 || Pos.eqb j 305 || Pos.eqb j 367)
  | _ => outside_check j || all_entries
  end.
Definition entry_number i := fst (entry_of (mk_limit marks) i).
Definition included {review : traversal} i :=
  if client_only then client_number i else
  ((negb (put_number (entry_number i)) || match review with TraceUpdates _ _ => false | _ => true end) &&
   outside_check (entry_number i)) ||
  match review with
  | TraceUpdates _ _ => negb (put_number (entry_number i))
  | TraceAt _ _ _ => false
  | _ => all_entries end.
Lemma include_all : forall (r : inspection) i, @included r i = true.
Proof. intros. unfold included. cbn [client_only]. apply orb_true_r. Qed.

Class observation := { record_sizes : bool; record_exits : bool }.
#[global] Instance unobserved : observation | 100 := {| record_sizes := false; record_exits := false |}.
Definition with_sizes : observation := {| record_sizes := true; record_exits := false |}.
Definition with_exits : observation := {| record_sizes := false; record_exits := true |}.

(* UntilFacts stops before a matching facts declaration. UntilReserve
   follows the constructor and count operand up to the reserve, then
   resumes the inspection for subsequent calls at the same address.
   BeforeEvidence records the first read of a recursive operand.
   AfterPlacement checks the allocation clock of each constructor.
   Reading retains a fact about the place and value read by a mutation,
   also across callbacks and allocation requests. *)
Inductive monitor := Scan (o : observation) | UntilFacts (addr : nat) | UntilReserve (addr : nat) | BeforeEvidence
  | AfterPlacement (base : nat) | Reading (allow : place -> value -> Prop).
Definition ReceiverReads (allow : place -> Prop) := Reading (fun p _ => allow p).
Existing Class monitor.
Coercion Scan : observation >-> monitor.
#[global] Instance scanning {o : observation} : monitor | 100 := Scan o.
Definition records {watch : monitor} :=
  match watch with Scan o => @record_sizes o | BeforeEvidence | AfterPlacement _ | Reading _ => false | UntilFacts _ | UntilReserve _ => true end.
Definition exits {watch : monitor} :=
  match watch with Scan o => @record_exits o | UntilFacts _ | UntilReserve _ | BeforeEvidence | AfterPlacement _ | Reading _ => false end.
Definition paired {watch : monitor} :=
  match watch with Scan _ | BeforeEvidence | AfterPlacement _ | Reading _ => false | UntilFacts _ | UntilReserve _ => true end.
Definition separate {watch : monitor} (r : rv) :=
  match watch with
  | Scan _ | BeforeEvidence | AfterPlacement _ | Reading _ => True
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

Definition swap_index e :=
  match e with
  | EIndex (EId "operands" []) (EInt _ SufNone) => true
  | _ => false end.

(* The two bodies with an exchange are inspected at parameter binding
   when a traversal keeps track of the vector's own allocation. *)
Definition ordinary_swaps {review : traversal} :=
  match review with TraceExchange _ => false | _ => true end.
Definition push_site {review : traversal} (f : expr) (es : list expr) :=
  match f with
  | EId name _ => if String.eqb name "std::swap" then ordinary_swaps && forallb swap_index es else true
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

Definition noted i args (rest : Prop) :=
  match review with
  | TraceAt seen public guard => (entry_number i = 321%positive -> recorded_argument guard seen public args) /\
      (entry_number i <> 323%positive) /\ rest
  | TraceUpdates sites _ => (put_number i = true -> put_arguments sites i args) /\ rest
  | ClientRegion => client_number i = true /\ rest
  | _ => rest end.
Definition calling i args (rest : Prop) :=
  let check := if inspect_code then (pushing i = true -> push_args args) /\ rest else rest in
  noted i args (if all_entries then check else
    (mark_begins marks i = false /\ (client_only || outside_check (entry_number i)) = true) /\ check).

Lemma calling_valid : forall i args (rest : Prop),
  included i = true -> (all_entries = false -> mark_begins marks i = false) ->
  (inspect_code = true -> pushing i = true -> push_args args) -> rest -> calling i args rest.
Proof.
  intros i args rest InScope Plain Check Ret. unfold calling, noted.
  assert (H : if inspect_code then (pushing i = true -> push_args args) /\ rest else rest).
  { destruct inspect_code; [exact (conj (Check eq_refl) Ret)|exact Ret]. }
  destruct review as [r| | |seen public guard| | |]; try exact H.
  - unfold included in InScope. cbn [client_only all_entries] in InScope.
    rewrite orb_true_r,orb_false_r in InScope. exact (conj (conj (Plain eq_refl) InScope) H).
  - unfold included, outside_check in InScope. cbn [client_only] in InScope. rewrite orb_true_r,orb_false_r in InScope.
    split; [|split; [|exact H]]; intro Eq; rewrite Eq in InScope; discriminate.
  - split;[|exact H]. unfold put_number. intro Put. apply orb_prop in Put as [Eq|Eq];
      apply Pos.eqb_eq in Eq;subst i;exact (False_rect _ (diff_false_true InScope)).
  - split; [exact InScope|]. split; [|exact H]. split; [apply Plain; reflexivity|reflexivity].
Qed.

Lemma calling_rest : forall i args rest, calling i args rest -> rest.
Proof.
  intros i args rest. unfold calling, noted.
  destruct review as [[[]]| | | | | |]; cbn [noted all_entries inspect_code inspect_bodies]; intuition.
Qed.

Lemma calling_map : forall i args (P Q : Prop), (P -> Q) -> calling i args P -> calling i args Q.
Proof.
  intros i args P Q Map H. unfold calling, noted in *.
  destruct review as [[[]]| | | | | |]; cbn [noted all_entries inspect_code inspect_bodies] in *; intuition.
Qed.

Definition check_body (s : stmt) (code : bool) :=
  if inspect_code then unmarked_locals s &&
    match review with TraceUpdates _ check => code || check s | _ => code end
  else true.

Definition reviewing_arguments :=
  match watch, review with BeforeEvidence, TraceAt _ _ None => true | _,_ => false end.
Definition proof_call_site f :=
  reviewing_arguments && match f with EFunction j => Pos.eqb j 321 | _ => false end.

Definition tracking_updates := match review with TraceUpdates _ _ => true | _ => false end.

Definition other_method f :=
  match f with EMember _ m => negb (put_method m) | _ => true end.

Fixpoint numbers (e : expr) : bool :=
  match e with
  | ELambda _ _ _ body => check_body body (instructions body)
  | EFunction i => call_number i
  | EMethod a _ _ i => numbers a && call_number i
  | EMember a _ | EArrow a _ | EUn _ a | ECast _ a => numbers a
  | EIndex a b | EBin _ a b | EOpAssign _ a b => numbers a && numbers b
  | EAssign a b => if tracking_updates then false else numbers a && numbers b
  | ECond c a b => numbers c && numbers a && numbers b
  | ECall f es => (if proof_call_site f then argument_list es else numbers f) &&
      forallb numbers es && (if inspect_code then push_site f es else true) &&
      (if tracing then size_check f es else true) &&
       (if tracking_updates then other_method f else true)
  | EBraced _ es | EList es => forallb numbers es
  | _ => true
  end
with instructions (s : stmt) : bool :=
  match s with
  | SSeq a b =>
      if paired && inspect_code && pair_site a b then
        match review with SelectProof _ | TraceAt _ _ _ | TraceExchange _ | TraceUpdates _ _ | ClientRegion => false | _ =>
          match b with SSeq _ tail => instructions tail | _ => false end end
      else instructions a && instructions b
  | SBlock a => instructions a
  | SExpr e | SBind _ _ e | SReturn (Some e) => numbers e
  | SDecl _ _ i => init_ok i
  | SUsing _ t =>
      if tracking_updates then match declared_like t with Some _ => true | None => false end
      else true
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

(* A captured type alias can affect local_type just as a captured
   function affects a call. In the assignment inspection the only
   aliases in the checked text are deduced from objects (LTypeOf). *)
Inductive authorized : lambda -> Prop :=
| Captured self sc kind ps body env :
    checked_text body = true ->
    ((forall x f, assoc x env = Some (LFun f) -> inspect_code = true -> authorized f) /\
     (forall x t, assoc x env = Some (LType t) -> tracking_updates = false)) ->
    valid_scope sc -> authorized (Lambda self sc kind ps body env).

Definition allowed f := inspect_code = true -> authorized f.

Definition linked (env : links) :=
  (forall x f, assoc x env = Some (LFun f) -> allowed f) /\
  (forall x t, assoc x env = Some (LType t) -> tracking_updates = false).

Definition applying f (rest : Prop) :=
  if inspect_code then authorized f /\ rest else rest.

Lemma applying_checked : forall f (rest : Prop), allowed f -> rest -> applying f rest.
Proof.
  intros f rest A R. unfold applying. destruct inspect_code eqn:B; [exact (conj (A B) R)|exact R].
Qed.

Lemma applying_rest : forall f rest, applying f rest -> rest.
Proof. intros f rest. unfold applying. destruct inspect_code; [apply proj2|auto]. Qed.

Lemma linked_empty : linked [].
Proof. split; intros; discriminate. Qed.

Lemma linked_cons : forall x l env, linked env ->
  (match l with LFun f => allowed f | LType _ => tracking_updates = false | _ => True end) ->
  linked ((x,l)::env).
Proof.
  intros x l env [F T] A. split; intros y u; cbn [assoc]; destruct (String.eqb y x);
    [intro H; injection H as ->; exact A | apply F | intro H; injection H as ->; exact A | apply T].
Qed.

End Inspection.

Lemma calling_checked : forall {r : inspection} i args (rest : Prop),
  (@inspect_bodies r = true -> pushing i = true -> push_args args) -> rest -> @calling r i args rest.
Proof. intros r i args rest Guard Ret. exact (@calling_valid r i args rest (include_all r i) (fun E => False_rect _ (diff_true_false E)) Guard Ret). Qed.

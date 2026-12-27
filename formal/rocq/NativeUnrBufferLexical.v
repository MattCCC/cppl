From Stdlib Require Import List String Bool ZArith Arith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeKernelEncoding
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrMarks NativeUnrBufferStack
  NativeUnrBufferDecl NativeUnrBufferPrograms NativeUnrBufferBindings NativeUnrBufferControl
  NativeUnrBufferExpressions NativeUnrBufferStatements NativeUnrBufferPremiseText NativeUnrBufferFactRows.
From CppL Require NativeUnrRun NativeUnrSource NativeUnrLibrary NativeUnrBufferSelector.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module Selection := NativeUnrBufferSelector.AtSelection.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
(* A selector whose local can supply a recursive operand. The read and
   the opening of the local are on one execution prefix. The generation
   is the one returned by Part on this specific read. *)
Definition pointer_type := TyPtr (TyConst TyAuto).
Definition get_node n := ECall (EId "std::get_if" [TyName n []])
  [EUn UAddr (EMember (EId "proof" []) "node")].
Definition chosen_pointer M p t j w (q : option place) :=
  if has_type t w then
    exists cl, lookup (root p) M = Some cl /\
      q = Some (extend (generation cl) (NativeCxxValue.member p F_node) (PAlt j))
  else q = None.

Definition starts_loop c := match c with Loop _ _ => true | _ => false end.
Definition guarded_pointer (k : place -> command) :=
  forall a, match k (at_cell a) with Load _ _ => true | _ => false end = true.

Section Origins.
Variable seen : config -> Prop.
Definition installed v a := exists K k s, seen (Running (Begin v k) K s) /\ next s = a.
Definition proof_parameter p :=
  exists j args k K s arg,
    seen (Running (Invoke j args k) K s) /\ entry_number j = 321%positive /\
    List.length args = 7 /\ nth_error args 4 = Some arg /\
    match arg with
    | RLoc q | RMove q => p = q
    | RVal v => exists w a, coerce kernel_layout conversion_depth (RClass C_ProofTerm) v = Some w /\
        p = at_cell a /\ installed w a
    end.
Definition from_node p a q :=
  exists n t j w K k s h,
    resolved kernel_names check_scope (TyName n []) = Some t /\
    seen (Running (Load (NativeCxxValue.member p F_node) k) K s) /\
    fetch (memory s) (NativeCxxValue.member p F_node) = Some (VAlt j w) /\
    chosen_pointer (memory s) p t j w q /\
    exists b, memory b = memory s /\ seen (Running (Begin (VPtr q) h) K b) /\ next b = a /\ guarded_pointer h.
Definition pointer_local p env x :=
  exists a q, assoc x env = Some (LObj RPtr (at_cell a)) /\ from_node p a q.
Definition watched p env x :=
  if String.eqb x "fact" then
    exists b, assoc x env = Some (LRef (RClass C_ArithmeticFact) b) /\
      exists a q, from_node p a q /\ reference_from seen a b
  else pointer_local p env x.
Definition lexical env e :=
  exists p, proof_parameter p /\ assoc "proof" env = Some (LRef (RClass C_ProofTerm) p) /\
    match e with
    | EUn UDeref (EArrow (EId x []) _) => pointer_local p env x
    | EUn UDeref (EMember _ _) => pointer_local p env "arithmetic" /\ watched p env "fact"
    | _ => False end.
End Origins.

Section Scope.
Variables (seen : config -> Prop) (public : rv -> Prop).
Local Instance focus : traversal := TraceAt seen public (Some (lexical seen)).
Local Instance record : monitor := BeforeEvidence.

Definition ordinary_link l := match l with LObj _ _ | LRef _ _ => True | _ => False end.
Definition live p (xs:list string) env :=
  proof_parameter seen p /\ linked env /\ assoc "std::get_if" env = None /\
  assoc "proof" env = Some (LRef (RClass C_ProofTerm) p) /\
  (forall x l, assoc x env = Some l -> ordinary_link l) /\
  (forall x, In x xs -> watched seen p env x).
Definition fresh_name xs x :=
  negb (String.eqb "std::get_if" x || String.eqb "proof" x || existsb (String.eqb x) xs).

Lemma live_cons : forall p xs env x l, live p xs env -> fresh_name xs x = true -> ordinary_link l ->
  live p xs ((x,l)::env).
Proof.
  intros * (Param & Links & Fun & ProofName & Objects & Locals) Fresh Object.
  unfold fresh_name in Fresh. apply negb_true_iff in Fresh. apply orb_false_iff in Fresh as [F NotIn].
  apply orb_false_iff in F as [Fn Pf]. split; [exact Param|]. split.
  - apply linked_cons; [exact Links|destruct l; first [exact I|contradiction]].
  - cbn [assoc]. rewrite Fn,Pf. split; [exact Fun|]. split; [exact ProofName|]. split.
    + intros y z At. destruct (String.eqb y x); [now injection At as <-|exact (Objects _ _ At)].
    + intros y At. assert (Diff : String.eqb y x = false).
      { apply String.eqb_neq. intro Eq. subst. rewrite (proj2 (existsb_exists _ _)
          (ex_intro _ x (conj At (String.eqb_refl x)))) in NotIn. discriminate NotIn. }
      specialize (Locals _ At). unfold watched, pointer_local in *. cbn [assoc]. now rewrite Diff.
Qed.
Lemma track : forall p xs env x, live p xs env -> watched seen p env x -> live p (x::xs) env.
Proof.
  intros * (Param & Links & Fun & Name & Objects & Locals) Added.
  refine (conj Param (conj Links (conj Fun (conj Name (conj Objects _))))).
  intros y [<-|Old]; [exact Added|exact (Locals _ Old)].
Qed.
Lemma selector_eval : forall p xs env n t, live p xs env ->
  resolved kernel_names check_scope (TyName n []) = Some t ->
  evaluated check_scope env (get_node n) =
    L.get_if t (RVal (VPtr (Some (NativeCxxValue.member p F_node)))).
Proof.
  intros * (_ & _ & Fun & ProofName & Objects & _) TypeName.
  unfold evaluated, get_node. cbn [Text.eval]. rewrite Fun.
  change (Text.type_arguments kernel_names check_scope env [TyName n []]
    (fun us => L.operands false
      (Text.roles_in (Text.drops_self env)
        (Text.rests kernel_names kernel_global kernel_layout kernel_tables check_scope env)
        (evaluated check_scope env)
        [EUn UAddr (EMember (EId "proof" []) "node")])
      (Text.library_function kernel_layout "std::get_if" us)) = L.get_if t (RVal (VPtr (Some (NativeCxxValue.member p F_node))))).
  cbn [Text.type_arguments].
  assert (Regular : match assoc n env with
    | Some (LType _) | Some (LTypeOf _) => False | _ => True end).
  { destruct (assoc n env) as [l|] eqn:Here; [|exact I].
    specialize (Objects _ _ Here). destruct l; first [exact I|contradiction]. }
  destruct (assoc n env) as [[| | | |]|]; try contradiction;
    rewrite TypeName; unfold evaluated, L.operands;
    cbn [Text.roles_in Text.drops_self L.in_turn L.act Text.operand_of Text.eval];
    unfold L.sequel, Text.variable_named; rewrite ProofName; reflexivity.
Qed.

Definition chosen_program n env x (body : links -> L.prog control) :=
  L.sequel (evaluated check_scope env (get_node n))
    (fun r => Text.declare kernel_names kernel_layout marks check_scope pointer_type x r env body).

Lemma pointer_guard : forall p xs env n x t body,
  live p xs env -> fresh_name xs x = true -> String.eqb x "fact" = false ->
  resolved kernel_names check_scope (TyName n []) = Some t ->
  (forall ret, guarded_pointer (fun r => body ((x,LObj RPtr r)::env) (fun u => Leave (ret u)))) ->
  (forall ls, live p (x::xs) ls -> respects (body ls)) ->
  respects (chosen_program n env x body).
Proof.
  intros * Live Fresh NotFact TypeName Guard Rest K ret Done.
  unfold chosen_program. rewrite (selector_eval p xs env n t Live TypeName).
  intros v s Here Read. destruct v; try solve [left; exact I].
  match goal with |- context [has_type t ?w] =>
    let j := match type of Read with context [VAlt ?j w] => j end in
    assert (Open : forall q h,
      chosen_pointer (memory s) p t j w q ->
      h = (fun r => body ((x,LObj RPtr r)::env) (fun u => Leave (ret u))) ->
      projecting K (memory s) (Begin (VPtr q) h))
  end.
  { intros q h Choose Eq b E Seen. subst h. apply fresh_scope.
    apply Rest; [|intros u; exact (Done u)]. apply track.
    - exact (live_cons _ _ _ _ (LObj RPtr (at_cell (next b))) Live Fresh I).
    - unfold watched. rewrite NotFact. exists (next b),q. split.
      + cbn [assoc]. now rewrite String.eqb_refl.
      + eexists n,t,i,v,K,_,s,_. split; [exact TypeName|]. split; [exact Here|].
        split; [exact Read|]. split; [exact Choose|]. exists b. exact (conj E (conj Seen (conj eq_refl (Guard ret)))). }
  match goal with |- context [has_type t ?w] => destruct (has_type t w) eqn:Test end.
  - right. intros cl Look Current. apply Open; [|reflexivity].
    unfold chosen_pointer. rewrite Test. exists cl. exact (conj Look eq_refl).
  - right. apply Open; [|reflexivity]. unfold chosen_pointer. now rewrite Test.
Qed.
End Scope.

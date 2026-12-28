From Stdlib Require Import List String Bool ZArith Arith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxInduction NativeCxxParser NativeCxxValue
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeKernelEncoding
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrMarks NativeUnrBufferStack
  NativeUnrBufferDecl NativeUnrBufferPrograms NativeUnrBufferBindings NativeUnrBufferControl
  NativeUnrBufferOperands NativeUnrBufferExpressions NativeUnrBufferStatements NativeUnrBufferPremiseText NativeUnrBufferLexical NativeUnrBufferFactRows.
From CppL Require NativeUnrRun NativeUnrSource NativeUnrLibrary NativeUnrBufferSelector NativeUnrMarksSurvey NativeUnrBufferFactSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module Selection := NativeUnrBufferSelector.AtSelection.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation run :=
  (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks
    check_scope Selection.source_kind None).
Section Scope.
Variables (seen : config -> Prop) (public : rv -> Prop).
Local Instance focus : traversal := TraceAt seen public (Some (lexical seen)).
Local Instance record : monitor := BeforeEvidence.
Local Abbreviation alive := (live seen public).
Definition has xs x := existsb (String.eqb x) xs.
Definition marked xs e :=
  match e with
  | EUn UDeref (EArrow (EId x []) _) => negb (String.eqb x "fact") && has xs x
  | EUn UDeref (EMember _ _) => has xs "arithmetic" && has xs "fact"
  | _ => false end.
Definition inspected xs e :=
  if numbers e then true else
  match e with
  | ECall (EFunction j) es => Pos.eqb j 321 && argument_list es && forallb numbers es &&
       match nth_error es 4 with Some a => marked xs a | None => false end
  | _ => false end.
Definition selected t x e :=
  if String.eqb x "fact" then None else
  match t,e with
  | TyPtr (TyConst TyAuto), ECall (EId f [TyName n []])
      [EUn UAddr (EMember (EId y []) field)] =>
      if String.eqb f "std::get_if" && String.eqb y "proof" && String.eqb field "node" then Some n else None
  | _,_ => None end.
Definition added xs t x e := match selected t x e with Some _ => x::xs | None => xs end.
Definition ready xs t x e :=
  fresh_name xs x &&
  match selected t x e with
  | Some n => match resolved kernel_names check_scope (TyName n []) with Some _ => true | _ => false end
  | None => inspected xs e end.
Definition after xs s :=
  match s with SDecl t x (IEq e) => added xs t x e | _ => xs end.
Definition after_test xs c :=
  match c with CDecl t x e => added xs t x e | _ => xs end.
Definition testing xs c :=
  match c with CDecl t x e => ready xs t x e | CExpr e => inspected xs e end.
Definition ordinary_init e := match e with ELambda _ _ _ _ => false | _ => true end.
Definition range_site t ys e :=
  match t,ys,e with
  | TyRef (TyConst (TyName t [])),[x],EArrow (EId a []) f =>
      String.eqb t "ArithmeticFact" && String.eqb x "fact" &&
      String.eqb a "arithmetic" && String.eqb f "facts"
  | _,_,_ => false end.

(* A standalone selector declaration occurs only at the head of
   a sequence whose next test reads that same local. *)
Definition introduction_test x s :=
  match s with
  | SSeq (SIf _ SSkip (CExpr (EBin BEq (EId y []) ENull)) _ _) _ =>
      String.eqb x "introduction" && String.eqb y x
  | _ => false end.
Definition guarded_decl s :=
  match s with
  | SDecl t x (IEq e) => match selected t x e with
      | Some _ => Some (t,x,e) | None => None end
  | _ => None end.

Fixpoint scan xs s :=
  match s with
  | SSkip => true
  | SSeq a b =>
      match guarded_decl a with
      | Some (t,x,e) => introduction_test x b && ordinary_init e && ready xs t x e
      | None => scan xs a end && scan (after xs a) b
  | SBlock a => scan xs a
  | SExpr e => inspected xs e
  | SDecl t x INone =>
      match t with TyName f [TyName n []] =>
        String.eqb f "FrameBuffer" && String.eqb n "Proposition" &&
        String.eqb x "facts" && fresh_name xs x | _ => false end
  | SDecl t x (IEq e) => match selected t x e with
      | Some _ => false | None => ordinary_init e && ready xs t x e end
  | SReturn (Some e) => inspected xs e
  | SIf _ first c a b =>
      let ys := after xs first in let zs := after_test ys c in
      scan xs first && testing ys c && scan zs a && scan zs b
  | SForRange t ys e a => range_site t ys e && numbers e &&
      has xs "arithmetic" && fresh_name xs "fact" && scan ("fact"::xs) a
  | SReturnList es => forallb numbers es
  | _ => false end.
Lemma all_sites : scan [] Selection.under_block = true.
Proof. vm_compute. reflexivity. Qed.
Lemma contains_watched : forall p xs env x, alive p xs env -> has xs x = true -> watched seen p env x.
Proof.
  intros * (_ & _ & _ & _ & _ & Lookup) Test.
  unfold has in Test. apply existsb_exists in Test as [y [Here Eq]].
  apply String.eqb_eq in Eq. subst. exact (Lookup _ Here).
Qed.
Lemma known_pointer : forall p xs env x, alive p xs env ->
  String.eqb x "fact" = false -> has xs x = true -> pointer_local seen p env x.
Proof.
  intros * Live NotFact Test. pose proof (contains_watched _ _ _ _ Live Test) as Loc.
  unfold watched in Loc. now rewrite NotFact in Loc.
Qed.
Lemma indexed : forall p xs env e, alive p xs env -> marked xs e = true -> lexical seen env e.
Proof.
  intros * Live Test. pose proof Live as (Bound & _ & _ & Name & _).
  exists p. split; [exact Bound|]. split; [exact Name|].
  unfold marked in Test.
  repeat lazymatch type of Test with
  | (match ?e with _ => _ end) = _ => destruct e; try discriminate Test
  end.
  - apply andb_prop in Test as [Ptr Fact]. split.
    + exact (known_pointer _ _ _ "arithmetic" Live eq_refl Ptr).
    + exact (contains_watched _ _ _ _ Live Fact).
  - apply andb_prop in Test as [NotFact Here]. apply negb_true_iff in NotFact.
    exact (known_pointer _ _ _ _ Live NotFact Here).
Qed.
Lemma expression : forall p xs env e, alive p xs env -> inspected xs e = true ->
  respects (evaluated check_scope env e).
Proof.
  intros * Live Test. unfold inspected in Test.
  pose proof (proj1 (proj2 Live)) as Links.
  destruct (numbers e) eqn:Plain; [exact (eval_scope e Plain _ _ ltac:(discriminate 1) Links)|].
  destruct e; try discriminate Test. destruct e; try discriminate Test.
  apply andb_prop in Test as [Args Site]. apply andb_prop in Args as [Call Parts].
  apply andb_prop in Call as [J Form]. apply Pos.eqb_eq in J. subst.
  apply guarded_call_scope; [exact Form| |exact (@at_env focus record _ _ _ ltac:(discriminate 1) Links (list_scope_checked _ Parts))].
  intros pf At. rewrite At in Site. exact (indexed _ _ _ _ Live Site).
Qed.
Lemma chosen_key : forall t x e n, selected t x e = Some n ->
  t = pointer_type /\ e = get_node n /\ String.eqb x "fact" = false.
Proof.
  intros * Sel. unfold selected in Sel. destruct (String.eqb x "fact"); [discriminate Sel|].
  repeat lazymatch type of Sel with
  | (match ?e with _ => _ end) = _ => destruct e eqn:?; try discriminate Sel
  end.
  match goal with H : _ && _ = true |- _ => rename H into Test end.
  apply andb_prop in Test as [Test F]. apply andb_prop in Test as [N P].
  apply String.eqb_eq in F,N,P. injection Sel as <-. subst. repeat split.
Qed.
Lemma ordinary_binding : forall p xs env t x r (k : links -> L.prog control),
  alive p xs env -> fresh_name xs x = true ->
  (forall ls, alive p xs ls -> respects (k ls)) ->
  respects (Text.declare kernel_names kernel_layout marks check_scope t x r env k).
Proof.
  intros * Live Fresh Rest. unfold Text.declare.
  destruct (resolved _ _ _) as [u|]; [|apply fault_scope]. destruct (is_reference t).
  - destruct (named_class _ _); [apply present_scope|apply reference_scope];
      (intro; apply Rest; apply live_cons; [exact Live|exact Fresh|exact I]).
  - assert (Bind : forall t a, respects (L.sequel (L.into kernel_layout t a)
        (fun v => L.with_cell v (fun p => k ((x,LObj t p)::env))))).
    { intros. apply bind_scope; [apply into_scope|]. intro. apply cell_scope. intro.
      apply Rest. apply live_cons; [exact Live|exact Fresh|exact I]. }
    destruct u; lazymatch goal with
    | |- respects (L.spanned _ _) => apply spanned_scope; intro; apply Bind
    | _ => apply Bind
    end.
Qed.
Definition guarded_binding t x e env (k : links -> L.prog control) :=
  forall n, selected t x e = Some n -> forall ret,
    guarded_pointer (fun r => k ((x,LObj RPtr r)::env) (fun u => Leave (ret u))).

Lemma binding : forall p xs env t x e (k : links -> L.prog control), alive p xs env -> ready xs t x e = true ->
  guarded_binding t x e env k ->
  (forall ls, alive p (added xs t x e) ls -> respects (k ls)) ->
  respects (L.sequel (evaluated check_scope env e)
    (fun r => Text.declare kernel_names kernel_layout marks check_scope t x r env k)).
Proof.
  intros * Live Test Guard Rest. apply andb_prop in Test as [Fresh Test]. unfold added in Rest.
  destruct (selected t x e) as [n|] eqn:Sel.
  - destruct (chosen_key _ _ _ _ Sel) as [-> [-> NotFact]].
    destruct (resolved _ _ _) as [u|] eqn:Ty; [|discriminate Test].
    exact (pointer_guard _ _ _ _ _ _ _ _ _ Live Fresh NotFact Ty (Guard n Sel) Rest).
  - apply bind_scope; [exact (expression _ _ _ _ Live Test)|].
    intro. exact (ordinary_binding _ _ _ _ _ _ _ Live Fresh Rest).
Qed.
Definition ordinary_program env t x e (k : links -> L.prog control) :=
  if is_reference t then
    L.sequel (Text.eval kernel_names kernel_global kernel_layout kernel_tables marks check_scope env e)
      (fun r => Text.declare kernel_names kernel_layout marks check_scope t x r env k)
  else
    match local_type kernel_names check_scope (Text.declared env) t with
    | None => L.fault Construct
    | Some u => L.sequel (Text.init_value kernel_names kernel_global kernel_layout kernel_tables marks
        check_scope env u (IEq e)) (fun v =>
        Text.with_object kernel_tables marks (Text.constructed_class marks t (IEq e)) u v
         (fun a => k ((x,LObj (declared_type kernel_names kernel_global kernel_tables check_scope
           (Text.declared env) u (IEq e)) a)::env)))
    end.
Lemma ordinary_text : forall env t x e k, ordinary_init e = true ->
  run env (SDecl t x (IEq e)) k = ordinary_program env t x e k.
Proof. intros * Plain. unfold ordinary_program. destruct e; try discriminate Plain; cbn [Text.exec_stmt]; reflexivity. Qed.

Lemma initialized : forall p xs env t x e k, alive p xs env -> ordinary_init e = true ->
  ready xs t x e = true ->
  guarded_binding t x e env k ->
  (forall ls, alive p (added xs t x e) ls -> respects (k ls)) ->
  respects (run env (SDecl t x (IEq e)) k).
Proof.
  intros * Live Plain Test Guard Rest.
  pose proof (binding p xs env t x e k Live Test Guard Rest) as Decl.
  unfold added in Rest. apply andb_prop in Test as [Fresh Test].
  destruct (selected t x e) as [n|] eqn:Sel.
  - destruct (chosen_key _ _ _ _ Sel) as [-> [-> _]]. exact Decl.
  - pose proof (expression _ _ _ _ Live Test) as Eval.
    rewrite (ordinary_text env t x e k Plain). unfold ordinary_program.
    destruct (is_reference t); [exact Decl|].
    destruct (local_type _ _ _ _) as [u|]; [|apply fault_scope].
    apply bind_scope; [apply bind_scope; [exact Eval|apply into_scope]|].
    intro. apply plain_object. intro. apply Rest. apply live_cons; [exact Live|exact Fresh|exact I].
Qed.
Definition conditional p xs c :=
  forall env k, alive p xs env -> testing xs c = true ->
  (forall ls b, alive p (after_test xs c) ls -> respects (k ls b)) ->
  respects (Text.test kernel_names kernel_global kernel_layout kernel_tables marks check_scope env c k).
Lemma condition_checked : forall p xs c, conditional p xs c.
Proof.
  intros p xs [e|t x e] env k Live Test Rest; cbn [Text.test].
  - apply bind_scope; [exact (expression _ _ _ _ Live Test)|]. intro. apply bind_scope;
      [apply truth_scope|intro; apply Rest; exact Live].
  - refine (binding p xs env t x e _ Live Test _ _).
    { intros n Pick ret a. reflexivity. }
    intros [|[y [| | | |]] ls] Ls; try apply fault_scope.
    all: apply bind_scope; [apply truth_scope|intro; apply Rest; exact Ls].
Qed.
Definition accepted s :=
  forall p xs env k, alive p xs env -> scan xs s = true ->
    (forall ls, alive p (after xs s) ls -> respects (k ls)) ->
    respects (run env s k).
Lemma keep_outer : forall p xs s env, alive p (after xs s) env -> alive p xs env.
Proof.
  intros p xs s env. unfold after. destruct s; try exact (fun H => H).
  destruct i; try exact (fun H => H).
  unfold added. destruct (selected _ _ _); [|exact (fun H => H)].
  intros (Bound & Links & Fun & Name & Objects & Locals).
  refine (conj Bound (conj Links (conj Fun (conj Name (conj Objects _))))).
  intros y Here. apply Locals. right. exact Here.
Qed.
Lemma known_buffer : forall t x, accepted (SDecl t x INone).
Proof.
  intros t x p xs env k Live Test Rest K ret Done. cbn [scan] in Test.
  repeat lazymatch type of Test with
  | (match ?e with _ => _ end) = _ => destruct e; try discriminate Test
  end.
  apply andb_prop in Test as [Parts Fresh]. apply andb_prop in Parts as [Types X].
  apply andb_prop in Types as [F C]. apply String.eqb_eq in X,F,C. subst.
  assert (Mark : named_class (mk_classes marks)
    (TyName "FrameBuffer" [TyName "Proposition" []]) = Some "FrameBuffer") by (vm_compute; reflexivity).
  assert (Ty : local_type kernel_names check_scope (Text.declared env)
    (TyName "FrameBuffer" [TyName "Proposition" []]) = Some (RVec (RClass C_Proposition))) by reflexivity.
  rewrite (NativeUnrMarksSurvey.declaration_text kernel_names kernel_global kernel_layout kernel_tables
    marks check_scope env Selection.source_kind None _ "facts" INone _ _ k ret Mark eq_refl (or_introl eq_refl) Ty).
  refine (@object_case focus record control C_Proposition
    (fun p => k (("facts",LObj (RVec (RClass C_Proposition)) p)::env)) eq_refl _ K ret Done).
  intros a K' ret' Next _. apply Rest; [|exact Next]. apply live_cons; [exact Live|exact Fresh|exact I].
Qed.
Definition fact_ref := TyRef (TyConst (TyName "ArithmeticFact" [])).
Definition rows := EArrow (EId "arithmetic" []) "facts".
Lemma only_range : forall t ys e, range_site t ys e = true ->
  t = fact_ref /\ ys = ["fact"] /\ e = rows.
Proof.
  intros * Test. unfold range_site in Test.
  repeat lazymatch type of Test with
  | (match ?e with _ => _ end) = _ => destruct e; try discriminate Test
  end.
  apply andb_prop in Test as [Test F]. apply andb_prop in Test as [Test A].
  apply andb_prop in Test as [T X]. apply String.eqb_eq in F,A,T,X. subst. repeat split.
Qed.
Lemma facts_loop : forall t ys e a, accepted a -> accepted (SForRange t ys e a).
Proof.
  intros t ys e a Body p xs env k Live Test Rest.
  cbn [scan] in Test. apply andb_prop in Test as [Test Sub].
  apply andb_prop in Test as [Test Fresh]. apply andb_prop in Test as [Test Arithmetic].
  apply andb_prop in Test as [Site Reads]. destruct (only_range _ _ _ Site) as [-> [-> ->]].
  cbn [Text.exec_stmt on_reversed]. apply then_scope; [|apply Rest; exact Live].
  destruct (known_pointer _ _ _ "arithmetic" Live eq_refl Arithmetic)
    as (addr & origin & Bound & Chosen).
  apply (row_loop seen public (Some (lexical seen)) env addr _ Bound). intros b Row.
  change (respects (L.bind_reference kernel_layout (RClass C_ArithmeticFact) (RLoc b)
    (fun q => run (("fact", LRef (RClass C_ArithmeticFact) q) :: env) a (fun _ => L.done CNext)))).
  intros J ret Done v. cbn [L.sequel L.done]. destruct (_ || _); [|exact I].
  apply fresh_scope, (Body p ("fact"::xs)); [|exact Sub|intros; apply done_scope|exact Done].
  apply track; [apply live_cons; [exact Live|exact Fresh|exact I]|].
  exists b. split; [reflexivity|]. exists addr,origin. exact (conj Chosen Row).
Qed.
Lemma returns : forall e, accepted (SReturn (Some e)).
Proof.
  intros e p xs env k Live Test Rest.
  destruct (numbers e) eqn:Plain.
  - exact (@return_scope focus record check_scope Selection.source_kind None env (Some e) k ltac:(discriminate 1) Plain (proj1 (proj2 Live))).
  - pose proof (expression p xs env e Live Test) as Eval.
    change (inspected xs e = true) in Test. unfold inspected in Test. rewrite Plain in Test.
    destruct e; try discriminate Test. apply bind_scope; [exact Eval|apply finish_scope].
Qed.
Lemma sequence_head : forall a b, accepted a ->
  forall p xs env k, alive p xs env ->
    match guarded_decl a with
    | Some (t,x,e) => introduction_test x b && ordinary_init e && ready xs t x e
    | None => scan xs a end = true ->
    (forall ls, alive p (after xs a) ls -> respects (run ls b k)) ->
    respects (run env a (fun ls => run ls b k)).
Proof.
  intros a b A p xs env k Live Test Rest.
  destruct (guarded_decl a) as [[[t x] e]|] eqn:Decl; [|exact (A p xs env _ Live Test Rest)].
  assert (Form : a = SDecl t x (IEq e)).
  { unfold guarded_decl in Decl. destruct a; try discriminate Decl.
    destruct i; try discriminate Decl. destruct (selected _ _ _); [now injection Decl as -> -> ->|discriminate]. }
  subst a. apply andb_prop in Test as [Intro Ok]. apply andb_prop in Intro as [Head Plain].
  refine (initialized _ _ _ _ _ _ _ Live Plain Ok _ Rest).
  intros n Sel ret addr. unfold introduction_test in Head.
  repeat lazymatch type of Head with
  | (match ?s with _ => _ end) = _ => destruct s; try discriminate Head end.
  apply andb_prop in Head as [X Y]. apply String.eqb_eq in X,Y. subst. reflexivity.
Qed.

Lemma scan_scope : forall s, accepted s.
Proof.
  apply (stmt_cases (fun _ => True) accepted (fun _ => True) (fun _ => True)).
  all: try solve [intros; exact I].
  - intros p xs env k Live _ Rest. apply Rest. exact Live.
  - intros a b A B p xs env k Live Test Rest. cbn [scan] in Test.
    apply andb_prop in Test as [Ta Tb]. cbn [Text.exec_stmt].
    apply (sequence_head a b A p xs); [exact Live|exact Ta|]. intros ls Ls.
    apply (B p (after xs a)); [exact Ls|exact Tb|]. intros endenv EndEnv.
    apply Rest. exact (keep_outer p xs a _ (keep_outer p (after xs a) b _ EndEnv)).
  - intros a A p xs env k Live Test Rest. cbn [Text.exec_stmt].
    apply then_scope; [apply (A p xs); [exact Live|exact Test|intros; apply done_scope]|apply Rest; exact Live].
  - intros e _ p xs env k Live Test Rest. cbn [Text.exec_stmt].
    apply bind_scope; [exact (expression _ _ _ _ Live Test)|intro; apply Rest; exact Live].
  - intros t x [|e|es|es] _; [apply known_buffer| | |].
    + intros p xs env k Live Test Rest. cbn [scan] in Test.
      destruct (selected t x e) eqn:NoneHere; [discriminate|].
      apply andb_prop in Test as [Plain Good].
      refine (initialized _ _ _ _ _ _ _ Live Plain Good _ Rest).
      intros n Sel. congruence.
    + intros p xs env k Live Bad. discriminate Bad.
    + intros p xs env k Live Bad. discriminate Bad.
  - intros t ys e _ p xs env k Live Bad. discriminate Bad.
  - intros x t p xs env k Live Bad. discriminate Bad.
  - intros p xs env k Live Bad. discriminate Bad.
  - intros [e|] _; [apply returns|]. intros p xs env k Live Bad. discriminate Bad.
  - intros es _ p xs env k Live Test Rest. cbn [Text.exec_stmt].
    apply bind_scope; [apply arguments_scope; apply at_env; [discriminate 1|exact (proj1 (proj2 Live))|exact (list_scope_checked _ Test)]|].
    intro. apply bind_scope; [apply initialize_scope|intro; apply done_scope].
  - intros flag first c a b First _ A B p xs env k Live Test Rest. cbn [scan] in Test.
    apply andb_prop in Test as [Test Tb]. apply andb_prop in Test as [Test Ta].
    apply andb_prop in Test as [Tf Tc]. cbn [Text.exec_stmt].
    apply then_scope; [|apply Rest; exact Live].
    apply (First p xs); [exact Live|exact Tf|]. intros ls Ls.
    apply (condition_checked p (after xs first) c); [exact Ls|exact Tc|].
    intros inner [|] Inner.
    + apply (A p (after_test (after xs first) c)); [exact Inner|exact Ta|intros; apply done_scope].
    + apply (B p (after_test (after xs first) c)); [exact Inner|exact Tb|intros; apply done_scope].
  - intros c a _ _ p xs env k Live Bad. discriminate Bad.
  - intros f c e a _ _ _ _ p xs env k Live Bad. discriminate Bad.
  - intros t ys e a _ A. apply facts_loop. exact A.
  - intros e gs _ _ p xs env k Live Bad. discriminate Bad.
  - intros p xs env k Live Bad. discriminate Bad.
  - intros p xs env k Live Bad. discriminate Bad.
  - intros e _ p xs env k Live Bad. discriminate Bad.
  - intros a hs _ _ p xs env k Live Bad. discriminate Bad.
Qed.
Lemma body_scope : forall c l a g p z d, proof_parameter seen p ->
  respects (Selection.at_body (Selection.names c l a g p z d)).
Proof.
  intros * Bound. unfold Selection.at_body, Text.body_in. apply bind_scope; [|apply result_scope].
  refine (scan_scope (SBlock Selection.under_block) p [] _ _ _ all_sites _).
  - split; [exact Bound|]. split.
    + repeat (apply linked_cons; [|exact I]). apply linked_empty.
    + split; [reflexivity|]. split; [reflexivity|]. split; [|intros x []].
      intros x lnk. unfold Selection.names. cbn [assoc].
      repeat lazymatch goal with
      | |- (if ?b then _ else _) = _ -> _ => destruct b; [intro Eq; injection Eq as <-; exact I|]
      end. discriminate.
  - intros. apply done_scope.
Qed.
Definition bound r p :=
  match r with
  | RLoc q | RMove q => p = q
  | RVal v => exists w a, coerce kernel_layout conversion_depth (RClass C_ProofTerm) v = Some w /\
      p = at_cell a /\ installed seen w a
  end.
Lemma proof_binding : forall A r (body : place -> L.prog A),
  (forall p, bound r p -> respects (body p)) ->
  respects (L.bind_reference kernel_layout (RClass C_ProofTerm) r body).
Proof.
  intros A [v|q|q] body Next K k Ret.
  - change (scoped K closed (L.given Construct
      (coerce kernel_layout conversion_depth (RClass C_ProofTerm) v)
      (fun w => L.with_cell w body k))).
    destruct (coerce _ _ _ _) as [w|] eqn:Value; [|exact I].
    intros a [_ (s & Seen & Eq)]. apply fresh_scope. apply Next; [|intros u; exact (Ret u)].
    exists w,a. split; [exact Value|]. split; [reflexivity|]. eexists K,_,s. exact (conj Seen (eq_sym Eq)).
  - intro v. cbn [L.sequel L.done]. destruct (_ || _); [apply fresh_scope, Next; [reflexivity|exact Ret]|exact I].
  - intro v. cbn [L.sequel L.done]. destruct (_ || _); [apply fresh_scope, Next; [reflexivity|exact Ret]|exact I].
Qed.
Definition parent args := exists j k K s,
  seen (Running (Invoke j args k) K s) /\ entry_number j = 321%positive.
Lemma at_entry : forall code args, parent args -> respects (Selection.under_run code args).
Proof.
  intros code args (j & k & K & s & Seen & Entry).
  destruct args as [|a [|b [|c [|d [|e [|f [|g [|x rest]]]]]]]];
    try solve [intros J h Ret; exact I].
  change (respects (Text.bind_entry kernel_names kernel_layout marks
    NativeUnrBufferFactSource.under_scope code 0 Selection.parameters [a;b;c;d;e;f;g] [] Selection.at_body)).
  unfold Selection.parameters. cbn [Text.bind_entry].
  rewrite Selection.plain_parameter by discriminate. apply reference_scope. intro ctx.
  rewrite Selection.plain_parameter by discriminate. apply present_scope. intro loc.
  rewrite Selection.plain_parameter by discriminate. apply present_scope. intro prem.
  rewrite Selection.plain_parameter by discriminate. apply reference_scope. intro goal.
  rewrite Selection.plain_parameter by discriminate. apply proof_binding. intros proof Slot.
  rewrite Selection.plain_parameter by discriminate. apply reference_scope. intro lim.
  rewrite Selection.plain_parameter by discriminate. apply bind_scope; [apply into_scope|].
  intro v. apply cell_scope. intro depth. apply body_scope.
  exists j,[a;b;c;d;e;f;g],k,K,s,e. exact (conj Seen (conj Entry (conj eq_refl (conj eq_refl Slot)))).
Qed.
End Scope.

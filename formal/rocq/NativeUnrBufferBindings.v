(* Parameters of captured functions and lambdas, including the entry
   code for a span conversion. The code need not be restricted to a set
   of observed calls. All its digits are handled. *)
From Stdlib Require Import String List ZArith Bool Arith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrMarks NativeUnrBufferJoin NativeUnrBufferCalls
  NativeUnrBufferPrograms NativeUnrBufferTableScope NativeUnrCalls NativeUnrScope NativeUnrBufferEndpoint
  NativeUnrBufferStack NativeUnrBufferDecl NativeUnrBufferInput.
From CppL Require NativeUnrRun NativeUnrLibrary NativeUnrSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Local Abbreviation marks := NativeUnrRun.kernel_marks.

Section Inspection.
Context {review : traversal} {watch : monitor}.

Lemma reference_scope : forall la A t r (body : place -> L.prog A),
  (forall p, respects (body p)) -> respects (L.bind_reference la t r body).
Proof.
  intros la A t [v|p|p] body B; cbn [L.bind_reference].
  { apply bind_scope; [apply initialize_scope|intro; apply cell_scope; exact B]. }
  all: destruct t; try apply B; (apply bind_scope; [first [apply load_scope|apply peek_scope]|];
    intro; destruct (_ || _); [apply B|apply fault_scope]).
Qed.

Lemma present_scope : forall la A t r (body : place -> L.prog A),
  (forall p, respects (body p)) -> respects (Text.bind_present la t r body).
Proof.
  intros la A t [v|p|p] body B; cbn [Text.bind_present].
  { apply reference_scope. exact B. }
  all: destruct t; try apply B; (apply bind_scope; [intros ? ? Ret; exact Ret|intro; apply B]).
Qed.

Lemma spanned_scope : forall A r (body : rv -> L.prog A),
  (forall a, respects (body a)) -> respects (L.spanned r body).
Proof.
  intros A [v|p|p] body B; try apply B. destruct v; try apply B.
  apply cell_scope. intros. apply B.
Qed.

(* A parameter, a named local or a decomposition adds exactly the
   listed names. Neither an object nor a reference is a type alias. *)
Definition object_link l := match l with LObj _ _ | LRef _ _ => True | _ => False end.
Inductive binds_names : list string -> links -> links -> Prop :=
| NamesDone : forall env, binds_names [] env env
| AddName : forall x xs env l ls, object_link l ->
    binds_names xs ((x,l)::env) ls -> binds_names (x::xs) env ls.

Lemma names_linked : forall xs env ls, binds_names xs env ls -> linked env -> linked ls.
Proof.
  intros * Bind. induction Bind; intro Outer; [exact Outer|].
  apply IHBind. apply linked_cons; [exact Outer|]. destruct l; first [exact I|contradiction].
Qed.

Lemma declared_links : forall A sc t x r env (body : links -> L.prog A),
  (forall ls, binds_names [x] env ls -> respects (body ls)) ->
  respects (Text.declare kernel_names kernel_layout marks sc t x r env body).
Proof.
  intros A sc t x r env body B. unfold Text.declare.
  destruct (resolved _ _ _) as [u|]; [|apply fault_scope]. destruct (is_reference t).
  - destruct (named_class _ _); [apply present_scope|apply reference_scope]; intro; apply B; (econstructor; [|constructor]; exact I).
  - assert (Bind : forall t a, respects (L.sequel (L.into kernel_layout t a)
        (fun v => L.with_cell v (fun p => body ((x,LObj t p)::env))))).
    { intros. apply bind_scope; [apply into_scope|]. intro. apply cell_scope. intro. apply B. (econstructor; [|constructor]; exact I). }
    destruct u; lazymatch goal with
    | |- respects (L.spanned _ _) => apply spanned_scope; intro; apply Bind
    | _ => apply Bind
    end.
Qed.

Lemma declare_scope : forall A sc t x r env (body : links -> L.prog A),
  (forall ls, (linked env -> linked ls) -> respects (body ls)) ->
  respects (Text.declare kernel_names kernel_layout marks sc t x r env body).
Proof. intros. apply declared_links. intros ls L. apply H. exact (names_linked _ _ _ L). Qed.

Lemma conversion_number : forall code pos i, valid_code code -> spanning marks code pos = Some i -> call_number i = true.
Proof.
  intros code pos i Valid Sp.
  assert (Out : client_only = false).
  { unfold valid_code in Valid. destruct client_only eqn:Mode; [|reflexivity]. rewrite (Valid eq_refl), spanning_none in Sp. discriminate. }
  unfold call_number, included. rewrite Out. destruct (spanning_found _ _ _ _ Sp) as (mk & Mark & R).
  apply marked_in in Mark. unfold mark_table in Mark. cbn [In] in Mark.
  repeat (destruct Mark as [Mark|Mark]; [injection Mark as <- <-|]); try contradiction;
    try discriminate; vm_compute; reflexivity.
Qed.

Lemma handed_names : forall A sc code pos t x r env (body : links -> L.prog A), valid_code code ->
  (forall ls, binds_names [x] env ls -> respects (body ls)) ->
  respects (Text.declare_handed kernel_names kernel_layout marks sc (spanning marks code pos) t x r env body).
Proof.
  intros A sc code pos t x r env body Valid B. unfold Text.declare_handed.
  destruct (spanning marks code pos) as [i|] eqn:Sp; [|apply declared_links; exact B].
  destruct r; [apply declared_links; exact B| |apply declared_links; exact B].
  destruct (resolved _ _ _) as [[]|]; try lazymatch goal with
    | |- respects (Text.declare _ _ _ _ _ _ _ _ _) => apply declared_links; exact B end.
  destruct (is_reference t); [apply declared_links; exact B|].
  apply bind_scope; [apply ordinary_call; exact (conversion_number _ _ _ Valid Sp)|].
  intros [v|p'|p']; [apply cell_scope; intro; apply B; (econstructor; [|constructor]; exact I)|apply fault_scope|apply fault_scope].
Qed.

Lemma handed_scope : forall A sc code pos t x r env (body : links -> L.prog A), valid_code code ->
  (forall ls, (linked env -> linked ls) -> respects (body ls)) ->
  respects (Text.declare_handed kernel_names kernel_layout marks sc (spanning marks code pos) t x r env body).
Proof. intros * Valid After. apply handed_names; [exact Valid|]. intros ls L. apply After. exact (names_linked _ _ _ L). Qed.

Lemma params_names : forall A sc ps args env (body : links -> L.prog A),
  (forall ls, binds_names (map par_name ps) env ls -> respects (body ls)) ->
  respects (Text.bind_params kernel_names kernel_layout marks sc ps args env body).
Proof.
  intros A sc ps. induction ps as [|p ps IH]; intros [|a args] env body B; cbn [Text.bind_params].
  - apply B. constructor.
  - apply fault_scope.
  - apply fault_scope.
  - apply declared_links. intros ls L. apply IH. intros out M. apply B.
    inversion L; subst. match goal with H : binds_names [] _ _ |- _ => inversion H; subst end.
    econstructor; [|exact M]; assumption.
Qed.

Lemma params_scope : forall A sc ps args env (body : links -> L.prog A),
  (forall ls, (linked env -> linked ls) -> respects (body ls)) ->
  respects (Text.bind_params kernel_names kernel_layout marks sc ps args env body).
Proof. intros. apply params_names. intros ls L. apply H. exact (names_linked _ _ _ L). Qed.

Lemma bind_entry_names : forall A sc code ps pos args env (body : links -> L.prog A), valid_code code ->
  (forall ls, binds_names (map par_name ps) env ls -> respects (body ls)) ->
  respects (Text.bind_entry kernel_names kernel_layout marks sc code pos ps args env body).
Proof.
  intros A sc code ps. induction ps as [|p ps IH]; intros pos [|a args] env body Valid B; cbn [Text.bind_entry].
  - apply B. constructor.
  - apply fault_scope.
  - apply fault_scope.
  - apply handed_names; [exact Valid|]. intros ls L. apply IH; [exact Valid|]. intros out M. apply B.
    inversion L; subst. match goal with H : binds_names [] _ _ |- _ => inversion H; subst end.
    econstructor; [|exact M]; assumption.
Qed.

Lemma bind_entry_scope : forall A sc code ps pos args env (body : links -> L.prog A), valid_code code ->
  (forall ls, (linked env -> linked ls) -> respects (body ls)) ->
  respects (Text.bind_entry kernel_names kernel_layout marks sc code pos ps args env body).
Proof. intros * Valid After. apply bind_entry_names; [exact Valid|]. intros ls L. apply After. exact (names_linked _ _ _ L). Qed.

Local Abbreviation run_stmt :=
  (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation run_expr :=
  (Text.eval kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation complete_args :=
  (Text.complete kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation run_init :=
  (Text.init_members kernel_names kernel_global kernel_layout kernel_tables marks).

Definition block_scope sc body := forall kind env, linked env ->
  respects (run_stmt sc kind None env body (fun _ => L.done CNext)).

Lemma result_scope : forall kind c, respects (Text.returned kind c).
Proof.
  intros kind c. unfold Text.returned. destruct c; try apply fault_scope; try apply done_scope.
  destruct kind as [t|]; [destruct t|]; first [apply done_scope|apply fault_scope].
Qed.

Lemma body_scope : forall sc kind body env, block_scope sc body -> linked env ->
  respects (Text.body_in kernel_names kernel_global kernel_layout kernel_tables marks sc kind body env).
Proof.
  intros sc kind body env B E. unfold Text.body_in. apply bind_scope; [apply B; exact E|apply result_scope].
Qed.

Lemma lambda_scope : forall self sc kind ps body env args, block_scope sc body ->
  allowed (Lambda self sc kind ps body env) ->
  respects (Text.lambda_program kernel_names kernel_global kernel_layout kernel_tables marks
    (Lambda self sc kind ps body env) args).
Proof.
  intros self sc kind ps body env args B Valid.
  cbn [Text.lambda_program]. apply params_scope. intros ls Preserve.
  apply body_scope; [exact B|]. apply Preserve.
  assert (Outer : linked env).
  { destruct inspect_code eqn:On.
    - specialize (Valid On). inversion Valid; subst. assumption.
    - split.
      + intros x f Lookup Eq. congruence.
      + intros. destruct review; first [reflexivity|discriminate]. }
  destruct self; [apply linked_cons; assumption|exact Outer].
Qed.

Definition defaults_scope sc ds :=
  forall e, In (Some e) ds -> respects (run_expr sc [] e).

Lemma complete_scope : forall A sc f args (k : list rv -> L.prog A),
  defaults_scope sc (fn_defaults f) -> (forall rs, respects (k rs)) ->
  respects (complete_args sc f args k).
Proof.
  intros A sc f. unfold Text.complete. induction (fn_defaults f) as [|d ds IH];
    intros [|a args] k D B.
  - apply B.
  - apply fault_scope.
  - destruct d as [e|]; [|apply fault_scope].
    apply bind_scope; [apply D; left; reflexivity|]. intro. apply IH.
    + intros x H. apply D. right. exact H.
    + intro. apply B.
  - destruct d; (apply IH; [intros x H; apply D; right; exact H|intro; apply B]).
Qed.

Lemma quiet_scope : forall A (p : L.prog A), respects p -> respects (L.quiet p).
Proof.
  intros A p P K k Ret. split; [exact I|]. split; [exact I|].
  apply P. intro a. exact (Ret a).
Qed.

Definition pieces (f : func) :=
  match fn_body f with
  | None => True
  | Some body =>
     let sc := scope_of f in
     defaults_scope sc (fn_defaults f) /\ block_scope sc body /\
     (String.eqb (fn_name f) (fn_class f ++ "::constructor")%string = true ->
      forall env this, constructor_place this -> linked env -> respects (run_init sc env this (fn_inits f) (fields_of_class kernel_names (fn_class f))))
  end.

Lemma defaulted_scope : forall f args, fn_body f = None -> forall code,
  respects (Text.run_function kernel_names kernel_global kernel_layout kernel_tables marks code f args).
Proof.
  intros f args Empty code. unfold Text.run_function. rewrite Empty.
  destruct (fn_noexcept f); [apply quiet_scope|].
  all: destruct (defaulted_constructor f); [|apply fault_scope].
  all: destruct (parameter_types _ _) as [|[t mode] [|p ps]]; try apply fault_scope.
  all: destruct mode; destruct args as [|[v|q|q] [|a rest]];
    first [apply fault_scope|apply bind_scope; [apply obtain_scope|intro; apply done_scope]].
Qed.

Lemma guarded_scope : forall A (b : bool) (p : L.prog A), respects p ->
  respects (if b then L.quiet p else p).
Proof. intros A [] p P; [apply quiet_scope|]; exact P. Qed.

Lemma constructor_cell : forall A v (body : place -> L.prog A),
  (forall p, constructor_place p -> respects (body p)) -> respects (L.with_cell v body).
Proof.
  intros A v body Body K k Ret a InitAt. apply fresh_scope. apply Body.
  - apply install_rest in InitAt. split; [destruct watch; try exact I; exact InitAt|reflexivity].
  - intro. apply Ret.
Qed.

Theorem function_scope : forall f code args, valid_code code -> pieces f ->
  respects (Text.run_function kernel_names kernel_global kernel_layout kernel_tables marks code f args).
Proof.
  intros f code args Valid P. unfold pieces in P. destruct (fn_body f) as [body|] eqn:Body.
  2: { apply defaulted_scope. exact Body. }
  destruct P as (Defaults & Block & Init).
  unfold Text.run_function. rewrite Body. destruct (kind_of _ _ _) as [kind|]; [|apply fault_scope].
  apply guarded_scope.
  assert (Run : forall env args, linked env -> respects (complete_args (scope_of f) f args (fun rs =>
      Text.bind_entry kernel_names kernel_layout marks (scope_of f) code 0 (fn_params f) rs env
        (Text.body_in kernel_names kernel_global kernel_layout kernel_tables marks (scope_of f) kind body)))).
  { intros env rs E. apply complete_scope; [exact Defaults|]. intros. apply bind_entry_scope; [exact Valid|].
    intros ls L. apply body_scope; [exact Block|exact (L E)]. }
  destruct (_ || _); [apply Run; apply linked_empty|].
  destruct (String.eqb (fn_name f) _).
  - destruct (intern _ _); [|apply fault_scope]. apply complete_scope; [exact Defaults|].
    intro. apply constructor_cell. intros this Born. apply params_scope. intros ls L.
    assert (E : linked ls) by (apply L; apply linked_cons; [apply linked_empty|exact I]).
    apply bind_scope; [apply Init; [reflexivity|exact Born|exact E]|]. intros _.
    apply bind_scope; [apply Block; exact E|]. intro. apply bind_scope; [apply result_scope|].
    intros _. apply bind_scope; [first [apply load_scope|apply peek_scope]|intro; apply done_scope].
  - destruct args; [apply fault_scope|]. apply located_scope. intro. apply Run. apply linked_cons; [apply linked_empty|exact I].
Qed.

(* Functions can be checked once over the captured function table.
   A lambda only needs its own body checked where Apply actually enters it. *)
Definition functions_checked := forall j f, kernel_function j = Some f -> pieces f.
Definition lambda_checked (x : config) :=
  match x with
  | Running (Apply (Lambda self sc kind ps body env) _ _) _ _ =>
      applying (Lambda self sc kind ps body env) (block_scope sc body)
  | _ => True
  end.
Theorem source_checked : client_only = false -> functions_checked -> forall x, lambda_checked x -> source_body x.
Proof.
  intros Out Fs [c K s| |] Lamb; try exact I. destruct c; try exact I.
  - cbn [source_body]. intros f _ _ Look.
    apply (function_scope _ _ _ (fun E => False_rect _ (diff_true_false (eq_trans (eq_sym E) Out))) (Fs _ _ Look)). intro. exact I.
  - destruct f. cbn [source_body]. cbn [lambda_checked] in Lamb.
    apply lambda_scope; [exact (applying_rest _ _ Lamb)| |intro; exact I].
    intro On. unfold applying in Lamb. rewrite On in Lamb. exact (proj1 Lamb).
Qed.

End Inspection.

Definition use_sites := forall i G d, owed i -> NativeUnrKernelMembers.fit (environment i) ->
  led i G d -> lambda_checked (snd d) /\ permitted G (snd d).

Theorem after_bindings : functions_checked -> use_sites -> reserve_origin -> m7 host.
Proof.
  intros Fs Uses. apply after_library. intros i G d Ow Fit Le.
  destruct (Uses i G d Ow Fit Le) as [L P]. exact (conj (source_checked eq_refl Fs _ L) P).
Qed.

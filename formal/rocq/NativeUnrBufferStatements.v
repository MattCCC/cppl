(* Declarations inherit their type check from the enclosing function.
   The syntactic check here covers explicit calls only. All implicit
   numbers and dynamic operand orders were checked for arbitrary inputs. *)
From Stdlib Require Import String List ZArith Bool Arith Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxInduction NativeCxxParser NativeCxxValue
  NativeCxxMachine NativeCxxSemantics NativeCxxOperands NativeCxxOrder NativeKernelProgram NativeKernelSourceDispatch
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrMarks NativeUnrBufferJoin NativeUnrBufferCalls
  NativeUnrBufferPrograms NativeUnrBufferTableScope NativeUnrBufferBindings NativeUnrCalls NativeUnrScope
  NativeUnrBufferEndpoint NativeUnrBufferStack NativeUnrBufferDecl NativeUnrBufferInput
  NativeUnrBufferOperands NativeUnrBufferDispatch NativeUnrBufferExpressions NativeUnrBufferControl.
From CppL Require NativeUnrRun NativeUnrLibrary NativeUnrSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation run_expr :=
  (Text.eval kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation run_stmt :=
  (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks).

Section Inspection.
Context {review : traversal} {watch : observation}.

Definition body_ok (f : func) :=
  at_heap_level f ||
    (negb (NativeCxxParser.member_of (fn_class f) (mk_classes marks)) &&
     match fn_body f with Some s => instructions s | None => true end).

Definition no_local_buffers (f : func) :=
  at_heap_level f || match fn_body f with Some s => unmarked_locals s | None => true end.

Theorem checked_entries : forallb (fun x => negb (outside_check (fst x) || all_entries) ||
  (body_ok (snd x) && (all_entries || no_local_buffers (snd x)))) kernel_functions = true.
Proof. unfold body_ok, no_local_buffers. destruct review as [[[]]|], watch as [[]]; vm_compute; reflexivity. Qed.

Lemma destroy_scope : forall A last (p : L.prog A),
  respects last -> respects p -> respects (L.destroying last p).
Proof.
  intros A last p Last Body K k Ret. split; [exact I|]. split.
  - intro e. apply Last. intros. exact I.
  - apply Body. intro a. apply quiet_scope; [exact Last|]. intro. apply Ret.
Qed.

Lemma plain_object : forall A t v (k : place -> L.prog A),
  (forall p, respects (k p)) -> respects (Text.with_object kernel_tables marks None t v k).
Proof.
  intros A t v k Ret. unfold Text.with_object. apply cell_scope. intro p.
  cbn [Text.constructor_of Text.destructor_of]. destruct (destructor kernel_tables t) eqn:D; [|apply Ret].
  apply destroy_scope; [|apply Ret]. apply bind_scope; [|intro; apply done_scope].
  apply ordinary_call. destruct t; try discriminate D.
  eapply ordinary_user; [|exact D]. vm_compute. reflexivity.
Qed.

Lemma test_scope : forall sc env c k, condition_ok c = true -> linked env ->
  (forall ls b, linked ls -> respects (k ls b)) ->
  respects (Text.test kernel_names kernel_global kernel_layout kernel_tables marks sc env c k).
Proof.
  intros sc env [e|t x e] k Test Env Ret; cbn [Text.test]; apply bind_scope;
    [apply (eval_scope e Test); exact Env| |apply (eval_scope e Test); exact Env|].
  - intro. apply bind_scope; [apply truth_scope|intro; apply Ret; exact Env].
  - intro. apply declare_scope. intros [|[y [| | | |]] ls] L; try apply fault_scope.
    all: apply bind_scope; [apply truth_scope|intro; apply Ret; exact (L Env)].
Qed.

Lemma finish_scope : forall kind r, respects (Text.finish kernel_layout kind r).
Proof. intros. unfold Text.finish. leaf_scopes. Qed.

Lemma leaving_scope : forall sc x p, respects (Text.leaving marks sc x p).
Proof.
  intros sc x p. unfold Text.leaving. destruct (given_here _ _ _); [|apply load_scope].
  destruct (table_entry _ _ _) eqn:T; [|apply load_scope].
  apply bind_scope; [apply ordinary_call; exact (table_number _ _ _ T)|apply read_scope].
Qed.

Lemma return_scope : forall sc kind current env o k, instructions (SReturn o) = true -> linked env ->
  respects (run_stmt sc kind current env (SReturn o) k).
Proof.
  intros sc kind current env [e|] k Test Env; [|apply done_scope].
  pose proof (eval_scope e Test sc env Env) as E.
  destruct e; try solve [apply bind_scope; [exact E|apply finish_scope]].
  destruct kind; try solve [apply bind_scope; [exact E|apply finish_scope]].
  cbn [Text.exec_stmt]. destruct (assoc _ _) as [[| | | |]|];
    try solve [apply bind_scope; [exact E|apply finish_scope]].
  apply bind_scope; [apply leaving_scope|]. intro. apply bind_scope; [apply initialize_scope|intro; apply done_scope].
Qed.

Section Function.
Variable sc : scope.
Variable binders : list (string * cty).
Hypothesis LocalType : forall x t n env, In (x,t) binders ->
  named_class (mk_classes marks) t = Some n ->
  match review with
  | Inspect _ => n = "FrameBuffer" /\ exists c, local_type kernel_names sc env t = Some (RVec (RClass c))
  | WithoutCheck => False
  end.

Definition contained s := incl (stmt_binders s) binders.
Definition executes s := contained s -> instructions s = true ->
  forall kind current env k, linked env -> (forall ls, linked ls -> respects (k ls)) -> respects (run_stmt sc kind current env s k).

Lemma local_object : forall t x i, executes (SDecl t x i).
Proof.
  intros t x i InScope Test kind current env k Env Ret.
  assert (Binder : In (x,t) binders) by (apply InScope; left; reflexivity).
  cbn [instructions] in Test.
  assert (Unmarked : forall u, Text.constructed_class marks t i = None ->
    respects (L.sequel (Text.init_value kernel_names kernel_global kernel_layout kernel_tables marks sc env u i)
      (fun v => Text.with_object kernel_tables marks (Text.constructed_class marks t i) u v
        (fun p => k ((x,LObj (declared_type kernel_names kernel_global kernel_tables sc
          (Text.declared env) u i) p) :: env))))).
  { intros u N. rewrite N. apply bind_scope; [apply init_scope; [exact Test|exact Env]|].
    intro. apply plain_object. intro. apply Ret. apply linked_cons; [exact Env|exact I]. }
  destruct (Text.constructed_class marks t i) as [n|] eqn:Class.
  - destruct i as [|e|es|[|e es]]; try discriminate Class;
      destruct (is_reference t) eqn:Ref.
    all: lazymatch type of Ref with
    | _ = true => cbn [Text.exec_stmt]; rewrite Ref; apply fault_scope
    | _ = false => pose proof (LocalType x t n (Text.declared env) Binder Class) as TypeHere;
       destruct review as [r|]; [|contradiction];
       eapply (@declaration_linked r watch); [exact Class|exact TypeHere|exact Ref|auto|
       intros ls L; apply Ret; exact (L Env)]
    end.
  - pose proof (fun u => Unmarked u eq_refl) as Plain. rewrite <- Class in Plain.
    assert (Reference : forall e, numbers e = true ->
      respects (L.sequel (run_expr sc env e)
        (fun r => Text.declare kernel_names kernel_layout marks sc t x r env k))).
    { intros e E. apply bind_scope; [apply (eval_scope e E); exact Env|intro; apply declare_scope; intros ls L; apply Ret; exact (L Env)]. }
    destruct i as [|e|es|es]; try destruct e; cbn [Text.exec_stmt].
    all: lazymatch goal with
    | |- respects (if is_reference ?ty then _ else _) =>
      destruct (is_reference ty);
      [lazymatch goal with |- respects (L.fault _) => apply fault_scope | _ => apply Reference; exact Test end
      |destruct (local_type kernel_names sc (Text.declared env) t); [apply Plain|apply fault_scope]]
    | _ => destruct (Text.lambda_result _ _ _); [|apply fault_scope];
      repeat match goal with |- respects (match ?v with _ => _ end) => destruct v end;
      apply Ret; (apply linked_cons; [exact Env|intro; constructor; assumption])
    end.
Qed.

Definition inner kind current env s := run_stmt sc kind current env s (fun _ => L.done CNext).

Lemma inner_scope : forall s, executes s -> contained s -> instructions s = true ->
  forall kind current env, linked env -> respects (inner kind current env s).
Proof. intros s E C N kind curr env Env. apply E; [exact C|exact N|exact Env|intros; apply done_scope]. Qed.

Lemma reversed_scope : forall e env body forward, numbers e = true -> linked env ->
  (forall p, respects (body p)) -> respects forward ->
  respects (on_reversed e (fun a => L.sequel (run_expr sc env a)
    (fun r => L.sequel (L.elements r) (fun ps => L.for_each (rev ps) body))) forward).
Proof.
  intros e env body forward N Env B F. destruct e; try exact F.
  destruct e; try exact F. destruct l as [|a [|b es]]; try exact F.
  cbn [on_reversed]. destruct (String.eqb _ _); [|exact F].
  cbn [numbers forallb andb] in N. apply andb_prop in N as [N _]. apply andb_prop in N as [N _]. apply andb_prop in N as [N _].
  apply bind_scope; [apply (eval_scope a N); exact Env|]. intro. apply bind_scope; [apply elements_scope|].
  intro. apply each_place. exact B.
Qed.

Lemma range_body : forall t xs e a, executes a -> executes (SForRange t xs e a).
Proof.
  intros t xs e a A InScope Test kind current env k Env Ret.
  unfold contained in InScope. cbn [stmt_binders] in InScope.
  apply incl_app_inv in InScope as [_ InScope]. apply incl_app_inv in InScope as [_ InScope].
  cbn [instructions] in Test. apply andb_prop in Test as [E Test].
  pose proof (inner_scope a A InScope Test kind current) as Inner.
  cbn [Text.exec_stmt]. apply then_scope; [|apply Ret; exact Env].
  apply reversed_scope; [exact E|exact Env| |apply bind_scope; [apply (eval_scope e E); exact Env|intro; apply range_scope]].
  all: intro; destruct xs as [|x [|y ys]]; [apply binding_scope|apply declare_scope|apply binding_scope];
    intros ls L; apply Inner; exact (L Env).
Qed.

Lemma groups_scope : forall e gs, Forall (fun g => executes (snd g)) gs -> executes (SSwitch e gs).
Proof.
  intros e gs H InScope Test kind current env k Env Ret.
  unfold contained in InScope. cbn [stmt_binders] in InScope. apply incl_app_inv in InScope as [_ Inc].
  cbn [instructions] in Test. apply andb_prop in Test as [E N].
  cbn [Text.exec_stmt]. apply bind_scope; [apply (eval_scope _ E); exact Env|]. intro r.
  apply bind_scope; [apply read_scope|]. intro v. apply then_scope; [|apply Ret; exact Env]. apply switch_scope.
  induction H as [|[ls a] gs A _ IH]; [constructor|].
  cbn [forallb] in N. apply andb_prop in N as [T N]. cbn beta iota in Inc.
  apply incl_app_inv in Inc as [I J]. constructor; [exact (inner_scope a A I T kind current env Env)|].
  apply IH; assumption.
Qed.

Lemma try_scope : forall a hs, executes a -> Forall (fun h => executes (snd h)) hs -> executes (STry a hs).
Proof.
  intros a hs A H InScope Test kind current env k Env Ret.
  unfold contained in InScope. cbn [stmt_binders] in InScope. apply incl_app_inv in InScope as [Ia Inc].
  cbn [instructions] in Test. apply andb_prop in Test as [T N].
  cbn [Text.exec_stmt]. apply then_scope; [|apply Ret; exact Env].
  apply handlers_scope; [exact (inner_scope a A Ia T kind current env Env)|].
  intro ex. induction H as [|[t s] hs S _ IH]; [discriminate|].
  cbn [forallb] in N. apply andb_prop in N as [Ts N]. cbn beta iota in Inc.
  apply incl_app_inv in Inc as [I J]. cbn [Text.handler]. destruct (catches t ex).
  - intros q Eq. injection Eq as <-. exact (inner_scope s S I Ts kind (Some ex) env Env).
  - apply IH; assumption.
Qed.

Lemma statements_scope : forall s, executes s.
Proof.
  apply (stmt_cases (fun _ => True) executes (fun _ => True) (fun _ => True)).
  all: try solve [intros; exact I].
  - intros _ _ kind current env k Env Ret. apply Ret. exact Env.
  - intros a b A B C T kind current env k Env Ret. unfold contained in C.
    cbn [stmt_binders] in C. apply incl_app_inv in C as [I J].
    cbn [instructions] in T. apply andb_prop in T as [M N].
    cbn [Text.exec_stmt]. apply A; [exact I|exact M|exact Env|]. intros ls L. apply B; assumption.
  - intros a A C T kind current env k Env Ret. cbn [Text.exec_stmt]. apply then_scope; [|apply Ret; exact Env].
    exact (inner_scope a A C T kind current env Env).
  - intros e _ _ T kind current env k Env Ret. cbn [Text.exec_stmt].
    apply bind_scope; [apply (eval_scope e T); exact Env|intro; apply Ret; exact Env].
  - intros t x i _. apply local_object.
  - intros t xs e _ _ T kind current env k Env Ret. cbn [Text.exec_stmt].
    apply bind_scope; [apply (eval_scope e T); exact Env|intro; apply binding_scope; intros ls L; apply Ret; exact (L Env)].
  - intros x t _ _ kind current env k Env Ret. cbn [Text.exec_stmt].
    scope_steps ltac:(fun _ => apply Ret; apply linked_cons; [exact Env|exact I]).
  - intros _ _ kind current env k Env Ret. apply Ret. exact Env.
  - intros o _ _ T kind current env k Env Ret. apply return_scope; assumption.
  - intros es _ _ T kind current env k Env Ret. destruct kind; [|apply fault_scope].
    cbn [Text.exec_stmt]. apply bind_scope; [apply arguments_scope; apply at_env; [exact Env|exact (list_scope_checked es T)]|].
    intro. apply bind_scope; [apply initialize_scope|intro; apply done_scope].
  - intros flag first c a b First _ A B C T kind current env k Env Ret.
    unfold contained in C. cbn [stmt_binders] in C. apply incl_app_inv in C as [Ifirst C].
    apply incl_app_inv in C as [_ C]. apply incl_app_inv in C as [Ia Ib].
    cbn [instructions] in T. apply andb_prop in T as [T Tb]. apply andb_prop in T as [T Ta].
    apply andb_prop in T as [Tf Tc]. cbn [Text.exec_stmt].
    apply then_scope; [|apply Ret; exact Env]. apply First; [exact Ifirst|exact Tf|exact Env|]. intros ls L.
    apply test_scope; [exact Tc|exact L|]. intros ls' [|] L'.
    + exact (inner_scope a A Ia Ta kind current ls' L').
    + exact (inner_scope b B Ib Tb kind current ls' L').
  - intros c a _ A C T kind current env k Env Ret.
    unfold contained in C. cbn [stmt_binders] in C. apply incl_app_inv in C as [_ Ia].
    cbn [instructions] in T. apply andb_prop in T as [Tc Ta].
    destruct c as [e|t x e]; cbn [Text.exec_stmt]; apply then_scope; [|apply Ret; exact Env| |apply Ret; exact Env].
    + apply loop_scope; [|exact (inner_scope a A Ia Ta kind current env Env)|apply done_scope].
      apply bind_scope; [apply (eval_scope e Tc); exact Env|apply truth_scope].
    + apply loop_scope; [apply done_scope| |apply done_scope].
      apply test_scope; [exact Tc|exact Env|]. intros ls [|] L; [exact (inner_scope a A Ia Ta kind current ls L)|apply done_scope].
  - intros first c e a First _ _ A C T kind current env k Env Ret.
    unfold contained in C. cbn [stmt_binders] in C. apply incl_app_inv in C as [Ifirst C].
    apply incl_app_inv in C as [_ C]. apply incl_app_inv in C as [_ Ia].
    cbn [instructions] in T. apply andb_prop in T as [T Ta]. apply andb_prop in T as [T Te].
    apply andb_prop in T as [Tf Tc]. cbn [Text.exec_stmt]. apply then_scope; [|apply Ret; exact Env].
    apply First; [exact Ifirst|exact Tf|exact Env|]. intros ls L.
    apply loop_scope; [|exact (inner_scope a A Ia Ta kind current ls L)|].
    + apply bind_scope; [apply (eval_scope c Tc); exact L|apply truth_scope].
    + apply bind_scope; [apply (eval_scope e Te); exact L|intro; apply done_scope].
  - intros t xs e a _ A. apply range_body. exact A.
  - intros e gs _ H. apply groups_scope. exact H.
  - intros _ _ kind current env k Env Ret. apply done_scope.
  - intros _ _ kind current env k Env Ret. apply done_scope.
  - intros o _ _ _ kind current env k Env Ret. cbn [Text.exec_stmt]. leaf_scopes.
  - apply try_scope.
Qed.

End Function.

Lemma body_in_scope : forall j f s, kernel_function j = Some f ->
  (outside_check j || all_entries) = true -> fn_body f = Some s -> block_scope (scope_of f) s.
Proof.
  intros j f s Found Allowed Body. unfold kernel_function in Found.
  destruct (table_lookup j kernel_functions) as [g|] eqn:Look; [|discriminate].
  destruct (at_heap_level g) eqn:Client; [discriminate|]. injection Found as ->.
  pose proof (lookup_in _ _ _ _ Look) as Listed.
  pose proof (proj1 (forallb_forall _ _) checked_entries (j,f) Listed) as Test.
  cbn [fst snd] in Test. rewrite Allowed in Test. cbn [negb orb] in Test.
  apply andb_prop in Test as [Test Plain]. unfold body_ok in Test. rewrite Client, Body in Test.
  cbn [orb] in Test. apply andb_prop in Test as [C T]. apply negb_true_iff in C.
  intros kind env Env.
  assert (Typed : forall x t n ls, In (x,t) (stmt_binders s) ->
    named_class (mk_classes marks) t = Some n ->
    match review with
    | Inspect _ => n = "FrameBuffer" /\ exists c, local_type kernel_names (scope_of f) ls t = Some (RVec (RClass c))
    | WithoutCheck => False
    end).
  { intros x t n ls Binder Mark. destruct review as [r|].
    - apply (marked_local j f x t n ls Listed C); [|exact Mark].
      unfold function_binders. rewrite Body. apply in_or_app. right.
      apply in_or_app. right. apply in_or_app. right. exact Binder.
    - unfold no_local_buffers in Plain. rewrite Client, Body in Plain.
      cbn [all_entries orb] in Plain.
      pose proof (proj1 (forallb_forall _ _) Plain (x,t) Binder) as No.
      cbn [snd] in No. rewrite Mark in No. discriminate. }
  apply (statements_scope (scope_of f) (stmt_binders s) Typed s (incl_refl _) T); [exact Env|].
  intros. apply done_scope.
Qed.

End Inspection.

Section Inspection.
Context {review : inspection} {watch : observation}.

Theorem checked_bodies : forallb (fun x => body_ok (snd x)) kernel_functions = true.
Proof.
  apply forallb_forall. intros x H.
  pose proof (proj1 (forallb_forall _ _) (@checked_entries review watch) x H) as E.
  cbn [all_entries] in E. rewrite orb_true_r in E. exact (proj1 (andb_prop _ _ E)).
Qed.

Theorem all_bodies : bodies_checked.
Proof.
  intros j f s Found. exact (@body_in_scope review watch j f s Found (orb_true_r _)).
Qed.

Theorem captured_functions : functions_checked.
Proof. exact (from_bodies all_bodies). Qed.

End Inspection.

Theorem captured_disciplines : use_sites -> disciplines.
Proof.
  intros Sites i G d Ow Fit Le. destruct (Sites i G d Ow Fit Le) as [L P].
  exact (conj (body_checked _ (libraries_checked _ (source_checked captured_functions _ L))) P).
Qed.

Theorem stays_at_sites : use_sites -> reserve_origin -> stays.
Proof. intro Sites. exact (stays_from_inputs (captured_disciplines Sites)). Qed.

Theorem after_statements : use_sites -> reserve_origin -> m7 host.
Proof. exact (after_expressions all_bodies). Qed.

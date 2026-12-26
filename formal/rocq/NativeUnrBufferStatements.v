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

Definition condition_ok c := match c with CExpr e | CDecl _ _ e => numbers e end.

Fixpoint instructions (s : stmt) : bool :=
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
  end.

Definition body_ok (f : func) :=
  at_heap_level f ||
    (negb (NativeCxxParser.member_of (fn_class f) (mk_classes marks)) &&
     match fn_body f with Some s => instructions s | None => true end).

Theorem checked_bodies : forallb (fun x => body_ok (snd x)) kernel_functions = true.
Proof. vm_compute. reflexivity. Qed.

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

Lemma test_scope : forall sc env c k, condition_ok c = true ->
  (forall ls b, respects (k ls b)) ->
  respects (Text.test kernel_names kernel_global kernel_layout kernel_tables marks sc env c k).
Proof.
  intros sc env [e|t x e] k Test Ret; cbn [Text.test]; apply bind_scope;
    [apply (eval_scope e Test)| |apply (eval_scope e Test)|].
  - intro. apply bind_scope; [apply truth_scope|apply Ret].
  - intro. apply declare_scope. intros [|[y [| | | |]] ls]; try apply fault_scope.
    all: apply bind_scope; [apply truth_scope|apply Ret].
Qed.

Lemma finish_scope : forall kind r, respects (Text.finish kernel_layout kind r).
Proof. intros. unfold Text.finish. leaf_scopes. Qed.

Lemma leaving_scope : forall sc x p, respects (Text.leaving marks sc x p).
Proof.
  intros sc x p. unfold Text.leaving. destruct (given_here _ _ _); [|intros ? ? Ret; exact Ret].
  destruct (table_entry _ _ _) eqn:T; [|intros ? ? Ret; exact Ret].
  apply bind_scope; [apply ordinary_call; exact (table_number _ _ _ T)|apply read_scope].
Qed.

Lemma return_scope : forall sc kind current env o k, instructions (SReturn o) = true ->
  respects (run_stmt sc kind current env (SReturn o) k).
Proof.
  intros sc kind current env [e|] k Test; [|apply done_scope].
  pose proof (eval_scope e Test sc env) as E.
  destruct e; try solve [apply bind_scope; [exact E|apply finish_scope]].
  destruct kind; try solve [apply bind_scope; [exact E|apply finish_scope]].
  cbn [Text.exec_stmt]. destruct (assoc _ _) as [[| | | |]|];
    try solve [apply bind_scope; [exact E|apply finish_scope]].
  apply bind_scope; [apply leaving_scope|]. intro. apply bind_scope; [apply initialize_scope|intro; apply done_scope].
Qed.

Section Function.
Variable j : positive.
Variable f : func.
Hypothesis Fun : In (j,f) kernel_functions.
Hypothesis Client : NativeCxxParser.member_of (fn_class f) (mk_classes marks) = false.
Local Abbreviation sc := (scope_of f).

Definition contained s := incl (stmt_binders s) (function_binders f).
Definition executes s := contained s -> instructions s = true ->
  forall kind current env k, (forall ls, respects (k ls)) -> respects (run_stmt sc kind current env s k).

Lemma local_object : forall t x i, executes (SDecl t x i).
Proof.
  intros t x i InScope Test kind current env k Ret.
  assert (Binder : In (x,t) (function_binders f)) by (apply InScope; left; reflexivity).
  cbn [instructions] in Test.
  assert (Unmarked : forall u, Text.constructed_class marks t i = None ->
    respects (L.sequel (Text.init_value kernel_names kernel_global kernel_layout kernel_tables marks sc env u i)
      (fun v => Text.with_object kernel_tables marks (Text.constructed_class marks t i) u v
        (fun p => k ((x,LObj (declared_type kernel_names kernel_global kernel_tables sc
          (Text.declared env) u i) p) :: env))))).
  { intros u N. rewrite N. apply bind_scope; [apply init_scope; exact Test|].
    intro. apply plain_object. intro. apply Ret. }
  destruct (Text.constructed_class marks t i) as [n|] eqn:Class.
  - destruct i as [|e|es|[|e es]]; try discriminate Class;
      destruct (is_reference t) eqn:Ref.
    all: lazymatch type of Ref with
    | _ = true => cbn [Text.exec_stmt]; rewrite Ref; apply fault_scope
    | _ = false => eapply declaration_scope; [exact Fun|exact Client|exact Binder|exact Class|exact Ref|auto|exact Ret]
    end.
  - pose proof (fun u => Unmarked u eq_refl) as Plain. rewrite <- Class in Plain.
    assert (Reference : forall e, numbers e = true ->
      respects (L.sequel (run_expr sc env e)
        (fun r => Text.declare kernel_names kernel_layout marks sc t x r env k))).
    { intros e E. apply bind_scope; [apply (eval_scope e E)|intro; apply declare_scope; exact Ret]. }
    destruct i as [|e|es|es]; try destruct e; cbn [Text.exec_stmt].
    all: lazymatch goal with
    | |- respects (if is_reference ?ty then _ else _) =>
      destruct (is_reference ty);
      [lazymatch goal with |- respects (L.fault _) => apply fault_scope | _ => apply Reference; exact Test end
      |destruct (local_type kernel_names sc (Text.declared env) t); [apply Plain|apply fault_scope]]
    | _ => destruct (Text.lambda_result _ _ _); [|apply fault_scope];
      repeat match goal with |- respects (match ?v with _ => _ end) => destruct v end; apply Ret
    end.
Qed.

Definition inner kind current env s := run_stmt sc kind current env s (fun _ => L.done CNext).

Lemma inner_scope : forall s, executes s -> contained s -> instructions s = true ->
  forall kind current env, respects (inner kind current env s).
Proof. intros s E C N kind curr env. apply E; [exact C|exact N|intros; apply done_scope]. Qed.

Lemma reversed_scope : forall e env body forward, numbers e = true ->
  (forall p, respects (body p)) -> respects forward ->
  respects (on_reversed e (fun a => L.sequel (run_expr sc env a)
    (fun r => L.sequel (L.elements r) (fun ps => L.for_each (rev ps) body))) forward).
Proof.
  intros e env body forward N B F. destruct e; try exact F.
  destruct e; try exact F. destruct l as [|a [|b es]]; try exact F.
  cbn [on_reversed]. destruct (String.eqb _ _); [|exact F].
  cbn [numbers forallb andb] in N. apply andb_prop in N as [N _].
  apply bind_scope; [apply (eval_scope a N)|]. intro. apply bind_scope; [apply elements_scope|].
  intro. apply each_place. exact B.
Qed.

Lemma range_body : forall t xs e a, executes a -> executes (SForRange t xs e a).
Proof.
  intros t xs e a A InScope Test kind current env k Ret.
  unfold contained in InScope. cbn [stmt_binders] in InScope.
  apply incl_app_inv in InScope as [_ InScope]. apply incl_app_inv in InScope as [_ InScope].
  cbn [instructions] in Test. apply andb_prop in Test as [E Test].
  pose proof (inner_scope a A InScope Test kind current) as Inner.
  cbn [Text.exec_stmt]. apply then_scope; [|apply Ret].
  apply reversed_scope; [exact E| |apply bind_scope; [apply (eval_scope e E)|intro; apply range_scope]].
  all: intro; destruct xs as [|x [|y ys]]; [apply binding_scope|apply declare_scope|apply binding_scope]; apply Inner.
Qed.

Lemma groups_scope : forall e gs, Forall (fun g => executes (snd g)) gs -> executes (SSwitch e gs).
Proof.
  intros e gs H InScope Test kind current env k Ret.
  unfold contained in InScope. cbn [stmt_binders] in InScope. apply incl_app_inv in InScope as [_ Inc].
  cbn [instructions] in Test. apply andb_prop in Test as [E N].
  cbn [Text.exec_stmt]. apply bind_scope; [apply (eval_scope _ E)|]. intro r.
  apply bind_scope; [apply read_scope|]. intro v. apply then_scope; [|apply Ret]. apply switch_scope.
  induction H as [|[ls a] gs A _ IH]; [constructor|].
  cbn [forallb] in N. apply andb_prop in N as [T N]. cbn beta iota in Inc.
  apply incl_app_inv in Inc as [I J]. constructor; [exact (inner_scope a A I T kind current env)|].
  apply IH; assumption.
Qed.

Lemma try_scope : forall a hs, executes a -> Forall (fun h => executes (snd h)) hs -> executes (STry a hs).
Proof.
  intros a hs A H InScope Test kind current env k Ret.
  unfold contained in InScope. cbn [stmt_binders] in InScope. apply incl_app_inv in InScope as [Ia Inc].
  cbn [instructions] in Test. apply andb_prop in Test as [T N].
  cbn [Text.exec_stmt]. apply then_scope; [|apply Ret].
  apply handlers_scope; [exact (inner_scope a A Ia T kind current env)|].
  intro ex. induction H as [|[t s] hs S _ IH]; [discriminate|].
  cbn [forallb] in N. apply andb_prop in N as [Ts N]. cbn beta iota in Inc.
  apply incl_app_inv in Inc as [I J]. cbn [Text.handler]. destruct (catches t ex).
  - intros q Eq. injection Eq as <-. exact (inner_scope s S I Ts kind (Some ex) env).
  - apply IH; assumption.
Qed.

Lemma statements_scope : forall s, executes s.
Proof.
  apply (stmt_cases (fun _ => True) executes (fun _ => True) (fun _ => True)).
  all: try solve [intros; exact I].
  - intros _ _ kind current env k Ret. apply Ret.
  - intros a b A B C T kind current env k Ret. unfold contained in C.
    cbn [stmt_binders] in C. apply incl_app_inv in C as [I J].
    cbn [instructions] in T. apply andb_prop in T as [M N].
    cbn [Text.exec_stmt]. apply A; [exact I|exact M|]. intro. apply B; assumption.
  - intros a A C T kind current env k Ret. cbn [Text.exec_stmt]. apply then_scope; [|apply Ret].
    exact (inner_scope a A C T kind current env).
  - intros e _ _ T kind current env k Ret. cbn [Text.exec_stmt].
    apply bind_scope; [apply (eval_scope e T)|intro; apply Ret].
  - intros t x i _. apply local_object.
  - intros t xs e _ _ T kind current env k Ret. cbn [Text.exec_stmt].
    apply bind_scope; [apply (eval_scope e T)|intro; apply binding_scope; exact Ret].
  - intros x t _ _ kind current env k Ret. cbn [Text.exec_stmt].
    scope_steps ltac:(fun _ => apply Ret).
  - intros _ _ kind current env k Ret. apply Ret.
  - intros o _ _ T kind current env k Ret. apply return_scope. exact T.
  - intros es _ _ T kind current env k Ret. destruct kind; [|apply fault_scope].
    cbn [Text.exec_stmt]. apply bind_scope; [apply arguments_scope; apply at_env; exact (list_scope_checked es T)|].
    intro. apply bind_scope; [apply initialize_scope|intro; apply done_scope].
  - intros flag first c a b First _ A B C T kind current env k Ret.
    unfold contained in C. cbn [stmt_binders] in C. apply incl_app_inv in C as [Ifirst C].
    apply incl_app_inv in C as [_ C]. apply incl_app_inv in C as [Ia Ib].
    cbn [instructions] in T. apply andb_prop in T as [T Tb]. apply andb_prop in T as [T Ta].
    apply andb_prop in T as [Tf Tc]. cbn [Text.exec_stmt].
    apply then_scope; [|apply Ret]. apply First; [exact Ifirst|exact Tf|]. intro ls.
    apply test_scope; [exact Tc|]. intros ls' [|].
    + exact (inner_scope a A Ia Ta kind current ls').
    + exact (inner_scope b B Ib Tb kind current ls').
  - intros c a _ A C T kind current env k Ret.
    unfold contained in C. cbn [stmt_binders] in C. apply incl_app_inv in C as [_ Ia].
    cbn [instructions] in T. apply andb_prop in T as [Tc Ta].
    destruct c as [e|t x e]; cbn [Text.exec_stmt]; apply then_scope; [|apply Ret| |apply Ret].
    + apply loop_scope; [|exact (inner_scope a A Ia Ta kind current env)|apply done_scope].
      apply bind_scope; [apply (eval_scope e Tc)|apply truth_scope].
    + apply loop_scope; [apply done_scope| |apply done_scope].
      apply test_scope; [exact Tc|]. intros ls [|]; [exact (inner_scope a A Ia Ta kind current ls)|apply done_scope].
  - intros first c e a First _ _ A C T kind current env k Ret.
    unfold contained in C. cbn [stmt_binders] in C. apply incl_app_inv in C as [Ifirst C].
    apply incl_app_inv in C as [_ C]. apply incl_app_inv in C as [_ Ia].
    cbn [instructions] in T. apply andb_prop in T as [T Ta]. apply andb_prop in T as [T Te].
    apply andb_prop in T as [Tf Tc]. cbn [Text.exec_stmt]. apply then_scope; [|apply Ret].
    apply First; [exact Ifirst|exact Tf|]. intro ls.
    apply loop_scope; [|exact (inner_scope a A Ia Ta kind current ls)|].
    + apply bind_scope; [apply (eval_scope c Tc)|apply truth_scope].
    + apply bind_scope; [apply (eval_scope e Te)|intro; apply done_scope].
  - intros t xs e a _ A. apply range_body. exact A.
  - intros e gs _ H. apply groups_scope. exact H.
  - intros _ _ kind current env k Ret. apply done_scope.
  - intros _ _ kind current env k Ret. apply done_scope.
  - intros o _ _ _ kind current env k Ret. cbn [Text.exec_stmt]. leaf_scopes.
  - apply try_scope.
Qed.

End Function.

Theorem all_bodies : bodies_checked.
Proof.
  intros j f s Found Body. unfold kernel_function in Found.
  destruct (table_lookup j kernel_functions) as [g|] eqn:Look; [|discriminate].
  destruct (at_heap_level g) eqn:Client; [discriminate|]. injection Found as ->.
  pose proof (lookup_in _ _ _ _ Look) as Listed.
  pose proof (proj1 (forallb_forall _ _) checked_bodies (j,f) Listed) as Test.
  cbn [snd] in Test. unfold body_ok in Test. rewrite Client, Body in Test.
  cbn [orb] in Test. apply andb_prop in Test as [C T]. apply negb_true_iff in C.
  assert (Inc : contained f s).
  { unfold contained, function_binders. rewrite Body. apply incl_appr, incl_appr, incl_appr, incl_refl. }
  intros kind env. apply (statements_scope j f Listed C s Inc T). intros. apply done_scope.
Qed.

Theorem captured_functions : functions_checked.
Proof. exact (from_bodies all_bodies). Qed.

Theorem captured_disciplines : use_sites -> disciplines.
Proof.
  intros Sites i G d Ow Fit Le. destruct (Sites i G d Ow Fit Le) as [L P].
  exact (conj (body_checked _ (libraries_checked _ (source_checked captured_functions _ L))) P).
Qed.

Theorem stays_at_sites : use_sites -> reserve_origin -> stays.
Proof. intro Sites. exact (stays_from_inputs (captured_disciplines Sites)). Qed.

Theorem after_statements : use_sites -> reserve_origin -> m7 host.
Proof. exact (after_expressions all_bodies). Qed.

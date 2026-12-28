(* Code that calls only some of the program's functions runs alike under two
   meanings of the callees that agree on those.

   NativeCxxProgramDepth.follows_run_function compares two runs of a function
   whose callees agree under every number. The proofs about the evaluation order
   (NativeKernelOrderedEntry, NativeKernelCombinedEntry) run the body of `check`
   with its calls of `check_under` and of `validate_proposition` replaced; the
   depth test and the guard, which call neither, run there as in the kernel
   (NativeKernelGuardEntry.ends_beside).
   `kept_stmt` and `kept_function` find, in the text of statements and of a
   function, that it names only numbers that are `known`; `execution_follows`
   and `kept_run_function` are the comparisons under that condition.
   The numbers that C++ writes without a name (operator(), operator*,
   operator->, operator bool and destructors) stand in the tables of the
   program, and `kept_tables` asks the same of them. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxOperands NativeCxxSemantics
  NativeCxxInduction NativeCxxDepth NativeCxxEquations NativeCxxProgramDepth.
Import ListNotations.
Local Open Scope exec_scope.

(* Code that throws no failure to get storage itself (NativeCxxProgramDepth.clean_expr)
   and calls only known functions. *)
Section Kept.
Variable known : positive -> bool.
Fixpoint kept_expr (e : expr) : bool :=
  match e with
  | EFunction i => known i
  | EMethod a _ _ i => kept_expr a && known i
  | EMember a _ | EArrow a _ | EUn _ a | ECast _ a | EExpand a => kept_expr a
  | EIndex a b | EBin _ a b | EAssign a b | EOpAssign _ a b => kept_expr a && kept_expr b
  | ECall f es => kept_expr f && forallb kept_expr es
  | EBraced _ es | EList es => forallb kept_expr es
  | ECond c a b => kept_expr c && kept_expr a && kept_expr b
  | ELambda _ _ _ b => kept_stmt b
  | _ => true
  end
with kept_stmt (s : stmt) : bool :=
  match s with
  | SSeq a b => kept_stmt a && kept_stmt b
  | SBlock a => kept_stmt a
  | SExpr e => kept_expr e
  | SDecl _ _ i => kept_init i
  | SBind _ _ e => kept_expr e
  | SReturn (Some e) => kept_expr e
  | SReturnList es => forallb kept_expr es
  | SIf _ f c a b => kept_stmt f && kept_condition c && kept_stmt a && kept_stmt b
  | SWhile c a => kept_condition c && kept_stmt a
  | SFor f c e a => kept_stmt f && kept_expr c && kept_expr e && kept_stmt a
  | SForRange _ _ e a => kept_expr e && kept_stmt a
  | SSwitch e gs => kept_expr e && forallb (fun g => kept_stmt (snd g)) gs
  | SThrow (Some (EBraced (TyName c _) [])) => negb (storage_failure (exception_named c))
  | STry a hs => kept_stmt a && forallb (fun h => kept_stmt (snd h)) hs
  | _ => true
  end
with kept_init (i : init) : bool :=
  match i with INone => true | IEq e => kept_expr e | IParen es | IBrace es => forallb kept_expr es end
with kept_condition (c : condition) : bool :=
  match c with CExpr e => kept_expr e | CDecl _ _ e => kept_expr e end.
Definition kept_default (o : option expr) : bool := match o with Some e => kept_expr e | None => true end.
Definition kept_function (N : names) (f : func) : bool :=
  match fn_body f with Some b => kept_stmt b | None => true end && forallb kept_default (fn_defaults f)
  && forallb (fun i => kept_init (snd i)) (fn_inits f)
  && forallb (fun x => kept_init (fld_init x)) (fields_of_class N (fn_class f)).
Definition kept_users (us : users) : bool := forallb (fun e => known (snd e)) us.
Definition kept_tables (T : tables) : bool :=
  kept_users (functors T) && kept_users (stars T) && kept_users (arrows T) && kept_users (casts T) && kept_users (destructors T).
Lemma kept_user : forall us, kept_users us = true -> forall c i, for_class c us = Some i -> known i = true.
Proof.
  intros us K c i. induction us as [|[d j] us IH]; cbn [for_class kept_users forallb snd] in *; [discriminate|].
  apply andb_prop in K as [K1 K2]. destruct (Pos.eqb c d); intros E; [injection E as <-; exact K1 | exact (IH K2 E)].
Qed.
End Kept.

Section Program.

Variable refuse : platform.
Variable allowed : exception_kind -> Prop.
Hypothesis refusal : forall op i ds e, serve refuse op i ds = Some e -> allowed e.
Hypothesis others : forall e, storage_failure e = false -> allowed e.
Variables near far : nat.
Hypothesis nearer : near <= far.
Variable N : names.
Variable global : string -> option value.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable T : tables.
Variables call call' : positive -> list rv -> exec rv.
Variable known : positive -> bool.
Hypothesis calls : forall i args, known i = true -> follows allowed near far (call i args) (call' i args).
Hypothesis tables_kept : kept_tables known T = true.

Local Abbreviation follows := (follows allowed near far).
Local Abbreviation same_names := (same_names allowed near far).
Local Abbreviation same_binding := (same_binding allowed near far).
Local Abbreviation same_operand := (same_operand allowed near far).
Local Abbreviation same_operands := (same_operands allowed near far).
Local Abbreviation continues := (continues allowed near far).

(* The calls C++ writes without a name. *)
Lemma table_kept : kept_users known (functors T) = true /\ kept_users known (stars T) = true /\ kept_users known (arrows T) = true
  /\ kept_users known (casts T) = true /\ kept_users known (destructors T) = true.
Proof. pose proof tables_kept as K. unfold kept_tables in K. repeat (apply andb_prop in K as [K ?]). tauto. Qed.
Lemma kept_call_member : forall c i o args, known i = true -> follows (call_member call c i o args) (call_member call' c i o args).
Proof. intros c i o args K. pose proof (fun a => calls i a K) as C. unfold call_member. follow. Qed.
Section Users.
Variable us : users.
Hypothesis users_kept : kept_users known us = true.
Lemma kept_truth : forall r, follows (truth call us r) (truth call' us r).
Proof.
  intros r. unfold truth. apply follows_chain; [follow|]. intros v. destruct v; try solve [follow].
  destruct (for_class c us) as [i|] eqn:E; [|follow]. apply follows_chain; [apply calls, (kept_user known us users_kept c i E) | follow].
Qed.
Lemma kept_dereference : forall r, follows (dereference call us r) (dereference call' us r).
Proof.
  intros r. unfold dereference. apply follows_chain; [follow|]. intros v. destruct v; try solve [follow].
  destruct (for_class c us) as [i|] eqn:E; [|follow]. apply calls, (kept_user known us users_kept c i E).
Qed.
Lemma kept_arrow : forall r, follows (arrow call us r) (arrow call' us r).
Proof.
  intros r. unfold arrow. apply follows_chain; [follow|]. intros v. destruct v; try solve [follow].
  destruct (for_class c us) as [i|] eqn:E; [|follow]. apply follows_chain; [apply calls, (kept_user known us users_kept c i E) | follow].
Qed.
Lemma kept_map_order : forall o, orders allowed near far (map_order call us o) (map_order call' us o).
Proof.
  intros o a b. unfold map_order. destruct o as [c|]; [|apply orders_natural].
  destruct (for_class c us) as [i|] eqn:E; [|follow]. apply follows_chain; [apply calls, (kept_user known us users_kept c i E) | follow].
Qed.
Lemma kept_with_order : forall A p (k k' : precedes -> exec A),
  (forall less less', orders allowed near far less less' -> follows (k less) (k' less')) ->
  follows (with_order call us p k) (with_order call' us p k').
Proof. intros A p k k' K. unfold with_order. apply follows_chain; [follow|]. intros m. apply K, kept_map_order. Qed.
Lemma kept_map_compare : forall c, orders_at allowed near far (map_compare call us c) (map_compare call' us c).
Proof.
  intros c a b. unfold map_compare.
  destruct (for_class c us) as [i|] eqn:E; [|follow]. apply follows_chain; [apply calls, (kept_user known us users_kept c i E) | follow].
Qed.
Lemma kept_index_any : forall r i, follows (index_any layout refuse call us r i) (index_any layout refuse call' us r i).
Proof.
  intros r i. unfold index_any.
  follow; first [apply kept_with_order; intros; auto with runs
    | eapply follows_compared_emplace; solve [apply kept_map_compare|eauto|follow]].
Qed.
Lemma kept_by_order : forall A p (k k' : precedes_at -> exec A) (m m' : precedes -> exec A),
  (forall less less', orders_at allowed near far less less' -> follows (k less) (k' less')) ->
  (forall less less', orders allowed near far less less' -> follows (m less) (m' less')) ->
  follows (by_order call us p k m) (by_order call' us p k' m').
Proof.
  intros A p k k' m m' K M. unfold by_order. apply follows_chain; [follow|]. intros x.
  destruct (fst (fst (fst x))); [apply K, kept_map_compare | apply M, kept_map_order].
Qed.
Lemma kept_compared_method : forall less less' m p args, orders_at allowed near far less less' ->
  follows (compared_method layout refuse less m p args) (compared_method layout refuse less' m p args).
Proof.
  intros less less' m p args O. unfold compared_method.
  destruct args as [|a [|b [|c [|d args]]]]; follow; eapply follows_compared_emplace; eauto; follow.
Qed.
Lemma kept_map_method : forall m r args, follows (map_method layout refuse call us m r args) (map_method layout refuse call' us m r args).
Proof.
  intros m r args. unfold map_method. apply follows_located. intros p. apply kept_by_order.
  - intros less less' O. apply kept_compared_method, O.
  - intros less less' O.
    destruct args as [|a [|b [|c [|d args]]]]; follow; apply (follows_map_emplace refuse allowed refusal others); auto; follow.
Qed.
Lemma kept_library_method : forall m r args, follows (library_method layout refuse call us m r args) (library_method layout refuse call' us m r args).
Proof.
  intros m r args. unfold library_method. destruct (member_of m _); [apply kept_map_method|].
  destruct (assoc m library_methods); [apply (follows_call_method refuse allowed refusal others) | apply follows_undefined].
Qed.
End Users.
Lemma kept_with_object : forall A t v (k k' : place -> exec A), (forall p, follows (k p) (k' p)) ->
  follows (with_object T call t v k) (with_object T call' t v k').
Proof.
  intros A t v k k' K. unfold with_object. apply follows_cell. intros p. destruct (destructor T t) as [i|] eqn:E; [|apply K].
  apply follows_destroying; [|apply K]. apply follows_chain; [|follow]. apply calls.
  unfold destructor in E. destruct t; try discriminate. exact (kept_user known _ (proj2 (proj2 (proj2 (proj2 table_kept)))) _ _ E).
Qed.
Lemma casts_kept : forall r, follows (truth call (casts T) r) (truth call' (casts T) r).
Proof. apply kept_truth, table_kept. Qed.
Lemma stars_kept : forall r, follows (dereference call (stars T) r) (dereference call' (stars T) r).
Proof. apply kept_dereference, table_kept. Qed.
Lemma arrows_kept : forall r, follows (arrow call (arrows T) r) (arrow call' (arrows T) r).
Proof. apply kept_arrow, table_kept. Qed.
Lemma index_kept : forall r i, follows (index_any layout refuse call (functors T) r i) (index_any layout refuse call' (functors T) r i).
Proof. apply kept_index_any, table_kept. Qed.
Lemma methods_kept : forall m r args, follows (library_method layout refuse call (functors T) m r args) (library_method layout refuse call' (functors T) m r args).
Proof. apply kept_library_method, table_kept. Qed.
Hint Resolve kept_call_member casts_kept stars_kept arrows_kept index_kept methods_kept : runs.

Local Abbreviation eval := (eval N global layout refuse T).
Local Abbreviation exec_stmt := (exec_stmt N global layout refuse T).
Local Abbreviation init_value := (init_value N global layout refuse T).
Local Abbreviation test := (test N global layout refuse T).
Local Abbreviation closure := (closure N global layout refuse T).
Local Abbreviation kept_expr := (kept_expr known).
Local Abbreviation kept_stmt := (kept_stmt known).
Local Abbreviation kept_init := (kept_init known).
Local Abbreviation kept_condition := (kept_condition known).

(* The induction over the syntax, as in NativeCxxProgramDepth. *)
Definition evaluates (e : expr) : Prop := kept_expr e = true -> forall sc env env', same_names env env' ->
  follows (eval call sc env e) (eval call' sc env' e).
Definition executes (s : stmt) : Prop := kept_stmt s = true -> forall sc kind current env env' k k',
  (forall x, current = Some x -> allowed x) -> same_names env env' -> continues k k' ->
  follows (exec_stmt call sc kind current env s k) (exec_stmt call' sc kind current env' s k').
Definition initializes (i : init) : Prop := kept_init i = true -> forall sc env env' t, same_names env env' ->
  follows (init_value call sc env t i) (init_value call' sc env' t i).
Definition tests (c : condition) : Prop := kept_condition c = true -> forall sc env env' k k', same_names env env' ->
  (forall env env' b, same_names env env' -> follows (k env b) (k' env' b)) ->
  follows (test call sc env c k) (test call' sc env' c k').
Definition body_of (e : expr) : Prop := match e with ELambda _ _ _ b => executes b | _ => True end.
Definition expression (e : expr) : Prop :=
  evaluates e /\ body_of e /\ match e with EMember a _ | EArrow a _ | EMethod a _ _ _ => evaluates a | ECall _ es => Forall evaluates es | _ => True end.
Definition initializer (i : init) : Prop :=
  initializes i /\ match i with IEq e => expression e | IParen es => Forall evaluates es | _ => True end.
Definition condition_ (c : condition) : Prop := tests c /\ match c with CExpr e => evaluates e | _ => True end.

Lemma all_evaluate : forall es sc env env', Forall evaluates es -> forallb kept_expr es = true -> same_names env env' ->
  Forall (fun e => follows (eval call sc env e) (eval call' sc env' e)) es.
Proof.
  intros es sc env env' F. induction F as [|e es He F IH]; intros C SE; [constructor|]. cbn [forallb] in C. apply andb_prop in C as [C1 C2].
  constructor; [apply He; assumption | apply IH; assumption].
Qed.
Lemma roles_follow : forall es sc env env', Forall evaluates es -> forallb kept_expr es = true -> same_names env env' ->
  same_operands (roles_in (drops_self env) (fun e => operand_of N global T sc env e (eval call sc env e)) es)
    (roles_in (drops_self env') (fun e => operand_of N global T sc env' e (eval call' sc env' e)) es).
Proof.
  intros es sc env env' F. induction F as [|e es He F IH]; intros C SE; [constructor|]. cbn [forallb] in C. apply andb_prop in C as [C1 C2].
  cbn [roles_in]. rewrite <- (same_drops allowed near far env env' e SE). destruct (drops_self env e); [apply IH; assumption|].
  constructor; [apply operand_follows; [exact SE | apply He; assumption] | apply IH; assumption].
Qed.
Lemma initial_roles_follow : forall es sc env env', Forall evaluates es -> forallb kept_expr es = true -> same_names env env' ->
  same_operands (initial_roles (fun e => operand_of N global T sc env e (eval call sc env e)) es)
    (initial_roles (fun e => operand_of N global T sc env' e (eval call' sc env' e)) es).
Proof.
  intros es sc env env' F. induction F as [|e es He F IH]; intros C SE; [constructor|]. cbn [forallb] in C. apply andb_prop in C as [C1 C2].
  cbn [initial_roles]. constructor; [apply operand_follows; [exact SE | apply He; assumption] | apply IH; assumption].
Qed.
Lemma all_expressions : forall es, Forall expression es -> Forall evaluates es.
Proof. intros es F. eapply Forall_impl; [|exact F]. intros e H. apply H. Qed.

Ltac by_rule := first [solve [eauto 2 with runs] | apply (follows_construct refuse allowed refusal others) | apply (follows_constructed refuse allowed refusal others)
  | apply (follows_library_function refuse allowed refusal others) | apply (follows_finish refuse allowed refusal others) | apply follows_returned | apply follows_field_access].

Lemma follows_closure : forall b sc kind ps args env env', executes b -> kept_stmt b = true -> same_names env env' ->
  follows (closure call sc kind ps b env args) (closure call' sc kind ps b env' args).
Proof.
  intros b sc kind ps args env env' B C SE. apply (follows_bind_params refuse allowed refusal others); [exact SE|]. intros e e' He.
  apply follows_chain; [|intros; apply follows_returned]. apply B; [exact C | discriminate | exact He |]. intros ? ? ?. apply follows_ret.
Qed.
Lemma follows_inner : forall sc kind current env env' s, executes s -> kept_stmt s = true -> (forall x, current = Some x -> allowed x) ->
  same_names env env' -> follows (exec_stmt call sc kind current env s (fun _ => ret CNext)) (exec_stmt call' sc kind current env' s (fun _ => ret CNext)).
Proof. intros sc kind current env env' s S C HO SE. apply S; [exact C | exact HO | exact SE | intros ? ? ?; apply follows_ret]. Qed.

Ltac split_kept :=
  repeat match goal with
  | H : _ && _ = true |- _ => let A := fresh "C" in let B := fresh "C" in apply andb_prop in H as [A B]
  end.
Ltac no_rule := try lazymatch goal with |- NativeCxxDepth.follows _ _ _ undefined undefined => apply follows_undefined end.
Ltac look_up H :=
  let A := fresh "A" in
  lazymatch type of H with NativeCxxProgramDepth.same_names _ _ _ ?env ?env' =>
    match goal with |- context [assoc ?x env] =>
      pose proof (same_assoc _ _ _ _ _ H x) as A;
      destruct (assoc x env) as [[]|]; destruct (assoc x env') as [[]|]; cbn [NativeCxxProgramDepth.same_binding] in A;
      try contradiction; try discriminate A; try (injection A as; subst)
    end
  end.
Ltac piece :=
  match goal with
  | IH : evaluates ?e |- NativeCxxDepth.follows _ _ _ (eval call ?sc ?env ?e) (eval call' ?sc ?env' ?e) => apply IH; assumption
  | IH : expression ?e |- NativeCxxDepth.follows _ _ _ (eval call ?sc ?env ?e) (eval call' ?sc ?env' ?e) => apply (proj1 IH); assumption
  | |- NativeCxxDepth.follows _ _ _ (closure call _ _ _ _ _ _) _ => apply follows_closure; assumption
  | |- NativeCxxDepth.follows _ _ _ (take_arm _ _ _ _) (take_arm _ _ _ _) => apply (follows_take_arm refuse allowed refusal others)
  | |- NativeCxxDepth.follows _ _ _ (then_ _ _) (then_ _ _) => apply follows_then
  | |- NativeCxxDepth.follows _ _ _ (repeat _ _ _) (repeat _ _ _) => apply (follows_repeat allowed near far nearer)
  end.
Ltac pieces := repeat (cbv beta iota zeta; first [assumption | by_rule | piece | follow_step]).
Ltac begin_expression :=
  let C := fresh "C" in let SE := fresh "SE" in intros C sc env env' SE; cbn [NativeKernelGuardCalls.kept_expr] in C; split_kept.
Ltac begin_statement :=
  let C := fresh "C" in let SE := fresh "SE" in let HO := fresh "HO" in let K := fresh "K" in
  intros C sc kind current env env' k k' HO SE K;
  cbn [NativeKernelGuardCalls.kept_stmt NativeKernelGuardCalls.kept_init NativeKernelGuardCalls.kept_expr NativeKernelGuardCalls.kept_condition] in C; split_kept.

Lemma visit_follows : forall es sc env env', Forall expression es -> forallb kept_expr es = true -> same_names env env' ->
  follows (visit_call N global layout refuse T call sc env es) (visit_call N global layout refuse T call' sc env' es).
Proof.
  intros es sc env env' He C SE. unfold visit_call. destruct es as [|a fs]; no_rule.
  apply Forall_cons_iff in He as [Ha He]. cbn [forallb] in C. split_kept. apply follows_chain; [apply Ha; assumption|]. intros x.
  apply follows_visit_instances. clear Ha C0. revert C1. induction He as [|f fs Hf He IH]; intros C; [constructor|].
  cbn [forallb] in C. split_kept. specialize (IH C1).
  destruct f as [| | | | | | | | | | | | | | | | | | | |cs ps r b| |]; cbn [instances]; (constructor; [|exact IH]); try (intros ?; apply follows_undefined).
  destruct Hf as [_ [Hb _]]. cbn [body_of] in Hb. cbn [NativeKernelGuardCalls.kept_expr] in C0. destruct (result_of N sc r) as [rk|]; intros p; [|apply follows_undefined].
  apply follows_closure; assumption.
Qed.
Lemma merge_follows : forall es sc env env', Forall expression es -> forallb kept_expr es = true -> same_names env env' ->
  follows (merge_call N global layout refuse T call sc env es) (merge_call N global layout refuse T call' sc env' es).
Proof.
  intros es sc env env' He C SE. unfold merge_call. destruct es as [|a [|b [|o [|[] [|e es]]]]]; no_rule.
  apply Forall_cons_iff in He as [Ha He]. apply Forall_cons_iff in He as [Hb He]. apply Forall_cons_iff in He as [Ho He].
  apply Forall_inv in He. destruct He as [_ [Hl _]]. cbn [body_of] in Hl. cbn [forallb NativeKernelGuardCalls.kept_expr] in C. split_kept.
  pieces. apply (follows_merge refuse allowed refusal others). intros p q. apply follows_chain; [apply follows_closure; assumption | auto with runs].
Qed.
Lemma call_follows : forall f es, expression f -> Forall expression es -> evaluates (ECall f es).
Proof.
  intros f es [Hf [_ Ff]] He. begin_expression.
  assert (Args : forall modes, forall k k' : list rv -> exec rv, (forall rs, follows (k rs) (k' rs)) ->
    follows (argument_units refuse layout modes (roles_in (drops_self env) (fun e => operand_of N global T sc env e (eval call sc env e)) es) k)
      (argument_units refuse layout modes (roles_in (drops_self env') (fun e => operand_of N global T sc env' e (eval call' sc env' e)) es) k')).
  { intros modes k k' K. apply follows_units; [exact refusal | exact others | exact (roles_follow es sc env env' (all_expressions _ He) C1 SE) | exact K]. }
  assert (Kept : filter (fun e => negb (drops_self env e)) es =
                 filter (fun e => negb (drops_self env' e)) es)
    by (apply filter_ext_in; intros e _; rewrite (same_drops allowed near far env env' e SE); reflexivity).
  destruct f as [| | | | | |x targs|o m|o m| | | | | | | | | | | | |i|o through c i]; try exact (follows_undefined _ _ _ _).
  - rewrite !eval_call. look_up SE; no_rule; [apply (Args None), A|].
    destruct (String.eqb x "std::visit"); [apply visit_follows; assumption|].
    destruct (String.eqb x "std::ranges::merge"); [apply merge_follows; assumption|].
    destruct (is_library x && negb (String.eqb x "std::string")).
    { apply follows_type_arguments; [exact SE|]. intros us. apply (Args None). intros rs. by_rule. }
    destruct (resolved N sc (TyName x targs)); no_rule. apply (Args None); intros rs; pieces.
  - rewrite !eval_method. cbn [NativeKernelGuardCalls.kept_expr] in C0. apply follows_chain; [apply Ff; assumption|]. intros r. apply (Args None). auto with runs.
  - rewrite !eval_arrow_method. cbn [NativeKernelGuardCalls.kept_expr] in C0. apply follows_chain; [apply Ff; assumption|].
    intros r. apply follows_chain; [auto with runs|]. intros q. apply (Args None). auto with runs.
  - rewrite !eval_function, <- Kept. cbn [NativeKernelGuardCalls.kept_expr] in C0. apply (Args (modes_for (param_kinds T) i (filter (fun e => negb (drops_self env e)) es))). intros rs. apply calls, C0.
  - rewrite !eval_member_function, <- Kept. cbn [NativeKernelGuardCalls.kept_expr] in C0. split_kept. apply follows_chain; [apply Ff; assumption|]. intros r.
    destruct through; [apply follows_chain; [auto with runs|]; intros q|]; apply (Args (modes_for (param_kinds T) i (filter (fun e => negb (drops_self env e)) es))); intros rs; apply kept_call_member; assumption.
Qed.

Lemma declaration_follows : forall t x i, initializer i -> executes (SDecl t x i).
Proof.
  intros t x i [Hi Ii]. begin_statement. rewrite !exec_declaration.
  assert (Plain : follows (plain_declaration N global layout refuse T call sc env k t x i) (plain_declaration N global layout refuse T call' sc env' k' t x i)).
  { unfold plain_declaration. destruct (is_reference t).
    - destruct i; no_rule. cbn [NativeKernelGuardCalls.kept_init] in C. apply follows_chain; [apply (proj1 Ii); assumption|].
      intros r. apply (follows_declare refuse allowed refusal others); assumption.
    - rewrite <- (same_local_type allowed near far N sc env env' t SE). destruct (local_type N sc env t) as [u|]; [|apply follows_undefined].
      apply follows_chain; [apply Hi; assumption|]. intros v. apply kept_with_object. intros p. apply K.
      rewrite (same_declared_type allowed near far N global T sc env env' u i SE). apply same_plain; [exact I | exact SE]. }
  destruct i as [|e|es|es]; [exact Plain | | exact Plain | exact Plain].
  destruct e as [| | | | | | | | | | | | | | | | | | | |cs ps r body| |]; try exact Plain. clear Plain. destruct Ii as [_ [Hb _]]. cbn [body_of] in Hb.
  cbn [NativeKernelGuardCalls.kept_init NativeKernelGuardCalls.kept_expr] in C.
  unfold lambda_declaration. destruct (result_of N sc r) as [rk|]; [|apply follows_undefined].
  assert (Run : forall ps e e', same_names e e' -> same_names ((x, BFun (closure call sc rk ps body e)) :: env) ((x, BFun (closure call' sc rk ps body e')) :: env')).
  { intros qs e e' He. apply same_cons; [|exact SE]. intros args. apply follows_closure; assumption. }
  destruct ps as [|[u y] qs]; [apply K, Run, SE|]. destruct (String.eqb y "self"); [|apply K, Run, SE].
  apply K, same_cons; [|exact SE]. intros args. apply (follows_recursive allowed near far nearer). intros self self' Sf bs.
  apply follows_closure; [assumption | assumption |]. apply same_cons; [exact Sf | exact SE].
Qed.

Lemma range_follows : forall t xs e a, expression e -> executes a -> executes (SForRange t xs e a).
Proof.
  intros t xs e a [He [_ Ie]] Ha. begin_statement. rewrite !exec_range. apply follows_then; [|apply K, SE].
  set (body := element_body N global layout refuse T call sc env kind current t xs a).
  set (body' := element_body N global layout refuse T call' sc env' kind current t xs a).
  assert (B : forall p, follows (body p) (body' p)).
  { assert (Ka : continues (fun env => exec_stmt call sc kind current env a (fun _ => ret CNext)) (fun env => exec_stmt call' sc kind current env a (fun _ => ret CNext)))
      by (intros ? ? ?; apply follows_inner; assumption).
    intros p. unfold body, body', element_body. destruct xs as [|x [|y xs]];
      [| apply (follows_declare refuse allowed refusal others); assumption |]; apply (follows_declare_names refuse allowed refusal others); assumption. }
  assert (O : forall r, follows (ps <- elements r ; for_each ps body) (ps <- elements r ; for_each ps body'))
    by (intros r; apply follows_chain; [auto with runs | intros ps; apply follows_for_each, B]).
  assert (Forwards : follows (forwards N global layout refuse T call sc env e body) (forwards N global layout refuse T call' sc env' e body')).
  { unfold forwards. cbv zeta. apply follows_chain; [apply He; assumption|]. intros [v|p|p]; [destruct v|..]; cbv beta iota;
      lazymatch goal with |- NativeCxxDepth.follows _ _ _ (with_cell _ _) _ => apply follows_cell; intros ? | _ => idtac end; apply O. }
  destruct e as [| | | | | | | | | |f es| | | | | | | | | | | |]; try exact Forwards. destruct f; try exact Forwards.
  destruct es as [|e [|e' es]]; try exact Forwards. cbn [on_reversed]. destruct (String.eqb _ "std::views::reverse"); [|exact Forwards].
  apply Forall_inv in Ie. cbn [NativeKernelGuardCalls.kept_expr forallb] in C0. split_kept.
  apply follows_chain; [apply Ie; assumption|]. intros r. apply follows_chain; [auto with runs|]. intros ps. apply follows_for_each, B.
Qed.
Lemma switch_follows : forall e gs, expression e -> Forall (fun g => executes (snd g)) gs -> executes (SSwitch e gs).
Proof.
  intros e gs [He _] Hg. begin_statement. rewrite !exec_switch.
  apply follows_chain; [apply He; assumption|]. intros r. apply follows_chain; [auto with runs|]. intros v.
  apply follows_then; [|apply K, SE]. apply follows_switch. clear C0. unfold same_groups.
  induction Hg as [|[ls a] gs Ha Hg IH]; [constructor|]. cbn [forallb snd switch_groups] in *. split_kept.
  constructor; [|apply IH; assumption]. split; [reflexivity|]. apply follows_inner; assumption.
Qed.
Lemma try_follows : forall a hs, executes a -> Forall (fun h => executes (snd h)) hs -> executes (STry a hs).
Proof.
  intros a hs Ha Hh. begin_statement. rewrite !exec_try. apply follows_then; [|apply K, SE].
  apply follows_catching; [apply follows_inner; assumption|]. intros ex Ok. clear C0.
  induction Hh as [|[t h] hs Hs Hh IH]; [exact I|]. cbn [forallb snd handler] in *. split_kept.
  destruct (catches t ex); [|apply IH; assumption]. apply follows_inner; try assumption. intros y E. injection E as <-. exact Ok.
Qed.
Lemma return_follows : forall o, held expression o -> executes (SReturn o).
Proof.
  intros [e|] H; begin_statement; [|apply follows_ret]. destruct H as [He _]. rewrite !exec_return.
  assert (Plain : follows (r <- eval call sc env e ; finish layout refuse kind r) (r <- eval call' sc env' e ; finish layout refuse kind r))
    by (apply follows_chain; [apply He; assumption | intros r; by_rule]).
  destruct e; try exact Plain. destruct kind; [|exact Plain]. look_up SE; try exact Plain.
  apply follows_chain; [auto with runs|]. intros v. apply follows_chain; [apply (follows_initialize refuse allowed refusal others) | follow].
Qed.
Lemma throw_follows : forall o, executes (SThrow o).
Proof.
  intros [e|]; begin_statement.
  - destruct e as [| | | | | | | | | | |c es| | | | | | | | | | |]; try exact (follows_undefined _ _ _ _).
    destruct c; try exact (follows_undefined _ _ _ _). destruct es; [|exact (follows_undefined _ _ _ _)].
    apply follows_raise, others. cbn [NativeKernelGuardCalls.kept_stmt] in C. apply negb_true_iff in C. exact C.
  - change (follows (match current with Some e => raise e | None => undefined end : exec control) (match current with Some e => raise e | None => undefined end : exec control)).
    destruct current; [apply follows_raise, HO; reflexivity | apply follows_undefined].
Qed.
Lemma using_follows : forall x t, executes (SUsing x t).
Proof.
  intros x t. begin_statement.
  change (follows
    (match declared_like t with Some y => match assoc y env with Some (BObj _ p) | Some (BRef _ p) => k ((x, BTypeOf p) :: env)%list | _ => undefined end
     | None => match resolved N sc t with Some u => k ((x, BType u) :: env)%list | None => undefined end end)
    (match declared_like t with Some y => match assoc y env' with Some (BObj _ p) | Some (BRef _ p) => k' ((x, BTypeOf p) :: env')%list | _ => undefined end
     | None => match resolved N sc t with Some u => k' ((x, BType u) :: env')%list | None => undefined end end)).
  destruct (declared_like t) as [y|]; [look_up SE; no_rule | destruct (resolved N sc t); no_rule]; apply K, same_plain; first [exact I | exact SE].
Qed.
Lemma conditional_follows : forall c a b, expression c -> expression a -> expression b -> evaluates (ECond c a b).
Proof.
  intros c a b [Hc _] [Ha _] [Hb _]. begin_expression. rewrite !eval_conditional. cbv zeta.
  rewrite <- !(same_arm_type allowed near far N global T _ _ sc env env' SE), <- !(same_static_category allowed near far N global T _ sc env env' SE). pieces.
Qed.

Ltac simple_form := split; [begin_expression | split; [exact I | exact I]].
Theorem kept_syntax : (forall e, expression e) /\ (forall s, executes s) /\ (forall i, initializer i) /\ (forall c, condition_ c).
Proof.
  apply syntax_induction.
  - intros z s. simple_form. apply follows_chain; [auto with runs | follow].
  - intros b. simple_form. apply follows_ret.
  - intros s. simple_form. apply follows_chain; [apply (follows_acquire refuse allowed refusal) | intros _; apply follows_ret].
  - intros z. simple_form. apply follows_ret.
  - simple_form. apply follows_ret.
  - simple_form. change (follows
      (match this_place env with Some p => ret (RVal (VPtr (Some p))) | None => undefined end : exec rv)
      (match this_place env' with Some p => ret (RVal (VPtr (Some p))) | None => undefined end : exec rv)).
    rewrite (same_this _ _ _ _ _ SE). follow.
  - intros x ts. simple_form. rewrite !eval_name. destruct (String.eqb x "std::is_same_v"); [|apply follows_variable; exact SE].
    destruct ts as [|[a [|u us]| | | | | | | | ] [|b [|c ts]]]; no_rule. look_up SE; no_rule. destruct (resolved N sc b); no_rule. follow.
  - intros a f [Ha _]. split; [begin_expression; rewrite !eval_member; pieces | split; [exact I | exact Ha]].
  - intros a f [Ha _]. split; [begin_expression; rewrite !eval_arrow; pieces | split; [exact I | exact Ha]].
  - intros a b Ha Hb. simple_form. rewrite !eval_index. pieces.
  - intros f es Hf He. split; [exact (call_follows f es Hf He) | split; [exact I | exact (all_expressions es He)]].
  - intros t es He. simple_form. rewrite !eval_braced. destruct (resolved N sc t); [|apply follows_undefined].
    apply follows_operands; [exact (roles_follow es sc env env' (all_expressions _ He) C SE) | intros rs; pieces].
  - intros es He. simple_form. rewrite !eval_list. apply follows_chain; [|follow].
    apply (follows_argument_list refuse allowed refusal others). exact (all_evaluate _ sc env env' (all_expressions _ He) C SE).
  - intros o a Ha. simple_form. rewrite !eval_unary. pieces.
  - intros o a b Ha Hb. simple_form. rewrite !eval_binary. cbv zeta.
    assert (S : same_operands [operand_of N global T sc env a (eval call sc env a); operand_of N global T sc env b (eval call sc env b)]
                  [operand_of N global T sc env' a (eval call' sc env' a); operand_of N global T sc env' b (eval call' sc env' b)]).
    { constructor; [apply operand_follows; [exact SE | apply (proj1 Ha); assumption]|].
      constructor; [apply operand_follows; [exact SE | apply (proj1 Hb); assumption] | constructor]. }
    rewrite <- (same_interfere _ _ _ _ _ S), <- (same_operator_mode _ _ _ _ _ _ a b SE).
    destruct o; cbv iota; try (destruct (interfere _); [apply follows_operands; [exact (same_operator _ _ _ _ _ _ S) | intros [|r [|q [|r' rs]]]]|]); pieces.
  - intros a b Ha Hb. simple_form. rewrite !eval_assign. pieces.
  - intros o a b Ha Hb. simple_form. rewrite !eval_compound. pieces.
  - intros c a b Hc Ha Hb. split; [exact (conditional_follows c a b Hc Ha Hb) | split; exact I].
  - intros t a Ha. simple_form. rewrite !eval_cast. pieces.
  - intros a Ha. simple_form. apply follows_undefined.
  - intros cs ps r b Hb. split; [begin_expression; apply follows_undefined | split; [exact Hb | exact I]].
  - intros i. simple_form. apply follows_undefined.
  - intros a t c i [Ha _]. split; [begin_expression; apply follows_undefined | split; [exact I | exact Ha]].
  - begin_statement. apply K, SE.
  - intros a b Ha Hb. begin_statement. apply Ha; [assumption | assumption | assumption |]. intros e e' He. apply Hb; assumption.
  - intros a Ha. begin_statement. apply follows_then; [apply follows_inner; assumption | apply K, SE].
  - intros e He. begin_statement. apply follows_chain; [apply He; assumption | intros _; apply K, SE].
  - exact declaration_follows.
  - intros t xs e He. begin_statement. apply follows_chain; [apply He; assumption | intros r; apply (follows_declare_names refuse allowed refusal others); assumption].
  - exact using_follows.
  - begin_statement. apply K, SE.
  - exact return_follows.
  - intros es He. begin_statement. rewrite !exec_return_list. destruct kind; [|apply follows_undefined].
    apply follows_chain; [|intros vs; apply follows_chain; [apply (follows_initialize refuse allowed refusal others) | follow]].
    apply (follows_argument_list refuse allowed refusal others). exact (all_evaluate _ sc env env' (all_expressions _ He) C SE).
  - intros b f c s s' Hf [Hc _] Hs Hs'. begin_statement. rewrite !exec_if. apply follows_then; [|apply K, SE].
    apply Hf; [assumption | assumption | assumption |]. intros e e' He. apply Hc; [assumption | exact He |].
    intros i i' [] Hi; apply follows_inner; assumption.
  - intros [e|t x e] s [Hc Ic] Hs; begin_statement.
    + rewrite !exec_while. apply follows_then; [|apply K, SE]. apply (follows_repeat allowed near far nearer);
        [apply follows_chain; [apply Ic; assumption | auto with runs] | apply follows_inner; assumption | apply follows_ret].
    + rewrite !exec_while_declaring. apply follows_then; [|apply K, SE]. apply (follows_repeat allowed near far nearer); [apply follows_ret | | apply follows_ret].
      apply Hc; [assumption | exact SE |]. intros i i' [] Hi; [apply follows_inner; assumption | apply follows_ret].
  - intros f c e s Hf [Hc _] [He _] Hs. begin_statement. rewrite !exec_for. apply follows_then; [|apply K, SE].
    apply Hf; [assumption | assumption | assumption |]. intros i i' Hi. apply (follows_repeat allowed near far nearer).
    + apply follows_chain; [apply Hc; assumption | auto with runs].
    + apply follows_inner; assumption.
    + apply follows_chain; [apply He; assumption | intros _; apply follows_ret].
  - exact range_follows.
  - exact switch_follows.
  - begin_statement. apply follows_ret.
  - begin_statement. apply follows_ret.
  - intros o _. exact (throw_follows o).
  - exact try_follows.
  - split; [|exact I]. intros C sc env env' t SE.
    change (follows
      (if aggregate T t 0 then of_option (fresh layout 8 t) else undefined) (if aggregate T t 0 then of_option (fresh layout 8 t) else undefined)).
    destruct (aggregate T t 0); follow.
  - intros e He. split; [|exact He]. intros C sc env env' t SE. apply follows_chain; [apply He; assumption | intros r; apply (follows_into refuse allowed refusal others)].
  - intros es He. split; [|exact (all_expressions es He)]. intros C sc env env' t SE.
    apply (follows_operands refuse allowed near far value); [exact (initial_roles_follow es sc env env' (all_expressions _ He) C SE) | intros rs; by_rule].
  - intros es He. split; [|exact I]. intros C sc env env' t SE.
    apply (follows_operands refuse allowed near far value); [exact (initial_roles_follow es sc env env' (all_expressions _ He) C SE) | intros rs; by_rule].
  - intros e [He _]. split; [|exact He]. intros C sc env env' k k' SE K.
    apply follows_chain; [apply He; assumption|]. intros r. apply follows_chain; [auto with runs | intros b; apply K, SE].
  - intros t x e [He _]. split; [|exact I]. intros C sc env env' k k' SE K.
    rewrite !test_declaration. apply follows_chain; [apply He; assumption|]. intros r. apply (follows_declare refuse allowed refusal others); [exact SE|]. intros i i' Hi.
    pose proof Hi as Hj. destruct Hj as [|[y b] [y' b'] i i' [E B] Hj]; [apply follows_undefined|]. cbn [fst snd] in E, B. subst y'.
    destruct b, b'; cbn [NativeCxxProgramDepth.same_binding] in B; try contradiction; try discriminate B; try apply follows_undefined;
      injection B as; subst; (apply follows_chain; [auto with runs | intros b; apply K, Hi]).
Qed.

(* Whole functions. *)
Lemma evaluation_follows : forall e sc env env', kept_expr e = true -> same_names env env' -> follows (eval call sc env e) (eval call' sc env' e).
Proof. intros e sc env env' C SE. exact (proj1 (proj1 kept_syntax e) C sc env env' SE). Qed.
Lemma initialization_follows : forall i sc env env' t, kept_init i = true -> same_names env env' ->
  follows (init_value call sc env t i) (init_value call' sc env' t i).
Proof. intros i sc env env' t C SE. exact (proj1 (proj1 (proj2 (proj2 kept_syntax)) i) C sc env env' t SE). Qed.
Lemma execution_follows : forall s sc kind env env', kept_stmt s = true -> same_names env env' ->
  follows (exec_stmt call sc kind None env s (fun _ => ret CNext)) (exec_stmt call' sc kind None env' s (fun _ => ret CNext)).
Proof. intros s sc kind env env' C SE. apply follows_inner; [apply (proj1 (proj2 kept_syntax)) | exact C | discriminate | exact SE]. Qed.

Local Abbreviation complete := (complete N global layout refuse T).
Local Abbreviation init_members := (init_members N global layout refuse T).
Lemma follows_complete : forall A sc f args (k k' : list rv -> exec A), forallb (kept_default known) (fn_defaults f) = true ->
  (forall rs, follows (k rs) (k' rs)) -> follows (complete call sc f args k) (complete call' sc f args k').
Proof.
  intros A sc f args k k' C. unfold NativeCxxSemantics.complete. revert args k k'. induction (fn_defaults f) as [|d ds IH]; intros [|a args] k k' K.
  - apply K.
  - apply follows_undefined.
  - cbn [forallb] in C. apply andb_prop in C as [C1 C2]. destruct d as [e|]; [|apply follows_undefined].
    apply follows_chain; [apply evaluation_follows; [exact C1 | constructor]|]. intros r. apply (IH C2 [] (fun rs => k (r :: rs)) (fun rs => k' (r :: rs))). intros rs. apply K.
  - cbn [forallb] in C. apply andb_prop in C as [C1 C2]. destruct d; apply (IH C2 args (fun rs => k (a :: rs)) (fun rs => k' (a :: rs))); intros rs; apply K.
Qed.
Lemma kept_member : forall inits x i, forallb (fun i => kept_init (snd i)) inits = true -> assoc x inits = Some i -> kept_init i = true.
Proof.
  intros inits x i C. induction inits as [|[y j] inits IH]; cbn [assoc forallb snd] in *; [discriminate|]. apply andb_prop in C as [C1 C2].
  destruct (String.eqb _ _); intros E; [injection E as <-; exact C1 | exact (IH C2 E)].
Qed.
Lemma follows_init_members : forall sc env env' this inits fields, same_names env env' ->
  forallb (fun i => kept_init (snd i)) inits = true -> forallb (fun x => kept_init (fld_init x)) fields = true ->
  follows (init_members call sc env this inits fields) (init_members call' sc env' this inits fields).
Proof.
  intros sc env env' this inits fields SE Ci. induction fields as [|f fields IH]; intros Cf; cbn [NativeCxxSemantics.init_members]; [apply follows_ret|].
  cbn [forallb] in Cf. apply andb_prop in Cf as [C1 C2].
  destruct (intern N (fld_name f)); [|apply follows_undefined]. destruct (resolved N sc (fld_type f)); [|apply follows_undefined].
  apply follows_chain; [|intros v; apply follows_chain; [auto with runs | intros _; exact (IH C2)]].
  destruct (assoc (fld_name f) inits) as [i|] eqn:A; [|apply initialization_follows; [exact C1 | constructor]].
  pose proof (kept_member _ _ _ Ci A) as C. destruct (is_reference (fld_type f)); [|apply initialization_follows; [exact C | exact SE]].
  destruct i as [| |es|]; try apply follows_undefined. destruct es as [|e [|e' es]]; try apply follows_undefined.
  cbn [NativeKernelGuardCalls.kept_init forallb] in C. apply andb_prop in C as [C _]. apply follows_chain; [apply evaluation_follows; assumption | follow].
Qed.

Theorem kept_run_function : forall f args, kept_function known N f = true ->
  follows (run_function N global layout refuse T call f args) (run_function N global layout refuse T call' f args).
Proof.
  intros f args C. unfold kept_function in C. split_kept. unfold run_function. cbv zeta.
  destruct (fn_body f) as [body|].
  2: { destruct (fn_noexcept f); try apply follows_quiet;
       repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; follow. }
  destruct (kind_of N (scope_of f) (fn_return f)) as [kind|]; [|apply follows_undefined].
  assert (Run : forall env args, same_names env env -> follows
    (complete call (scope_of f) f args (fun args => bind_params N layout refuse (scope_of f) (fn_params f) args env (fun env =>
       c <- exec_stmt call (scope_of f) kind None env body (fun _ => ret CNext) ; returned kind c)))
    (complete call' (scope_of f) f args (fun args => bind_params N layout refuse (scope_of f) (fn_params f) args env (fun env =>
       c <- exec_stmt call' (scope_of f) kind None env body (fun _ => ret CNext) ; returned kind c)))).
  { intros env bs SE. apply follows_complete; [assumption|]. intros rs. apply (follows_bind_params refuse allowed refusal others); [exact SE|]. intros e e' He.
    apply follows_chain; [apply execution_follows; assumption | intros c; apply follows_returned]. }
  assert (This : forall p, same_names [("this"%string, BRef RAny p)] [("this"%string, BRef RAny p)]) by (intros p; apply same_plain; [exact I | constructor]).
  assert (All : forall m m' : exec rv, follows m m' -> follows (if fn_noexcept f then quiet m else m) (if fn_noexcept f then quiet m' else m'))
    by (intros m m' M; destruct (fn_noexcept f); [apply follows_quiet, M | exact M]).
  apply All. destruct (_ || _); [apply Run; constructor|]. destruct (String.eqb (fn_name f) _).
  - destruct (intern N (fn_class f)); [|apply follows_undefined]. apply follows_complete; [assumption|]. intros rs. apply follows_cell. intros this.
    apply (follows_bind_params refuse allowed refusal others); [apply This|]. intros e e' He. apply follows_chain; [apply follows_init_members; assumption|]. intros _.
    apply follows_chain; [apply execution_follows; assumption|]. intros c. apply follows_chain; [apply follows_returned | follow].
  - destruct args as [|this args]; [apply follows_undefined|]. apply follows_located. intros p. apply Run, This.
Qed.
End Program.

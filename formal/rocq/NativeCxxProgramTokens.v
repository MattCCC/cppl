(* Every function of a program keeps the revision tokens of the store below
   the counter: an induction over the syntax, on top of the machine layer of
   NativeCxxTokens, given that the functions it calls do the same. *)

From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxSemantics NativeCxxInduction NativeCxxEquations NativeCxxLogic.
From CppL Require Import NativeCxxTokens.
Import ListNotations.
Local Open Scope exec_scope.

Section ImportedTokens.
Context {basis : token_basis}.

(* Names: a lambda a name stands for keeps tokens on every argument list. *)
Definition binding_ok (b : binding) : Prop :=
  match b with BFun g => forall n args, rvs_under n args -> keeps_from n rv_under (g args) | _ => True end.
Definition env_ok (env : environment) : Prop := Forall (fun x => binding_ok (snd x)) env.

Lemma env_nil : env_ok [].
Proof. constructor. Qed.
Lemma env_cons : forall x b env, binding_ok b -> env_ok env -> env_ok ((x, b) :: env).
Proof. intros. constructor; assumption. Qed.
Lemma assoc_ok : forall env x b, env_ok env -> assoc x env = Some b -> binding_ok b.
Proof.
  intros env x b H. induction H as [|[y c] env Hc H IH]; cbn [assoc] in *; [discriminate|].
  destruct (String.eqb x y); [intros E; injection E as <-; exact Hc | exact IH].
Qed.
Ltac env_tac := repeat first [assumption | apply env_cons | apply env_nil | exact I].

Lemma field_get_under : forall n f c fs v, field_get f fs = Some v -> value_under n (VObj c fs) -> value_under n v.
Proof.
  intros n f c fs v E H. apply under_obj in H. apply field_get_in in E.
  exact (proj1 (Forall_forall _ _) H _ E).
Qed.
Lemma first_some_forall : forall A B (f : A -> option B) (Q : B -> Prop) l b, (forall a b, f a = Some b -> Q b) ->
  first_some f l = Some b -> Q b.
Proof.
  intros A B f Q l b H. induction l as [|a l IH]; cbn [first_some]; [discriminate|].
  destruct (f a) eqn:E; [intros G; injection G as <-; exact (H _ _ E) | exact IH].
Qed.
Lemma scoped_free : forall (f : string -> option value) sc x v, (forall y w, f y = Some w -> value_under 0 w) ->
  scoped_lookup f sc x = Some v -> value_under 0 v.
Proof. intros f sc x v H. unfold scoped_lookup. apply first_some_forall. intros a b. apply H. Qed.

(* A lambda that is passed to itself keeps tokens when its body does, for
   every self that does. *)
Lemma keeps_unrolled : forall body, (forall self, binding_ok (BFun self) -> binding_ok (BFun (body self))) ->
  forall m, binding_ok (BFun (unrolled m body)).
Proof.
  intros body B m. induction m as [|m IH]; cbn [unrolled].
  - intros n args _. apply keeps_diverge.
  - apply B, IH.
Qed.
Lemma keeps_recursive : forall body, (forall self, binding_ok (BFun self) -> binding_ok (BFun (body self))) ->
  binding_ok (BFun (recursive body)).
Proof.
  intros body B n args H d s o L S E. unfold recursive in E. exact (keeps_unrolled body B d n args H d s o L S E).
Qed.

Lemma keeps_argument_list : forall refuse (ev : expr -> exec rv) es n, Forall (fun e => keeps_always rv_under (ev e)) es ->
  keeps_from n values_under (argument_list refuse ev es).
Proof.
  intros refuse ev es n F. revert n. induction F as [|e es He F IH]; intros n; cbn [argument_list]; [keep|].
  apply (keeps_chain _ _ n rv_under); [apply He|]. intros n1 r L1 R. keep. all: apply IH.
Qed.

(* A literal holds no token. *)
Lemma literal_free : forall z s v, literal_value z s = Some v -> value_under 0 v.
Proof.
  intros z s v E. unfold literal_value in E.
  destruct s; repeat match type of E with context [if ?b then _ else _] => destruct b end;
    first [discriminate E | injection E as <-; apply under_free; intros; reflexivity].
Qed.

Lemma unit_keeps : forall E layout, layout_free layout -> forall m u, operand_keeps u ->
  operand_keeps (value_unit E layout u m).
Proof.
  intros E layout F m u [A S]. rewrite unit_shape. split; [|exact S]. intros n. cbn [value_unit act].
  apply (keeps_chain _ _ n rv_under); [apply A|].
  intros n' r _ R. destruct (pending_view m r); [apply keeps_ret; [exact mono_rv|exact R]|].
  destruct m; cbn [NativeCxxUnits.settle]; [apply keeps_ret; [exact mono_rv|exact R]|].
  apply (keeps_chain _ _ n' value_under); [apply keeps_into; assumption|].
  intros n'' v _ V. apply keeps_ret; [exact mono_rv | exact V].
Qed.
Lemma prepared_keeps : forall E layout, layout_free layout -> forall ms us, Forall operand_keeps us ->
  Forall operand_keeps (prepared (value_unit E layout) ms us).
Proof.
  intros E layout F ms us H. revert ms.
  induction H as [|u us U H IH]; intros [|m ms]; cbn [prepared]; constructor;
    first [exact U | exact H | apply IH | apply unit_keeps; assumption].
Qed.
Lemma keeps_units : forall A E layout modes us n (P : nat -> A -> Prop) k, layout_free layout ->
  Forall operand_keeps us -> keeps_after n rvs_under P k ->
  keeps_from n P (argument_units E layout modes us k).
Proof.
  intros A E layout [ms|] us n P k F H K; [rewrite !argument_units_order; cbv zeta | cbn [argument_units]; apply keeps_operands; assumption].
  pose proof (prepared_keeps E layout F ms us H) as Z.
  destruct (interfere _); [|apply keeps_in_turn; assumption].
  intros d s o L S R. destruct (later_tick s S) as (St & Lt & Ft).
  apply (kept_later _ _ s (State (memory s) (Datatypes.S (next s)))); [split; [exact St | split; assumption]|].
  refine (keeps_any_order A _ _ n P _ Z _ d _ o _ St R); [|cbn [next];lia].
  intros n' rs T Rs. apply keeps_spread; [|exact Rs].
  exact (keeps_after_weaken _ _ _ _ _ _ _ T K).
Qed.

Section Program.
Variable refuse : platform.
Variable N : names.
Variable global : string -> option value.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable T : tables.
Variable call : positive -> list rv -> exec rv.
Hypothesis calls : forall i n args, rvs_under n args -> keeps_from n rv_under (call i args).
Hypothesis free : layout_free layout.
Hypothesis globals : forall x v, global x = Some v -> value_under 0 v.
Hypothesis enumerators : forall x v, look (nm_enumerators N) x = Some v -> value_under 0 v.

Lemma enumerator_free : forall sc x v, enumerator N sc x = Some v -> value_under 0 v.
Proof. intros sc x v. unfold enumerator. apply scoped_free, enumerators. Qed.
Lemma global_free : forall sc x v, scoped_lookup global sc x = Some v -> value_under 0 v.
Proof. intros sc x v. apply scoped_free, globals. Qed.

Ltac extra :=
  match goal with
  | E : field_get _ _ = Some ?v |- value_under _ ?v => eapply field_get_under; [exact E | eassumption]
  | E : enumerator _ _ _ = Some ?v |- value_under _ ?v => apply under_zero; exact (enumerator_free _ _ _ E)
  | E : scoped_lookup global _ _ = Some ?v |- value_under _ ?v => apply under_zero; exact (global_free _ _ _ E)
  | E : literal_value _ _ = Some ?v |- value_under _ ?v => apply under_zero; exact (literal_free _ _ _ E)
  | |- rv_under _ (match ?r with _ => _ end) => destruct r; first [exact I | assumption]
  | |- env_ok _ => env_tac
  | |- binding_ok (BObj _ _) => exact I
  | |- binding_ok (BRef _ _) => exact I
  | |- binding_ok (BType _) => exact I
  | |- binding_ok (BTypeOf _) => exact I
  | E : nth_error ?fs _ = Some ?f, F : Forall _ ?fs |- keeps_from _ _ (?f _) => apply (nth_error_forall _ _ _ _ _ E F)
  | H : forall n, _ -> keeps_from n _ ?m |- keeps_from _ _ ?m => apply H; under_tac
  | H : forall n, keeps_from n _ ?m |- keeps_from _ _ ?m => apply H
  | |- keeps_from _ _ (call _ _) => apply calls; under_tac
  end.
Ltac keep2 := keep; repeat (first [extra | progress keep]).

Lemma keeps_call_member : forall n c i o args, rv_under n o -> rvs_under n args -> keeps_from n rv_under (call_member call c i o args).
Proof. intros n c i o args H Hs. unfold call_member. keep2. Qed.
Lemma keeps_truth : forall n us r, rv_under n r -> keeps_from n anything (truth call us r).
Proof. intros n us r H. unfold truth. keep2. Qed.
Lemma keeps_dereference : forall n us r, rv_under n r -> keeps_from n rv_under (dereference call us r).
Proof. intros n us r H. unfold dereference. keep2. Qed.
Lemma keeps_arrow : forall n us r, rv_under n r -> keeps_from n rv_under (arrow call us r).
Proof. intros n us r H. unfold arrow. keep2. Qed.
Lemma keeps_field_access : forall n b f r, rv_under n r -> keeps_from n rv_under (field_access b f r).
Proof.
  intros n b f r H. unfold field_access. destruct r as [v|p|p]; [|keep2|keep2].
  destruct v; try apply keeps_undefined.
  match goal with |- context [field_get f ?fs] => destruct (field_get f fs) as [w|] eqn:E end; [|apply keeps_undefined].
  pose proof (field_get_under n f _ _ w E H) as W. destruct w; keep2.
Qed.
Lemma map_order_keeps : forall us o, order_keeps (map_order call us o).
Proof. intros us [c|]; [|exact natural_keeps]. intros n a b A B. unfold map_order. keep2. Qed.
Lemma keeps_with_order : forall A n us p (P : nat -> A -> Prop) k, (forall less, order_keeps less -> keeps_from n P (k less)) ->
  keeps_from n P (with_order call us p k).
Proof.
  intros A n us p P k K. unfold with_order. apply (keeps_chain _ _ n map_under); [apply keeps_as_map|].
  intros n' m L _. apply (keeps_weaken _ n); [exact L | apply K, map_order_keeps].
Qed.

Lemma map_compare_keeps : forall us c, order_keeps_at (map_compare call us c).
Proof. intros us c n a b A B. unfold map_compare. keep2. Qed.
Lemma keeps_by_order : forall A n us p (P : nat -> A -> Prop) k m, (forall less, order_keeps_at less -> keeps_from n P (k less)) ->
  (forall less, order_keeps less -> keeps_from n P (m less)) -> keeps_from n P (by_order call us p k m).
Proof.
  intros A n us p P k m K M. unfold by_order. apply (keeps_chain _ _ n map_under); [apply keeps_as_map|].
  intros n' x L _. apply (keeps_weaken _ n); [exact L|].
  destruct (fst (fst (fst x))); [apply K, map_compare_keeps | apply M, map_order_keeps].
Qed.

Ltac apply_any ::= first [apply keeps_copy | apply keeps_obtain | apply keeps_read | apply keeps_located | apply keeps_spanned
  | apply keeps_initialize | apply keeps_into | apply keeps_reference | apply keeps_store_converted | apply keeps_assign_from
  | apply keeps_compound | apply keeps_pointee | apply keeps_subscript | apply keeps_holds | apply keeps_get_if
  | apply keeps_get_alternative | apply keeps_visit | apply keeps_position | apply keeps_map_emplace | apply keeps_map_subscript
  | apply keeps_map_find | apply keeps_map_erase | apply keeps_compared_find | apply keeps_compared_emplace
  | apply keeps_append | apply keeps_call_method | apply keeps_make_unique
  | apply keeps_merged | apply keeps_push_all | apply keeps_merge
  | apply keeps_call_member | apply keeps_truth | apply keeps_dereference | apply keeps_arrow | apply keeps_field_access
  | apply keeps_with_order].

Lemma keeps_index_any : forall n us r i, rv_under n r -> rv_under n i -> keeps_from n rv_under (index_any layout refuse call us r i).
Proof. intros n us r i H J. unfold index_any. keep2; apply map_compare_keeps. Qed.
Lemma keeps_compared_method : forall n less m p args, order_keeps_at less -> rvs_under n args ->
  keeps_from n rv_under (compared_method layout refuse less m p args).
Proof.
  intros n less m p args O Hs. unfold compared_method. destruct args as [|a [|b [|c [|d args]]]]; keep2.
  all: exact natural_keeps.
Qed.
Lemma keeps_map_method : forall n us m r args, rv_under n r -> rvs_under n args ->
  keeps_from n rv_under (map_method layout refuse call us m r args).
Proof.
  intros n us m r args H Hs. unfold map_method. apply keeps_located; [exact H|]. intros p. apply keeps_by_order.
  - intros less O. apply keeps_compared_method; assumption.
  - intros less O. destruct args as [|a [|b [|c [|d args]]]]; keep2.
Qed.
Lemma keeps_library_method : forall n us m r args, rv_under n r -> rvs_under n args ->
  keeps_from n rv_under (library_method layout refuse call us m r args).
Proof.
  intros n us m r args H Hs. unfold library_method. destruct (member_of _ _); [apply keeps_map_method; assumption|].
  destruct (assoc m library_methods); [apply keeps_call_method; assumption | apply keeps_undefined].
Qed.
Lemma keeps_visit_instances : forall n fs r, Forall (fun f => forall n p, keeps_from n rv_under (f p)) fs -> rv_under n r ->
  keeps_from n rv_under (visit_instances fs r).
Proof. intros n fs r F H. unfold visit_instances. keep2. Qed.
Lemma obtained_keeps : forall args n, rvs_under n args ->
  keeps_from n values_under ((fix go rs := match rs with
    | [] => ret []
    | r :: rs => v <- obtain refuse r ; vs <- go rs ; ret (v :: vs)%list end) args).
Proof. intros args. induction args as [|r args IH]; intros n H; keep2. Qed.
Lemma keeps_construct : forall n t b args, rvs_under n args -> keeps_from n value_under (construct layout refuse t b args).
Proof.
  intros n t b args H. unfold construct. destruct args as [|x [|y args]]; [keep2 | keep2 |].
  refine (keeps_chain _ _ n values_under _ _ _ (obtained_keeps (x :: y :: args) n H) _). keep2.
Qed.
Lemma keeps_constructed : forall n t b args, rvs_under n args -> keeps_from n value_under (constructed layout refuse T t b args).
Proof. intros n t b args H. unfold constructed. destruct (aggregate T t _); [apply keeps_construct, H | apply keeps_undefined]. Qed.
Lemma keeps_library_function : forall n f ts args, rvs_under n args -> keeps_from n rv_under (library_function layout refuse f ts args).
Proof. intros n f ts args H. unfold library_function. destruct args as [|a [|b [|c [|d args]]]]; keep2. Qed.
Lemma keeps_finish : forall n kind r, rv_under n r -> keeps_from n control_under (finish layout refuse kind r).
Proof. intros n kind r H. unfold finish. keep2. Qed.
Lemma keeps_returned : forall n kind c, control_under n c -> keeps_from n rv_under (returned kind c).
Proof. intros n kind c H. unfold returned. destruct c, kind; keep2. Qed.
(* The value an arm of a conditional is converted to already. *)
Definition rule_free (rule : arm_rule) : Prop := match rule with ArmValue v => value_under 0 v | _ => True end.
Lemma arm_rule_free : forall e mine other, rule_free (arm_rule_of e mine other).
Proof.
  intros e mine other. unfold arm_rule_of.
  repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; cbn [rule_free];
    first [exact I | apply under_free; intros; reflexivity].
Qed.
Lemma keeps_take_arm : forall n rule copy m, rule_free rule -> keeps_from n rv_under m ->
  keeps_from n rv_under (take_arm refuse rule copy m).
Proof. intros n rule copy m R M. unfold take_arm. destruct rule; cbn [rule_free] in R; keep2. Qed.

(* ------------------------------------------------------------------------ *)
(* Names.                                                                    *)

(* A continuation that keeps tokens on every environment of keepers. *)
Definition env_keeps {A} (n : nat) (P : nat -> A -> Prop) (k : environment -> exec A) : Prop :=
  forall env, env_ok env -> keeps_from n P (k env).
Lemma env_keeps_weaken : forall A n n' (P : nat -> A -> Prop) k, n <= n' -> env_keeps n P k -> env_keeps n' P k.
Proof. intros A n n' P k L K env E. exact (keeps_weaken _ _ _ _ _ L (K env E)). Qed.
Lemma ret_next : forall n, env_keeps n control_under (fun _ => ret CNext).
Proof. intros n env _. apply keeps_ret; [exact mono_control | exact I]. Qed.

Lemma keeps_declare : forall A n (P : nat -> A -> Prop) sc t x r env k, rv_under n r -> env_ok env -> env_keeps n P k ->
  keeps_from n P (declare N layout refuse sc t x r env k).
Proof.
  intros A n P sc t x r env k R E K. unfold declare. destruct (resolved N sc t) as [u|]; [|apply keeps_undefined].
  destruct (is_reference t).
  - apply keeps_reference; [exact free | exact R |]. intros p. apply K. apply env_cons; [exact I | exact E].
  - cbv zeta.
    assert (B : forall n' r', n <= n' -> rv_under n' r' ->
      keeps_from n' P (v <- into refuse layout u r' ; with_cell v (fun p => k ((x, BObj u p) :: env)%list))).
    { intros n' r' L R'. apply (keeps_chain _ _ n' value_under); [apply keeps_into; [exact free | exact R'] |].
      intros n'' v L' V. apply keeps_cell; [exact V|]. intros p. apply (keeps_weaken _ n); [lia|].
      apply K. apply env_cons; [exact I | exact E]. }
    destruct u; try (apply B; [lia | exact R]). apply keeps_spanned; [exact R|]. intros n' r' L R'. apply B; assumption.
Qed.
Lemma keeps_bind_names : forall A n (P : nat -> A -> Prop) xs ps env k, env_ok env -> env_keeps n P k ->
  keeps_from n P (bind_names xs ps env k).
Proof.
  intros A n P xs. induction xs as [|x xs IH]; intros [|p ps] env k E K; cbn [bind_names]; try apply keeps_undefined; [apply K, E|].
  apply IH; [apply env_cons; [exact I | exact E] | exact K].
Qed.
Lemma keeps_declare_names : forall A n (P : nat -> A -> Prop) sc t xs r env k, rv_under n r -> env_ok env -> env_keeps n P k ->
  keeps_from n P (declare_names layout refuse sc t xs r env k).
Proof.
  intros A n P sc t xs r env k R E K. unfold declare_names. cbv zeta.
  assert (Pa : forall n' p, n <= n' -> keeps_from n' P (ps <- members_of p ; bind_names xs ps env k)).
  { intros n' p L. apply (keeps_chain _ _ n' anything); [apply keeps_members_of|]. intros n'' ps L' _.
    apply keeps_bind_names; [exact E|]. apply (env_keeps_weaken _ n); [lia | exact K]. }
  destruct (is_reference t).
  - apply keeps_reference; [exact free | exact R |]. intros p. apply Pa. lia.
  - apply (keeps_chain _ _ n value_under); [apply keeps_obtain, R|]. intros n' v L V. apply keeps_cell; [exact V|].
    intros p. apply Pa, L.
Qed.
Lemma keeps_with_object : forall A n (P : nat -> A -> Prop) t v k, mono P -> value_under n v ->
  (forall p, keeps_from n P (k p)) -> keeps_from n P (with_object T call t v k).
Proof.
  intros A n P t v k M V K. unfold with_object. apply keeps_cell; [exact V|]. intros p.
  destruct (destructor T t) as [i|]; [|apply K]. apply keeps_destroying; [exact M | | apply K].
  apply (keeps_chain _ _ n rv_under); [apply calls; repeat constructor|].
  intros n' r _ _. apply keeps_ret; [apply mono_anything | exact I].
Qed.
Lemma keeps_variable : forall n sc env x, env_ok env -> keeps_from n rv_under (variable_named N global T sc env x).
Proof. intros n sc env x E. unfold variable_named. keep2. Qed.
Lemma keeps_bind_params : forall A n (P : nat -> A -> Prop) sc ps args env k, rvs_under n args -> env_ok env -> env_keeps n P k ->
  keeps_from n P (bind_params N layout refuse sc ps args env k).
Proof.
  intros A n P sc ps. induction ps as [|p ps IH]; intros [|a args] env k R E K; cbn [bind_params]; try apply keeps_undefined;
    [apply K, E|].
  apply Forall_cons_iff in R as [Ra R]. apply keeps_declare; [exact Ra | exact E |]. intros e He. apply IH; assumption.
Qed.
Lemma keeps_type_arguments : forall A n (P : nat -> A -> Prop) sc env ts k, (forall us, keeps_from n P (k us)) ->
  keeps_from n P (type_arguments N sc env ts k).
Proof.
  intros A n P sc env ts. induction ts as [|t ts IH]; intros k K; cbn [type_arguments]; [apply K|].
  assert (D : forall o, keeps_from n P (type_arguments N sc env ts (fun us => k (o :: us)))) by (intros o; apply IH; intros us; apply K).
  match goal with |- context [match ?x with Some _ => _ | None => _ end] => destruct x as [[]|] end; try apply D.
  apply (keeps_chain _ _ n value_under); [apply keeps_peek|]. intros n' v L _. apply (keeps_weaken _ n); [exact L | apply D].
Qed.
Lemma keeps_object_named : forall e sc env n, env_ok env -> keeps_from n rv_under (object_named N global T sc env e).
Proof.
  induction e; intros sc env n E; cbn [object_named]; try apply keeps_undefined.
  - apply keeps_variable, E.
  - apply (keeps_chain _ _ n rv_under); [apply IHe, E|]. keep2.
  - destruct e2; try apply keeps_undefined. apply (keeps_chain _ _ n rv_under); [apply IHe1, E|]. keep2.
  - destruct u; try apply keeps_undefined. apply (keeps_chain _ _ n rv_under); [apply IHe, E|]. keep2.
Qed.
Lemma operand_of_keeps : forall sc env e m, env_ok env -> keeps_always rv_under m ->
  operand_keeps (operand_of N global T sc env e m).
Proof.
  intros sc env e m E M. split; [exact M|]. cbn [operand_of spent].
  induction (moved_names e) as [|x xs IH]; constructor; [intros n; apply keeps_object_named, E | exact IH].
Qed.

(* ------------------------------------------------------------------------ *)
(* The induction over the syntax.                                            *)

Local Abbreviation eval := (eval N global layout refuse T).
Local Abbreviation exec_stmt := (exec_stmt N global layout refuse T).
Local Abbreviation init_value := (init_value N global layout refuse T).
Local Abbreviation test := (test N global layout refuse T).
Local Abbreviation closure := (closure N global layout refuse T).

Definition evaluates (e : expr) : Prop := forall sc env n, env_ok env -> keeps_from n rv_under (eval call sc env e).
Definition executes (s : stmt) : Prop := forall sc kind current env k n, env_ok env -> env_keeps n control_under k ->
  keeps_from n control_under (exec_stmt call sc kind current env s k).
Definition initializes (i : init) : Prop := forall sc env t n, env_ok env -> keeps_from n value_under (init_value call sc env t i).
Definition tests (c : condition) : Prop := forall sc env k n, env_ok env ->
  (forall env b, env_ok env -> keeps_from n control_under (k env b)) -> keeps_from n control_under (test call sc env c k).
Definition body_of (e : expr) : Prop := match e with ELambda _ _ _ b => executes b | _ => True end.
(* A form of which the evaluator inspects the parts needs them too. *)
Definition expression (e : expr) : Prop :=
  evaluates e /\ body_of e /\
  match e with EMember a _ | EArrow a _ | EMethod a _ _ _ => evaluates a | ECall _ es => Forall evaluates es | _ => True end.
Definition initializer (i : init) : Prop :=
  initializes i /\ match i with IEq e => expression e | IParen es => Forall evaluates es | _ => True end.
Definition condition_ (c : condition) : Prop := tests c /\ match c with CExpr e => evaluates e | _ => True end.

Lemma all_expressions : forall es, Forall expression es -> Forall evaluates es.
Proof. intros es F. eapply Forall_impl; [|exact F]. intros e H. apply H. Qed.
Lemma all_evaluate : forall es sc env, Forall evaluates es -> env_ok env ->
  Forall (fun e => keeps_always rv_under (eval call sc env e)) es.
Proof. intros es sc env F E. eapply Forall_impl; [|exact F]. intros e H n. apply H, E. Qed.
Lemma roles_keep : forall sc env es, env_ok env -> Forall evaluates es ->
  Forall operand_keeps (roles_in (drops_self env) (fun e => operand_of N global T sc env e (eval call sc env e)) es).
Proof.
  intros sc env es E F. induction F as [|e es He F IH]; [constructor|]. cbn [roles_in].
  destruct (drops_self env e); [exact IH|]. constructor; [|exact IH]. apply operand_of_keeps; [exact E|]. intros n. apply He, E.
Qed.
Lemma initial_roles_keep : forall sc env es, env_ok env -> Forall evaluates es ->
  Forall operand_keeps (initial_roles (fun e => operand_of N global T sc env e (eval call sc env e)) es).
Proof.
  intros sc env es E F. induction F as [|e es He F IH]; [constructor|]. cbn [initial_roles].
  constructor; [|exact IH]. apply operand_of_keeps; [exact E|]. intros n. apply He, E.
Qed.

Lemma keeps_closure : forall b sc kind ps env, executes b -> env_ok env -> binding_ok (BFun (closure call sc kind ps b env)).
Proof.
  intros b sc kind ps env B E n args A. unfold NativeCxxEquations.closure. apply keeps_bind_params; [exact A | exact E |].
  intros e He. apply (keeps_chain _ _ n control_under); [apply B; [exact He | apply ret_next]|].
  intros n' c _ C. apply keeps_returned, C.
Qed.

Lemma visit_keeps : forall es sc env n, Forall expression es -> env_ok env ->
  keeps_from n rv_under (visit_call N global layout refuse T call sc env es).
Proof.
  intros es sc env n He E. unfold visit_call. destruct es as [|a fs]; [apply keeps_undefined|].
  apply Forall_cons_iff in He as [Ha He]. apply (keeps_chain _ _ n rv_under); [apply (proj1 Ha), E|]. intros n' x L X.
  apply keeps_visit_instances; [|exact X]. clear Ha. induction He as [|f fs Hf He IH]; [constructor|].
  destruct f as [| | | | | | | | | | | | | | | | | | | |cs ps r b| |]; cbn [instances];
    (constructor; [|exact IH]); try (intros ? ?; apply keeps_undefined).
  destruct Hf as [_ [Hb _]]. cbn [body_of] in Hb. destruct (result_of N sc r) as [rk|]; intros m p; [|apply keeps_undefined].
  apply (keeps_closure b sc rk ps env Hb E). repeat constructor.
Qed.
Lemma merge_keeps : forall es sc env n, Forall expression es -> env_ok env ->
  keeps_from n rv_under (merge_call N global layout refuse T call sc env es).
Proof.
  intros es sc env n He E. unfold merge_call.
  destruct es as [|a [|b [|o [|[| | | | | | | | | | | | | | | | | | | |cs ps r body| |] [|e es]]]]]; try apply keeps_undefined.
  apply Forall_cons_iff in He as [Ha He]. apply Forall_cons_iff in He as [Hb He]. apply Forall_cons_iff in He as [Ho He].
  apply Forall_inv in He. destruct He as [_ [Hl _]]. cbn [body_of] in Hl.
  apply (keeps_chain _ _ n rv_under); [apply (proj1 Ha), E|]. intros n1 x L1 X.
  apply (keeps_chain _ _ n1 rv_under); [apply (proj1 Hb), E|]. intros n2 y L2 Y.
  apply (keeps_chain _ _ n2 rv_under); [apply (proj1 Ho), E|]. intros n3 z L3 Z.
  apply keeps_merge. intros m p q. apply (keeps_chain _ _ m rv_under).
  - apply (keeps_closure body sc _ ps env Hl E). repeat constructor.
  - intros m' w _ W. apply keeps_truth, W.
Qed.

Lemma call_keeps : forall f es, expression f -> Forall expression es -> evaluates (ECall f es).
Proof.
  intros f es [Hf [_ Ff]] He sc env n E.
  assert (Args : forall modes, forall n' (k : list rv -> exec rv), keeps_after n' rvs_under rv_under k ->
    keeps_from n' rv_under (argument_units refuse layout modes (roles_in (drops_self env) (fun e => operand_of N global T sc env e (eval call sc env e)) es) k)).
  { intros modes n' k K. apply keeps_units; [exact free | exact (roles_keep sc env es E (all_expressions _ He)) | exact K]. }
  destruct f as [| | | | | |x targs|o m|o m| | | | | | | | | | | | |i|o through c i]; try apply keeps_undefined.
  - rewrite eval_call. destruct (assoc x env) as [b|] eqn:A.
    + destruct b; try apply keeps_undefined. apply (Args None). intros n' rs _ R. exact (assoc_ok env x _ E A n' rs R).
    + destruct (String.eqb x "std::visit"); [apply visit_keeps; assumption|].
      destruct (String.eqb x "std::ranges::merge"); [apply merge_keeps; assumption|].
      destruct (is_library x && negb (String.eqb x "std::string")).
      * apply keeps_type_arguments. intros us. apply (Args None). intros n' rs _ R. apply keeps_library_function, R.
      * destruct (resolved N sc (TyName x targs)) as [t|]; [|apply keeps_undefined]. apply (Args None).
        intros n' rs _ R. apply (keeps_chain _ _ n' value_under); [apply keeps_constructed, R|]. intros n'' v _ V.
        apply keeps_ret; [exact mono_rv | exact V].
  - rewrite eval_method. apply (keeps_chain _ _ n rv_under); [apply Ff, E|]. intros n' r _ R.
    apply (Args None). intros n'' rs L Rs. apply keeps_library_method; [eapply rv_mono; eassumption | exact Rs].
  - rewrite eval_arrow_method. apply (keeps_chain _ _ n rv_under); [apply Ff, E|]. intros n' r _ R.
    apply (keeps_chain _ _ n' rv_under); [apply keeps_arrow, R|]. intros n'' q _ Q.
    apply (Args None). intros n3 rs L Rs. apply keeps_library_method; [eapply rv_mono; eassumption | exact Rs].
  - rewrite eval_function. apply (Args (modes_for (param_kinds T) i (filter (fun e => negb (drops_self env e)) es))). intros n' rs _ R. apply calls, R.
  - rewrite eval_member_function. apply (keeps_chain _ _ n rv_under); [apply Ff, E|]. intros n' r _ R.
    destruct through.
    + apply (keeps_chain _ _ n' rv_under); [apply keeps_arrow, R|]. intros n'' q _ Q.
      apply (Args (modes_for (param_kinds T) i (filter (fun e => negb (drops_self env e)) es))). intros n3 rs L Rs. apply keeps_call_member; [eapply rv_mono; eassumption | exact Rs].
    + apply (Args (modes_for (param_kinds T) i (filter (fun e => negb (drops_self env e)) es))). intros n3 rs L Rs. apply keeps_call_member; [eapply rv_mono; eassumption | exact Rs].
Qed.

Lemma declaration_keeps : forall t x i, initializer i -> executes (SDecl t x i).
Proof.
  intros t x i [Hi Ii] sc kind current env k n E K. rewrite exec_declaration.
  assert (Plain : keeps_from n control_under (plain_declaration N global layout refuse T call sc env k t x i)).
  { unfold plain_declaration. destruct (is_reference t).
    - destruct i; try apply keeps_undefined. apply (keeps_chain _ _ n rv_under); [apply (proj1 Ii), E|].
      intros n' r L R. apply keeps_declare; [exact R | exact E |]. exact (env_keeps_weaken _ _ _ _ _ L K).
    - destruct (local_type N sc env t) as [u|]; [|apply keeps_undefined].
      apply (keeps_chain _ _ n value_under); [apply Hi, E|]. intros n' v L V.
      apply keeps_with_object; [exact mono_control | exact V |]. intros p.
      apply (env_keeps_weaken _ _ _ _ _ L K). apply env_cons; [exact I | exact E]. }
  destruct i as [|e|es|es]; [exact Plain | | exact Plain | exact Plain].
  destruct e as [| | | | | | | | | | | | | | | | | | | |cs ps r body| |]; try exact Plain. clear Plain.
  destruct Ii as [_ [Hb _]]. cbn [body_of] in Hb.
  unfold lambda_declaration. destruct (result_of N sc r) as [rk|]; [|apply keeps_undefined].
  destruct ps as [|[u y] qs]; [apply K, env_cons; [apply keeps_closure; assumption | exact E]|].
  destruct (String.eqb y "self"); [|apply K, env_cons; [apply keeps_closure; assumption | exact E]].
  apply K, env_cons; [|exact E]. apply keeps_recursive. intros self S.
  apply keeps_closure; [exact Hb | apply env_cons; [exact S | exact E]].
Qed.

Lemma range_keeps : forall t xs e a, expression e -> executes a -> executes (SForRange t xs e a).
Proof.
  intros t xs e a [He [_ Ie]] Ha sc kind current env k n E K. rewrite exec_range. apply keeps_then; [|apply K, E].
  set (body := element_body N global layout refuse T call sc env kind current t xs a).
  assert (B : forall n' p, keeps_from n' control_under (body p)).
  { intros n' p. unfold body, element_body.
    assert (In : env_keeps n' control_under (fun env => exec_stmt call sc kind current env a (fun _ => ret CNext)))
      by (intros e' He'; apply Ha; [exact He' | apply ret_next]).
    destruct xs as [|x [|y xs]].
    - apply keeps_declare_names; [exact I | exact E | exact In].
    - apply keeps_declare; [exact I | exact E | exact In].
    - apply keeps_declare_names; [exact I | exact E | exact In]. }
  assert (O : forall n' r, keeps_from n' control_under (ps <- elements r ; for_each ps body)).
  { intros n' r. apply (keeps_chain _ _ n' anything); [apply keeps_elements|]. intros n'' ps _ _.
    apply keeps_for_each. intros p. apply B. }
  assert (Forwards : keeps_from n control_under (forwards N global layout refuse T call sc env e body)).
  { unfold forwards. cbv zeta. apply (keeps_chain _ _ n rv_under); [apply He, E|]. intros n' r _ R.
    destruct r as [v|p|p]; [destruct v|..]; cbv beta iota; try apply O;
      apply keeps_cell; try (intros q; apply O); first [exact R | apply under_vec; exact R]. }
  destruct e as [| | | | | | | | | |f es| | | | | | | | | | | |]; try exact Forwards. destruct f; try exact Forwards.
  destruct es as [|e [|e' es]]; try exact Forwards. cbn [on_reversed]. destruct (String.eqb _ "std::views::reverse"); [|exact Forwards].
  apply Forall_inv in Ie.
  apply (keeps_chain _ _ n rv_under); [apply Ie, E|]. intros n' r _ _.
  apply (keeps_chain _ _ n' anything); [apply keeps_elements|]. intros n'' ps _ _. apply keeps_for_each. intros p. apply B.
Qed.
Lemma switch_keeps : forall e gs, expression e -> Forall (fun g => executes (snd g)) gs -> executes (SSwitch e gs).
Proof.
  intros e gs [He _] Hg sc kind current env k n E K. rewrite exec_switch.
  apply (keeps_chain _ _ n rv_under); [apply He, E|]. intros n' r L R.
  apply (keeps_chain _ _ n' value_under); [apply keeps_read, R|]. intros n'' v L' _.
  apply keeps_then; [|apply (env_keeps_weaken _ n); [lia | exact K | exact E]]. apply keeps_switch.
  induction Hg as [|[ls a] gs Ha Hg IH]; [constructor|]. cbn [switch_groups map snd] in *.
  constructor; [|exact IH]. apply Ha; [exact E | apply ret_next].
Qed.
Lemma try_keeps : forall a hs, executes a -> Forall (fun h => executes (snd h)) hs -> executes (STry a hs).
Proof.
  intros a hs Ha Hh sc kind current env k n E K. rewrite exec_try. apply keeps_then; [|apply K, E].
  apply keeps_catching; [apply Ha; [exact E | apply ret_next]|]. intros ex m.
  induction Hh as [|[t h] hs Hs Hh IH]; cbn [handler]; [discriminate|].
  destruct (catches t ex); [|exact IH]. intros M. injection M as <-. apply Hs; [exact E | apply ret_next].
Qed.
Lemma return_keeps : forall o, held expression o -> executes (SReturn o).
Proof.
  intros [e|] H sc kind current env k n E K.
  - destruct H as [He _]. rewrite exec_return.
    assert (Plain : keeps_from n control_under (r <- eval call sc env e ; finish layout refuse kind r)).
    { apply (keeps_chain _ _ n rv_under); [apply He, E|]. intros n' r _ R. apply keeps_finish, R. }
    destruct e; try exact Plain. destruct kind; [|exact Plain].
    match goal with |- context [assoc ?y env] => destruct (assoc y env) as [[]|] end; try exact Plain.
    apply (keeps_chain _ _ n value_under); [apply keeps_load|]. intros n' v _ V.
    apply (keeps_chain _ _ n' value_under); [apply keeps_initialize; [exact free | exact V]|]. intros n'' w _ W.
    apply keeps_ret; [exact mono_control | exact W].
  - apply keeps_ret; [exact mono_control|]. apply under_free. intros. reflexivity.
Qed.
Lemma throw_keeps : forall o, executes (SThrow o).
Proof.
  intros [e|] sc kind current env k n E K.
  - destruct e as [| | | | | | | | | | |c es| | | | | | | | | | |]; try apply keeps_undefined.
    destruct c; try apply keeps_undefined. destruct es; [apply keeps_raise | apply keeps_undefined].
  - change (keeps_from n control_under (match current with Some e => raise e | None => undefined end : exec control)).
    destruct current; [apply keeps_raise | apply keeps_undefined].
Qed.
Lemma using_keeps : forall x t, executes (SUsing x t).
Proof.
  intros x t sc kind current env k n E K.
  change (keeps_from n control_under
    (match declared_like t with Some y => match assoc y env with Some (BObj _ p) | Some (BRef _ p) => k ((x, BTypeOf p) :: env)%list | _ => undefined end
     | None => match resolved N sc t with Some u => k ((x, BType u) :: env)%list | None => undefined end end)).
  destruct (declared_like t) as [y|]; [destruct (assoc y env) as [[]|] | destruct (resolved N sc t)];
    try apply keeps_undefined; apply K, env_cons; first [exact I | exact E].
Qed.

Ltac by_parts :=
  repeat match goal with
  | |- keeps_from ?n rv_under (eval call ?sc ?env ?a) =>
      match goal with
      | IH : evaluates a |- _ => apply IH; assumption
      | IH : expression a |- _ => apply (proj1 IH); assumption
      end
  | |- keeps_from _ _ (chain _ _) => bind_tac
  end.

Theorem syntax_keeps : (forall e, expression e) /\ (forall s, executes s) /\ (forall i, initializer i) /\ (forall c, condition_ c).
Proof.
  apply syntax_induction.
  (* EInt *)
  - intros z s. split; [|split; exact I]. intros sc env n E. cbn [NativeCxxSemantics.eval]. keep2.
  (* EBool *)
  - intros b. split; [|split; exact I]. intros sc env n E. cbn [NativeCxxSemantics.eval]. keep2.
  (* EStr *)
  - intros s. split; [|split; exact I]. intros sc env n E. cbn [NativeCxxSemantics.eval]. keep2.
  (* EChr *)
  - intros z. split; [|split; exact I]. intros sc env n E. cbn [NativeCxxSemantics.eval]. keep2.
  (* ENull *)
  - split; [|split; exact I]. intros sc env n E. cbn [NativeCxxSemantics.eval]. keep2.
  (* EThis *)
  - split; [|split; exact I]. intros sc env n E.
    change (keeps_from n rv_under (match this_place env with Some p => ret (RVal (VPtr (Some p))) | None => undefined end : exec rv)).
    keep2.
  (* EId *)
  - intros x ts. split; [|split; exact I]. intros sc env n E. rewrite eval_name.
    destruct (String.eqb x "std::is_same_v"); [|apply keeps_variable, E]. keep2.
  (* EMember *)
  - intros a f [Ha _]. split; [|split; [exact I | exact Ha]]. intros sc env n E. rewrite eval_member.
    apply (keeps_chain _ _ n rv_under); [apply Ha, E|]. keep2.
  (* EArrow *)
  - intros a f [Ha _]. split; [|split; [exact I | exact Ha]]. intros sc env n E. rewrite eval_arrow.
    apply (keeps_chain _ _ n rv_under); [apply Ha, E|]. keep2.
  (* EIndex *)
  - intros a b [Ha _] [Hb _]. split; [|split; exact I]. intros sc env n E. rewrite eval_index.
    apply (keeps_chain _ _ n rv_under); [apply Ha, E|]. intros n' r L R.
    apply (keeps_chain _ _ n' rv_under); [apply Hb, E|]. intros n'' q L' Q. apply keeps_index_any; [eapply rv_mono; eassumption | exact Q].
  (* ECall *)
  - intros f es Hf He. split; [exact (call_keeps f es Hf He) | split; [exact I | exact (all_expressions es He)]].
  (* EBraced *)
  - intros t es He. split; [|split; exact I]. intros sc env n E. rewrite eval_braced.
    destruct (resolved N sc t) as [u|]; [|apply keeps_undefined].
    apply keeps_operands; [exact (roles_keep sc env es E (all_expressions _ He))|].
    intros n' rs _ R. apply (keeps_chain _ _ n' value_under); [apply keeps_constructed, R|].
    intros n'' v _ V. apply keeps_ret; [exact mono_rv | exact V].
  (* EList *)
  - intros es He. split; [|split; exact I]. intros sc env n E. rewrite eval_list.
    apply (keeps_chain _ _ n values_under); [apply keeps_argument_list, all_evaluate; [exact (all_expressions _ He) | exact E]|].
    intros n' vs _ V. apply keeps_ret; [exact mono_rv | apply under_init, V].
  (* EUn *)
  - intros o a [Ha _]. split; [|split; exact I]. intros sc env n E. rewrite eval_unary.
    apply (keeps_chain _ _ n rv_under); [apply Ha, E|]. destruct o; keep2.
  (* EBin *)
  - intros o a b [Ha _] [Hb _]. split; [|split; exact I]. intros sc env n E. rewrite eval_binary. cbv zeta.
    assert (U : Forall operand_keeps [operand_of N global T sc env a (eval call sc env a); operand_of N global T sc env b (eval call sc env b)]).
    { constructor; [|constructor; [|constructor]]; apply operand_of_keeps; try exact E; intros m; [apply Ha, E | apply Hb, E]. }
    assert (Plain : keeps_from n rv_under (r <- eval call sc env a ; x <- read r ; r <- eval call sc env b ; y <- read r ;
      v <- binary refuse o x y ; ret (RVal v))) by (by_parts; keep2).
    assert (Mixed : keeps_from n rv_under (operands refuse false (map (operator_operand (calls_only T env a b))
        [operand_of N global T sc env a (eval call sc env a); operand_of N global T sc env b (eval call sc env b)])
      (fun rs => match rs with [r; q] => x <- read r ; y <- read q ; v <- binary refuse o x y ; ret (RVal v) | _ => undefined end))).
    { apply keeps_operands.
      - apply Forall_map. eapply Forall_impl; [|exact U]. intros u. apply operator_keeps.
      - intros n' rs _ R. destruct rs as [|r [|q [|r' rs]]]; try apply keeps_undefined. keep2. }
    destruct o; first [exact Plain | destruct (interfere _); [exact Mixed | exact Plain] | by_parts; keep2].
  (* EAssign *)
  - intros a b [Ha _] [Hb _]. split; [|split; exact I]. intros sc env n E. rewrite eval_assign.
    apply (keeps_chain _ _ n rv_under); [apply Hb, E|]. intros n' r L R.
    apply (keeps_chain _ _ n' rv_under); [apply Ha, E|]. intros n'' q L' _. lift L'.
    destruct q; try apply keeps_undefined. apply keeps_assign_from; [exact free | exact R].
  (* EOpAssign *)
  - intros o a b [Ha _] [Hb _]. split; [|split; exact I]. intros sc env n E. rewrite eval_compound.
    apply (keeps_chain _ _ n rv_under); [apply Hb, E|]. intros n' r L R.
    apply (keeps_chain _ _ n' rv_under); [apply Ha, E|]. intros n'' q L' _. lift L'.
    destruct q; try apply keeps_undefined. apply keeps_compound; [exact free | exact R].
  (* ECond *)
  - intros c a b [Hc _] [Ha _] [Hb _]. split; [|split; exact I]. intros sc env n E. rewrite eval_conditional. cbv zeta.
    apply (keeps_chain _ _ n rv_under); [apply Hc, E|]. intros n' r _ R.
    apply (keeps_chain _ _ n' anything); [apply keeps_truth, R|]. intros n'' x _ _.
    destruct x; (apply keeps_take_arm; [apply arm_rule_free|]); [apply Ha, E | apply Hb, E].
  (* ECast *)
  - intros t a [Ha _]. split; [|split; exact I]. intros sc env n E. rewrite eval_cast.
    destruct (resolved N sc t); [|apply keeps_undefined]. apply (keeps_chain _ _ n rv_under); [apply Ha, E|]. keep2.
  (* EExpand *)
  - intros a _. split; [|split; exact I]. intros sc env n E. apply keeps_undefined.
  (* ELambda *)
  - intros cs ps r b Hb. split; [|split; [exact Hb | exact I]]. intros sc env n E. apply keeps_undefined.
  (* EFunction *)
  - intros i. split; [|split; exact I]. intros sc env n E. apply keeps_undefined.
  (* EMethod *)
  - intros a t c i [Ha _]. split; [|split; [exact I | exact Ha]]. intros sc env n E. apply keeps_undefined.
  (* SSkip *)
  - intros sc kind current env k n E K. apply K, E.
  (* SSeq *)
  - intros a b Ha Hb sc kind current env k n E K. apply Ha; [exact E|]. intros e He. apply Hb; [exact He|].
    exact K.
  (* SBlock *)
  - intros a Ha sc kind current env k n E K. apply keeps_then; [apply Ha; [exact E | apply ret_next] | apply K, E].
  (* SExpr *)
  - intros e [He _] sc kind current env k n E K. apply (keeps_chain _ _ n rv_under); [apply He, E|].
    intros n' _ L _. apply (env_keeps_weaken _ n); [exact L | exact K | exact E].
  (* SDecl *)
  - exact declaration_keeps.
  (* SBind *)
  - intros t xs e [He _] sc kind current env k n E K. apply (keeps_chain _ _ n rv_under); [apply He, E|].
    intros n' r L R. apply keeps_declare_names; [exact R | exact E | exact (env_keeps_weaken _ _ _ _ _ L K)].
  (* SUsing *)
  - exact using_keeps.
  (* SStaticAssert *)
  - intros sc kind current env k n E K. apply K, E.
  (* SReturn *)
  - exact return_keeps.
  (* SReturnList *)
  - intros es He sc kind current env k n E K. rewrite exec_return_list. destruct kind as [t|]; [|apply keeps_undefined].
    apply (keeps_chain _ _ n values_under); [apply keeps_argument_list, all_evaluate; [exact (all_expressions _ He) | exact E]|].
    intros n' vs _ V. apply (keeps_chain _ _ n' value_under); [apply keeps_initialize; [exact free | apply under_init, V]|].
    intros n'' v _ W. apply keeps_ret; [exact mono_control | exact W].
  (* SIf *)
  - intros b f c s s' Hf [Hc _] Hs Hs' sc kind current env k n E K. rewrite exec_if. apply keeps_then; [|apply K, E].
    apply Hf; [exact E|]. intros e He. apply Hc; [exact He|]. intros e' [|] He'; [apply Hs | apply Hs']; first [exact He' | apply ret_next].
  (* SWhile *)
  - intros [e|t x e] s [Hc Ic] Hs sc kind current env k n E K.
    + rewrite exec_while. apply keeps_then; [|apply K, E]. apply keeps_repeat.
      * apply (keeps_chain _ _ n rv_under); [apply Ic, E|]. intros n' r _ R. apply keeps_truth, R.
      * apply Hs; [exact E | apply ret_next].
      * apply keeps_ret; [exact mono_control | exact I].
    + rewrite exec_while_declaring. apply keeps_then; [|apply K, E]. apply keeps_repeat.
      * apply keeps_ret; [apply mono_anything | exact I].
      * apply Hc; [exact E|]. intros e' [|] He'; [apply Hs; [exact He' | apply ret_next] | apply keeps_ret; [exact mono_control | exact I]].
      * apply keeps_ret; [exact mono_control | exact I].
  (* SFor *)
  - intros f c e s Hf [Hc _] [He _] Hs sc kind current env k n E K. rewrite exec_for. apply keeps_then; [|apply K, E].
    apply Hf; [exact E|]. intros i Hi. apply keeps_repeat.
    + apply (keeps_chain _ _ n rv_under); [apply Hc, Hi|]. intros n' r _ R. apply keeps_truth, R.
    + apply Hs; [exact Hi | apply ret_next].
    + apply (keeps_chain _ _ n rv_under); [apply He, Hi|]. intros n' _ _ _. apply keeps_ret; [exact mono_control | exact I].
  (* SForRange *)
  - exact range_keeps.
  (* SSwitch *)
  - exact switch_keeps.
  (* SBreak *)
  - intros sc kind current env k n E K. apply keeps_ret; [exact mono_control | exact I].
  (* SContinue *)
  - intros sc kind current env k n E K. apply keeps_ret; [exact mono_control | exact I].
  (* SThrow *)
  - intros o _. exact (throw_keeps o).
  (* STry *)
  - exact try_keeps.
  (* INone *)
  - split; [|exact I]. intros sc env t n E.
    change (keeps_from n value_under (if aggregate T t 0 then of_option (fresh layout 8 t) else undefined)).
    destruct (aggregate T t 0); [|apply keeps_undefined]. apply keeps_of_option; [exact mono_value|].
    intros v F. apply under_zero. exact (fresh_free layout free _ _ _ F).
  (* IEq *)
  - intros e He. split; [|exact He]. intros sc env t n E. apply (keeps_chain _ _ n rv_under); [apply (proj1 He), E|].
    intros n' r _ R. apply keeps_into; [exact free | exact R].
  (* IParen *)
  - intros es He. split; [|exact (all_expressions es He)]. intros sc env t n E.
    apply keeps_operands; [exact (initial_roles_keep sc env es E (all_expressions _ He))|].
    intros n' rs _ R. apply keeps_constructed, R.
  (* IBrace *)
  - intros es He. split; [|exact I]. intros sc env t n E.
    apply keeps_operands; [exact (initial_roles_keep sc env es E (all_expressions _ He))|].
    intros n' rs _ R. apply keeps_constructed, R.
  (* CExpr *)
  - intros e [He _]. split; [|exact He]. intros sc env k n E K.
    apply (keeps_chain _ _ n rv_under); [apply He, E|]. intros n' r L R.
    apply (keeps_chain _ _ n' anything); [apply keeps_truth, R|]. intros n'' b L' _.
    apply (keeps_weaken _ n); [lia | apply K, E].
  (* CDecl *)
  - intros t x e [He _]. split; [|exact I]. intros sc env k n E K. rewrite test_declaration.
    apply (keeps_chain _ _ n rv_under); [apply He, E|]. intros n' r L R. apply keeps_declare; [exact R | exact E |].
    intros e' He'. cbv beta. destruct e' as [|[y b] e']; [apply keeps_undefined|].
    destruct b; cbv iota; try apply keeps_undefined.
    all: apply (keeps_chain _ _ n' anything); [apply keeps_truth; exact I|].
    all: intros m c L' _; apply (keeps_weaken _ n); [lia | apply K, He'].
Qed.

(* ------------------------------------------------------------------------ *)
(* Whole functions.                                                          *)

Lemma evaluation_keeps : forall e sc env n, env_ok env -> keeps_from n rv_under (eval call sc env e).
Proof. intros e. exact (proj1 (proj1 syntax_keeps e)). Qed.
Lemma initialization_keeps : forall i sc env t n, env_ok env -> keeps_from n value_under (init_value call sc env t i).
Proof. intros i. exact (proj1 (proj1 (proj2 (proj2 syntax_keeps)) i)). Qed.
Lemma execution_keeps : forall s sc kind env n, env_ok env ->
  keeps_from n control_under (exec_stmt call sc kind None env s (fun _ => ret CNext)).
Proof. intros s sc kind env n E. apply (proj1 (proj2 syntax_keeps)); [exact E | apply ret_next]. Qed.

Local Abbreviation complete := (complete N global layout refuse T).
Local Abbreviation init_members := (init_members N global layout refuse T).
Lemma keeps_complete : forall A n (P : nat -> A -> Prop) sc f args k, rvs_under n args ->
  (forall n' rs, n <= n' -> rvs_under n' rs -> keeps_from n' P (k rs)) -> keeps_from n P (complete call sc f args k).
Proof.
  intros A n P sc f args k. unfold NativeCxxSemantics.complete.
  revert n args k. induction (fn_defaults f) as [|d ds IH]; intros n [|a args] k R K.
  - apply K; [lia | constructor].
  - apply keeps_undefined.
  - destruct d as [e|]; [|apply keeps_undefined].
    apply (keeps_chain _ _ n rv_under); [apply evaluation_keeps; constructor|]. intros n' r L Hr. cbv beta.
    apply (IH n' [] (fun rs => k (r :: rs))); [constructor|]. intros n'' rs L' Rs. apply K; [lia|].
    constructor; [eapply rv_mono; [|exact Hr]; lia | exact Rs].
  - apply Forall_cons_iff in R as [Ra R].
    assert (G : keeps_from n P ((fix go (ds : list (option expr)) (args : list rv) (k : list rv -> exec A) : exec A :=
      match ds, args with
      | [], [] => k []
      | _ :: ds, a :: args => go ds args (fun rs => k (a :: rs))
      | Some e :: ds, [] => r <- eval call sc [] e ; go ds [] (fun rs => k (r :: rs))
      | _, _ => undefined
      end) ds args (fun rs => k (a :: rs)))).
    { apply IH; [exact R|]. intros n'' rs L' Rs. apply K; [exact L'|]. constructor; [eapply rv_mono; [exact L' | exact Ra] | exact Rs]. }
    destruct d; exact G.
Qed.
Lemma keeps_init_members : forall sc env this inits fields n, env_ok env ->
  keeps_from n anything (init_members call sc env this inits fields).
Proof.
  intros sc env this inits fields n E. revert n. induction fields as [|f fields IH]; intros n;
    cbn [NativeCxxSemantics.init_members]; [apply keeps_ret; [apply mono_anything | exact I]|].
  destruct (intern N (fld_name f)); [|apply keeps_undefined]. destruct (resolved N sc (fld_type f)); [|apply keeps_undefined].
  apply (keeps_chain _ _ n value_under).
  - destruct (assoc (fld_name f) inits) as [i|]; [|apply initialization_keeps; constructor].
    destruct (is_reference (fld_type f)); [|apply initialization_keeps, E].
    destruct i as [| |es|]; try apply keeps_undefined. destruct es as [|e [|e' es]]; try apply keeps_undefined.
    apply (keeps_chain _ _ n rv_under); [apply evaluation_keeps, E|]. intros n' q _ _.
    destruct q; try apply keeps_undefined. apply keeps_ret; [exact mono_value | apply under_free; intros; reflexivity].
  - intros n' v _ V. apply (keeps_chain _ _ n' anything); [apply keeps_store, V|]. intros n'' _ _ _. apply IH.
Qed.

(* Every run of a function of the program keeps the tokens of the store below
   the counter, given that the functions it calls do. *)
Theorem run_function_keeps : forall f args n, rvs_under n args ->
  keeps_from n rv_under (run_function N global layout refuse T call f args).
Proof.
  intros f args n R. unfold run_function. cbv zeta.
  assert (All : forall m : exec rv, keeps_from n rv_under m -> keeps_from n rv_under (if fn_noexcept f then quiet m else m))
    by (intros m M; destruct (fn_noexcept f); [apply keeps_quiet, M | exact M]).
  destruct (fn_body f) as [body|].
  2: { apply All. destruct (defaulted_constructor f), (parameter_types N f) as [|[t [| | |]] [|]], args as [|a [|b args]];
       try apply keeps_undefined; apply Forall_cons_iff in R as [Ra _].
       all: cbv beta iota; destruct a; cbv iota; first
         [ apply keeps_undefined
         | apply (keeps_chain _ _ n value_under);
           [apply keeps_obtain; first [exact Ra | exact I] | intros n' w _ W; apply keeps_ret; [exact mono_rv | exact W]] ]. }
  destruct (kind_of N (scope_of f) (fn_return f)) as [kind|]; [|apply keeps_undefined].
  assert (Run : forall env n' args, env_ok env -> rvs_under n' args -> keeps_from n' rv_under
    (complete call (scope_of f) f args (fun args => bind_params N layout refuse (scope_of f) (fn_params f) args env (fun env =>
       c <- exec_stmt call (scope_of f) kind None env body (fun _ => ret CNext) ; returned kind c)))).
  { intros env n' bs E Bs. apply keeps_complete; [exact Bs|]. intros n'' rs L Rs. apply keeps_bind_params; [exact Rs | exact E |].
    intros e He. apply (keeps_chain _ _ n'' control_under); [apply execution_keeps, He|]. intros m c _ C. apply keeps_returned, C. }
  apply All. destruct (_ || _); [apply Run; [constructor | exact R]|]. destruct (String.eqb (fn_name f) _).
  - destruct (intern N (fn_class f)) as [c|]; [|apply keeps_undefined]. apply keeps_complete; [exact R|].
    intros n' rs L Rs. apply keeps_cell.
    + apply under_obj. apply Forall_map. apply Forall_forall. intros x _. apply under_free. intros. reflexivity.
    + intros this. apply keeps_bind_params; [exact Rs | apply env_cons; [exact I | constructor] |].
      intros e He. apply (keeps_chain _ _ n' anything); [apply keeps_init_members, He|]. intros n1 _ _ _.
      apply (keeps_chain _ _ n1 control_under); [apply execution_keeps, He|]. intros n2 ctl _ C.
      apply (keeps_chain _ _ n2 rv_under); [apply keeps_returned, C|]. intros n3 _ _ _.
      apply (keeps_chain _ _ n3 value_under); [apply keeps_peek|]. intros n4 w _ W. apply keeps_ret; [exact mono_rv | exact W].
  - destruct args as [|this args]; [apply keeps_undefined|]. apply Forall_cons_iff in R as [Rt R].
    apply keeps_located; [exact Rt|]. intros p. apply Run; [apply env_cons; [exact I | constructor] | exact R].
Qed.

(* The same in the form of keeps, from the start state of a run whose
   arguments hold only tokens below its counter. *)
Corollary run_function_keeps_tokens : forall f args d s o, state_under s -> rvs_under (next s) args ->
  run_function N global layout refuse T call f args d s = Some o ->
  match o with
  | Returned t r => state_under t /\ next s <= next t /\ rv_under (next t) r
  | Raised t _ => state_under t /\ next s <= next t
  | Undefined | Terminated => True
  end.
Proof. intros f args d s o S A E. apply kept_ends. exact (run_function_keeps f args (next s) A d s o (le_n _) S E). Qed.
End Program.
End ImportedTokens.

(* The facts of NativeCxxDepth for whole programs: two runs of one function,
   the second deeper and calling functions that follow those the first calls,
   follow one another. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxOperands NativeCxxSemantics
  NativeCxxInduction NativeCxxDepth NativeCxxEquations.
Import ListNotations.
Local Open Scope exec_scope.

(* Code that does not throw bad_alloc itself. *)
Fixpoint clean_expr (e : expr) : bool :=
  match e with
  | EMember a _ | EArrow a _ | EUn _ a | ECast _ a | EExpand a | EMethod a _ _ _ => clean_expr a
  | EIndex a b | EBin _ a b | EAssign a b | EOpAssign _ a b => clean_expr a && clean_expr b
  | ECall f es => clean_expr f && forallb clean_expr es
  | EBraced _ es | EList es => forallb clean_expr es
  | ECond c a b => clean_expr c && clean_expr a && clean_expr b
  | ELambda _ _ _ b => clean_stmt b
  | _ => true
  end
with clean_stmt (s : stmt) : bool :=
  match s with
  | SSeq a b => clean_stmt a && clean_stmt b
  | SBlock a => clean_stmt a
  | SExpr e => clean_expr e
  | SDecl _ _ i => clean_init i
  | SBind _ _ e => clean_expr e
  | SReturn (Some e) => clean_expr e
  | SReturnList es => forallb clean_expr es
  | SIf _ f c a b => clean_stmt f && clean_condition c && clean_stmt a && clean_stmt b
  | SWhile c a => clean_condition c && clean_stmt a
  | SFor f c e a => clean_stmt f && clean_expr c && clean_expr e && clean_stmt a
  | SForRange _ _ e a => clean_expr e && clean_stmt a
  | SSwitch e gs => clean_expr e && forallb (fun g => clean_stmt (snd g)) gs
  | SThrow (Some (EBraced (TyName c _) [])) => negb (storage_failure (exception_named c))
  | STry a hs => clean_stmt a && forallb (fun h => clean_stmt (snd h)) hs
  | _ => true
  end
with clean_init (i : init) : bool :=
  match i with INone => true | IEq e => clean_expr e | IParen es | IBrace es => forallb clean_expr es end
with clean_condition (c : condition) : bool :=
  match c with CExpr e => clean_expr e | CDecl _ _ e => clean_expr e end.
Definition clean_default (o : option expr) : bool := match o with Some e => clean_expr e | None => true end.
Definition clean_function (N : names) (f : func) : bool :=
  match fn_body f with Some b => clean_stmt b | None => true end && forallb clean_default (fn_defaults f)
  && forallb (fun i => clean_init (snd i)) (fn_inits f)
  && forallb (fun x => clean_init (fld_init x)) (fields_of_class N (fn_class f)).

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
Hypothesis calls : forall i args, follows allowed near far (call i args) (call' i args).
Hint Resolve calls : runs.

Ltac close := follow; auto with runs.

Lemma follows_call_member : forall c i o args, follows allowed near far (call_member call c i o args) (call_member call' c i o args).
Proof. intros c i o args. unfold call_member. follow. Qed.
Hint Resolve follows_call_member : runs.
Lemma follows_truth : forall us r, follows allowed near far (truth call us r) (truth call' us r).
Proof. intros us r. unfold truth. follow. Qed.
Lemma follows_dereference : forall us r, follows allowed near far (dereference call us r) (dereference call' us r).
Proof. intros us r. unfold dereference. follow. Qed.
Lemma follows_arrow : forall us r, follows allowed near far (arrow call us r) (arrow call' us r).
Proof. intros us r. unfold arrow. follow. Qed.
Lemma follows_field_access : forall b f r, follows allowed near far (field_access b f r) (field_access b f r).
Proof. intros b f r. unfold field_access. follow. Qed.
Hint Resolve follows_truth follows_dereference follows_arrow follows_field_access : runs.
Lemma follows_map_order : forall us o, orders allowed near far (map_order call us o) (map_order call' us o).
Proof. intros us o a b. unfold map_order. destruct o; [follow | apply orders_natural]. Qed.
Hint Resolve follows_map_order : runs.
Lemma follows_with_order : forall A us p (k k' : precedes -> exec A),
  (forall less less', orders allowed near far less less' -> follows allowed near far (k less) (k' less')) ->
  follows allowed near far (with_order call us p k) (with_order call' us p k').
Proof. intros A us p k k' K. unfold with_order. apply follows_chain; [follow|]. intros m. apply K, follows_map_order. Qed.
Lemma follows_map_compare : forall us c, orders_at allowed near far (map_compare call us c) (map_compare call' us c).
Proof. intros us c a b. unfold map_compare. follow. Qed.
Hint Resolve follows_map_compare : runs.
Lemma follows_by_order : forall A us p (k k' : precedes_at -> exec A) (m m' : precedes -> exec A),
  (forall less less', orders_at allowed near far less less' -> follows allowed near far (k less) (k' less')) ->
  (forall less less', orders allowed near far less less' -> follows allowed near far (m less) (m' less')) ->
  follows allowed near far (by_order call us p k m) (by_order call' us p k' m').
Proof.
  intros A us p k k' m m' K M. unfold by_order. apply follows_chain; [follow|]. intros x.
  destruct (fst (fst (fst x))); [apply K, follows_map_compare | apply M, follows_map_order].
Qed.
Lemma follows_compared_method : forall less less' m p args, orders_at allowed near far less less' ->
  follows allowed near far (compared_method layout refuse less m p args) (compared_method layout refuse less' m p args).
Proof.
  intros less less' m p args O. unfold compared_method.
  destruct args as [|a [|b [|c [|d args]]]]; follow; eapply follows_compared_emplace; eauto; follow.
Qed.
Lemma follows_index_any : forall us r i, follows allowed near far (index_any layout refuse call us r i) (index_any layout refuse call' us r i).
Proof.
  intros us r i. unfold index_any. follow; apply follows_with_order; intros; auto with runs.
Qed.
Lemma follows_map_method : forall us m r args, follows allowed near far (map_method layout refuse call us m r args) (map_method layout refuse call' us m r args).
Proof.
  intros us m r args. unfold map_method. apply follows_located. intros p. apply follows_by_order.
  - intros less less' O. apply follows_compared_method, O.
  - intros less less' O.
    destruct args as [|a [|b [|c [|d args]]]]; follow; apply (follows_map_emplace refuse allowed refusal others); auto; follow.
Qed.
Hint Resolve follows_index_any follows_map_method : runs.
Lemma follows_library_method : forall us m r args, follows allowed near far (library_method layout refuse call us m r args) (library_method layout refuse call' us m r args).
Proof. intros us m r args. unfold library_method. follow. Qed.
Hint Resolve follows_library_method : runs.
Lemma follows_visit_instances : forall fs fs' r, Forall2 (fun f f' => forall p, follows allowed near far (f p) (f' p)) fs fs' ->
  follows allowed near far (visit_instances fs r) (visit_instances fs' r).
Proof.
  intros fs fs' r F. unfold visit_instances. apply follows_located. intros p. apply follows_chain; [follow|]. intros v. destruct v; try apply follows_undefined.
  assert (G : match nth_error fs i, nth_error fs' i with Some f, Some f' => forall p, follows allowed near far (f p) (f' p) | None, None => True | _, _ => False end).
  { clear -F. revert i. induction F as [|f f' fs fs' H F IH]; intros [|i]; cbn [nth_error]; [exact I | exact I | exact H | apply IH]. }
  destruct (nth_error fs i), (nth_error fs' i); try contradiction; [|apply follows_undefined]. apply follows_chain; [follow|]. intros q. apply G.
Qed.
Lemma follows_obtained : forall args, let all := fix go rs := match rs with
    | [] => ret []
    | r :: rs => v <- obtain refuse r ; vs <- go rs ; ret (v :: vs)%list end in follows allowed near far (all args) (all args).
Proof.
  intros args all. induction args as [|r args IH]; [apply follows_ret|]. cbn. apply follows_chain; [auto with runs|].
  intros v. apply follows_chain; [exact IH | follow].
Qed.
Lemma follows_construct : forall t b args, follows allowed near far (construct layout refuse t b args) (construct layout refuse t b args).
Proof.
  intros t b args. unfold construct. destruct args as [|x [|y args]]; [follow | follow |].
  apply follows_chain; [exact (follows_obtained (x :: y :: args)) | auto with runs].
Qed.
Lemma follows_constructed : forall t b args, follows allowed near far (constructed layout refuse T t b args) (constructed layout refuse T t b args).
Proof. intros t b args. unfold constructed. destruct (aggregate T t _); [apply follows_construct | follow]. Qed.
Lemma follows_library_function : forall f ts args, follows allowed near far (library_function layout refuse f ts args) (library_function layout refuse f ts args).
Proof.
  intros f ts args. unfold library_function. destruct args as [|a [|b [|c [|d args]]]]; cbv zeta; follow.
Qed.
Lemma follows_finish : forall k r, follows allowed near far (finish layout refuse k r) (finish layout refuse k r).
Proof. intros k r. unfold finish. follow. Qed.
Lemma follows_returned : forall k c, follows allowed near far (returned k c) (returned k c).
Proof. intros k c. unfold returned. follow. Qed.
Hint Resolve follows_construct follows_constructed follows_library_function follows_finish follows_returned : runs.
Lemma follows_take_arm : forall rule copy m m', follows allowed near far m m' -> follows allowed near far (take_arm refuse rule copy m) (take_arm refuse rule copy m').
Proof. intros rule copy m m' M. unfold take_arm. follow. Qed.

(* Names: two environments differ only in what their lambdas call. *)
Definition same_binding (b b' : binding) : Prop :=
  match b, b' with
  | BFun g, BFun g' => forall args, follows allowed near far (g args) (g' args)
  | _, _ => b = b'
  end.
Definition same_names (env env' : environment) : Prop :=
  Forall2 (fun x x' => fst x = fst x' /\ same_binding (snd x) (snd x')) env env'.
Definition continues {A} (k k' : environment -> exec A) : Prop := forall env env', same_names env env' -> follows allowed near far (k env) (k' env').

Lemma same_assoc : forall env env', same_names env env' -> forall x,
  match assoc x env, assoc x env' with
  | Some b, Some b' => same_binding b b' | None, None => True | _, _ => False end.
Proof.
  intros env env' H x. induction H as [|[y b] [y' b'] env env' [E B] H IH]; cbn [assoc fst snd] in *; [exact I|].
  subst y'. destruct (String.eqb _ _); [exact B | exact IH].
Qed.
Lemma same_cons : forall x b b' env env', same_binding b b' -> same_names env env' -> same_names ((x, b) :: env) ((x, b') :: env').
Proof. intros. constructor; [split; [reflexivity | assumption] | assumption]. Qed.
Lemma same_plain : forall x b env env', match b with BFun _ => False | _ => True end -> same_names env env' ->
  same_names ((x, b) :: env) ((x, b) :: env').
Proof. intros x b env env' P H. apply same_cons; [destruct b; [reflexivity | reflexivity | contradiction | reflexivity | reflexivity] | exact H]. Qed.

Ltac look_up H :=
  let A := fresh "A" in
  lazymatch type of H with same_names ?env ?env' =>
    match goal with |- context [assoc ?x env] =>
      pose proof (same_assoc _ _ H x) as A;
      destruct (assoc x env) as [[]|]; destruct (assoc x env') as [[]|]; cbn [same_binding] in A;
      try contradiction; try discriminate A; try (injection A as; subst)
    end
  end.

Lemma same_this : forall env env', same_names env env' -> this_place env = this_place env'.
Proof. intros env env' H. unfold this_place. look_up H; reflexivity. Qed.
Lemma same_drops : forall env env' e, same_names env env' -> drops_self env e = drops_self env' e.
Proof. intros env env' e H. unfold drops_self. destruct e; try reflexivity. look_up H; reflexivity. Qed.
Lemma same_local_type : forall sc env env' t, same_names env env' -> local_type N sc env t = local_type N sc env' t.
Proof.
  intros sc env env' t H. unfold local_type. destruct t as [n [|a l]| | | | | | | | ]; try reflexivity. look_up H; reflexivity.
Qed.

Lemma follows_declare : forall A sc t x r env env' (k k' : environment -> exec A), same_names env env' -> continues k k' ->
  follows allowed near far (declare N layout refuse sc t x r env k) (declare N layout refuse sc t x r env' k').
Proof.
  intros A sc t x r env env' k k' H K. unfold declare. destruct (resolved N sc t) as [u|]; [|follow].
  destruct (is_reference t).
  - apply (follows_reference refuse allowed refusal others). intros p. apply K, same_plain; [exact I | exact H].
  - cbv zeta.
    assert (B : forall r0, follows allowed near far
      (chain (into refuse layout u r0) (fun v => with_cell v (fun p => k ((x, BObj u p) :: env)%list)))
      (chain (into refuse layout u r0) (fun v => with_cell v (fun p => k' ((x, BObj u p) :: env')%list)))).
    { intros r0. apply follows_chain; [follow|]. intros v. apply follows_cell. intros p. apply K, same_plain; [exact I | exact H]. }
    destruct u; try apply B. apply follows_spanned. exact B.
Qed.
Lemma follows_bind_names : forall A xs ps env env' (k k' : environment -> exec A), same_names env env' -> continues k k' ->
  follows allowed near far (bind_names xs ps env k) (bind_names xs ps env' k').
Proof.
  intros A xs. induction xs as [|x xs IH]; intros [|p ps] env env' k k' H K; cbn [bind_names]; [apply K, H | follow | follow |].
  apply IH; [apply same_plain; [exact I | exact H] | exact K].
Qed.
Lemma follows_declare_names : forall A sc t xs r env env' (k k' : environment -> exec A), same_names env env' -> continues k k' ->
  follows allowed near far (declare_names layout refuse sc t xs r env k) (declare_names layout refuse sc t xs r env' k').
Proof.
  intros A sc t xs r env env' k k' H K. unfold declare_names. cbv zeta.
  assert (Pa : forall p, follows allowed near far (ps <- members_of p ; bind_names xs ps env k) (ps <- members_of p ; bind_names xs ps env' k')).
  { intros p. apply follows_chain; [follow|]. intros ps. apply follows_bind_names; assumption. }
  destruct (is_reference t); [apply (follows_reference refuse allowed refusal others); exact Pa|]. apply follows_chain; [follow|]. intros v. apply follows_cell, Pa.
Qed.
Lemma follows_with_object : forall A t v (k k' : place -> exec A), (forall p, follows allowed near far (k p) (k' p)) ->
  follows allowed near far (with_object T call t v k) (with_object T call' t v k').
Proof.
  intros A t v k k' K. unfold with_object. apply follows_cell. intros p. destruct (destructor T t); [|apply K].
  apply follows_destroying; [follow | apply K].
Qed.
Lemma follows_variable : forall sc env env' x, same_names env env' ->
  follows allowed near far (variable_named N global T sc env x) (variable_named N global T sc env' x).
Proof.
  intros sc env env' x H. unfold variable_named. rewrite (same_this _ _ H). look_up H; follow.
Qed.
Lemma follows_bind_params : forall A sc ps args env env' (k k' : environment -> exec A), same_names env env' -> continues k k' ->
  follows allowed near far (bind_params N layout refuse sc ps args env k) (bind_params N layout refuse sc ps args env' k').
Proof.
  intros A sc ps. induction ps as [|p ps IH]; intros [|a args] env env' k k' H K; cbn [bind_params]; [apply K, H | follow | follow |].
  apply follows_declare; [exact H|]. intros e e' He. apply IH; assumption.
Qed.
Lemma follows_type_arguments : forall A sc ts env env' (k k' : list (option rty) -> exec A), same_names env env' ->
  (forall us, follows allowed near far (k us) (k' us)) -> follows allowed near far (type_arguments N sc env ts k) (type_arguments N sc env' ts k').
Proof.
  intros A sc ts. induction ts as [|t ts IH]; intros env env' k k' H K; cbn [type_arguments]; [apply K|].
  assert (D : forall o, follows allowed near far (type_arguments N sc env ts (fun us => k (o :: us))) (type_arguments N sc env' ts (fun us => k' (o :: us)))).
  { intros o. apply IH; [exact H | intros us; apply K]. }
  destruct t as [n [|a l]| | | | | | | | ]; try apply D. look_up H; try apply D.
  apply follows_chain; [follow|]. intros v. apply D.
Qed.

Ltac by_names :=
  repeat match goal with
  | IH : forall sc env env', same_names env env' -> _, H : same_names ?env ?env' |- _ =>
      progress (repeat rewrite (IH _ env env' H)); clear IH
  end; try reflexivity.
Lemma same_static_type : forall e sc env env', same_names env env' -> static_type N global T sc env e = static_type N global T sc env' e.
Proof.
  enough (H : (forall e sc env env', same_names env env' -> static_type N global T sc env e = static_type N global T sc env' e)
              /\ (forall s : stmt, True) /\ (forall i : init, True) /\ (forall c : condition, True)) by exact (proj1 H).
  apply syntax_induction; try (intros; exact I); intros; cbn [static_type]; by_names.
  - destruct (String.eqb _ _); [reflexivity|]. look_up H; reflexivity.
  - destruct f; try reflexivity. look_up H1; try reflexivity.
    destruct es as [|a [|b es]]; try reflexivity. apply Forall_inv in H0. rewrite (H0 sc env env' H1). reflexivity.
Qed.
Lemma same_arm_type : forall e other sc env env', same_names env env' -> arm_type N global T sc env e other = arm_type N global T sc env' e other.
Proof. intros e other sc env env' H. unfold arm_type. rewrite (same_static_type e sc env env' H), (same_static_type other sc env env' H). reflexivity. Qed.
Definition category_agrees (e : expr) : Prop := forall sc env env', same_names env env' ->
  static_category N global T sc env e = static_category N global T sc env' e.
Lemma same_static_category : forall e, category_agrees e.
Proof.
  enough (H : (forall e, category_agrees e /\ match e with EMember a _ => category_agrees a | _ => True end)
              /\ (forall s : stmt, True) /\ (forall i : init, True) /\ (forall c : condition, True)) by exact (fun e => proj1 (proj1 H e)).
  unfold category_agrees.
  apply syntax_induction; try (intros; exact I); intros;
    repeat match goal with H : _ /\ _ |- _ => let A := fresh "IH" in let B := fresh "Inner" in destruct H as [A B] end;
    (split; [|first [exact I | assumption]]); intros sc env env' SE; cbn [static_category];
    repeat match goal with |- context [static_type _ _ _ ?sc ?env ?a] => progress rewrite (same_static_type a sc env env' SE) end;
    by_names.
  - destruct (String.eqb _ _); [reflexivity|]. look_up SE; reflexivity.
  - destruct f; try reflexivity.
    + look_up SE; try reflexivity.
      destruct es as [|a [|b es]]; try reflexivity. apply Forall_inv in H0. rewrite (proj1 H0 sc env env' SE). reflexivity.
    + rewrite (Inner sc env env' SE). reflexivity.
Qed.
Lemma same_declared_type : forall sc env env' t i, same_names env env' ->
  declared_type N global T sc env t i = declared_type N global T sc env' t i.
Proof. intros sc env env' t i H. unfold declared_type. destruct t, i; try reflexivity. rewrite (same_static_type e sc env env' H). reflexivity. Qed.

(* Operands, each evaluated as before. *)
Definition same_operand (u u' : operand) : Prop :=
  kind u = kind u' /\ follows allowed near far (act u) (act u') /\ Forall2 (follows allowed near far) (spent u) (spent u').
Definition same_operands : list operand -> list operand -> Prop := Forall2 same_operand.
Definition same_trials : list (list (exec rv) * operand) -> list (list (exec rv) * operand) -> Prop :=
  Forall2 (fun u u' => Forall2 (follows allowed near far) (fst u) (fst u') /\ same_operand (snd u) (snd u')).
Lemma same_joined : forall X (P : X -> X -> Prop) xs xs' ys ys', Forall2 P xs xs' -> Forall2 P ys ys' -> Forall2 P (joined xs ys) (joined xs' ys').
Proof. intros X P xs xs' ys ys' F G. induction F; [exact G | constructor; assumption]. Qed.
Lemma same_spent : forall us us', same_operands us us' -> Forall2 (follows allowed near far) (all_spent us) (all_spent us').
Proof.
  intros us us' S. induction S as [|u u' us us' (_ & _ & X) S IH]; [constructor|]. cbn [all_spent]. apply same_joined; assumption.
Qed.
Lemma same_trials_after : forall o us us', same_operands us us' -> forall b b' a, Forall2 (follows allowed near far) b b' ->
  same_trials (trials_after o b a us) (trials_after o b' a us').
Proof.
  intros o us us' S. induction S as [|u u' us us' U S IH]; intros b b' a B; [constructor|]. cbn [trials_after]. cbv zeta.
  pose proof U as (E & _ & X). rewrite <- E. apply same_joined; [|apply IH, same_joined; assumption].
  assert (V : Forall2 (follows allowed near far) (joined b (if o then [] else all_spent us)) (joined b' (if o then [] else all_spent us'))).
  { apply same_joined; [exact B | destruct o; [constructor | apply same_spent, S]]. }
  assert (O1 : forall l l', Forall2 (follows allowed near far) l l' -> same_trials [(l, u)] [(l', u')])
    by (intros l l' L; constructor; [split; [exact L | exact U] | constructor]).
  destruct V as [|x x' l l' X' V]; destruct (kind u); try (constructor; fail);
    try (destruct a; [destruct o|]; try (constructor; fail)); apply O1; constructor; assumption.
Qed.
Lemma same_concerned : forall us us', same_operands us us' -> concerned us = concerned us' /\ changing us = changing us'.
Proof.
  intros us us' S. induction S as [|u u' us us' (E & _ & X) S [IH IH']]; [split; reflexivity|]. cbn [concerned changing].
  rewrite <- E, IH, IH'. split; [reflexivity|]. destruct X; reflexivity.
Qed.
Lemma same_interfere : forall us us', same_operands us us' -> interfere us = interfere us'.
Proof. intros us us' S. unfold interfere. destruct (same_concerned _ _ S) as [-> ->]. reflexivity. Qed.
Lemma follows_places_named : forall ms ms', Forall2 (follows allowed near far) ms ms' ->
  follows allowed near far (places_named ms) (places_named ms').
Proof.
  intros ms ms' F. induction F as [|m m' ms ms' M F IH]; [apply follows_ret|]. cbn [places_named]. apply follows_chain; [exact M|].
  intros r. destruct r; [apply follows_undefined | |]; (apply follows_chain; [exact IH | intros; apply follows_ret]).
Qed.
Lemma follows_store_now : follows allowed near far store_now store_now.
Proof. intros s. reflexivity. Qed.
Lemma follows_steady : forall ps M, follows allowed near far (steady ps M) (steady ps M).
Proof.
  intros ps M s. unfold steady. destruct (without ps M); [|reflexivity]. destruct (without ps (memory s)); [|reflexivity].
  destruct (heap_same _ _); reflexivity.
Qed.
Lemma follows_take_away : forall ps, follows allowed near far (take_away ps) (take_away ps).
Proof. intros ps s. unfold take_away. destruct (without ps (memory s)); reflexivity. Qed.
Lemma follows_read_whole : forall r, follows allowed near far (read_whole r) (read_whole r).
Proof. intros r s. unfold read_whole. destruct (readable _ r); reflexivity. Qed.
Lemma follows_watched : forall u u', same_operand u u' -> follows allowed near far (watched u) (watched u').
Proof.
  intros u u' (_ & M & X). unfold watched. apply follows_chain; [apply follows_store_now|]. intros M0.
  apply follows_chain; [exact M|]. intros r. apply follows_chain; [apply follows_places_named, X|]. intros ps.
  apply follows_chain; [apply follows_steady | intros _; apply follows_ret].
Qed.
Lemma follows_alone : forall ms ms' u u', Forall2 (follows allowed near far) ms ms' -> same_operand u u' ->
  follows allowed near far (alone ms u) (alone ms' u').
Proof.
  intros ms ms' u u' F M. unfold alone. pose proof (follows_places_named _ _ F) as P.
  destruct F; [apply follows_chain; [apply follows_watched, M | intros _; apply follows_ret]|].
  apply follows_chain; [exact P|]. intros ps. apply follows_chain; [apply follows_take_away|]. intros _.
  apply follows_chain; [apply follows_watched, M | intros r; apply follows_read_whole].
Qed.
Lemma follows_attempt : forall ms ms' u u', Forall2 (follows allowed near far) ms ms' -> same_operand u u' ->
  follows allowed near far (attempt ms u) (attempt ms' u').
Proof.
  intros ms ms' u u' F M. pose proof (follows_alone _ _ _ _ F M) as L.
  unfold attempt. destruct F; [|exact L]. destruct M as (_ & X & S).
  destruct S; [apply follows_chain; [exact X|intros; apply follows_ret]|exact L].
Qed.
Lemma same_trials_nth : forall us us' n, same_trials us us' -> match nth_error us n, nth_error us' n with
  | Some u, Some u' => Forall2 (follows allowed near far) (fst u) (fst u') /\ same_operand (snd u) (snd u')
  | None, None => True | _, _ => False end.
Proof. intros us us' n S. revert n. induction S as [|u u' us us' U S IH]; intros [|n]; cbn [nth_error]; [exact I | exact I | exact U | apply IH]. Qed.
Lemma follows_tried : forall A us us' (k k' : exec A), same_trials us us' -> follows allowed near far k k' ->
  follows allowed near far (tried refuse us k) (tried refuse us' k').
Proof.
  intros A us us' k k' S K s. unfold tried. pose proof (same_trials_nth _ _ (turn refuse (next s)) S) as X.
  destruct (nth_error us _) as [[ms m]|], (nth_error us' _) as [[ms' m']|]; try contradiction; [|exact (K s)].
  destruct X as [F M]. cbn [fst snd] in F, M. pose proof (follows_attempt _ _ _ _ F M s) as L.
  destruct (attempt ms m near s) as [[t r|t e| |]|]; [rewrite L; exact (K s) | destruct L as [L Y]; rewrite L; split; [reflexivity | exact Y]
    | rewrite L; reflexivity | rewrite L; reflexivity | exact I].
Qed.
Lemma follows_in_turn : forall A c us us' (k k' : list rv -> exec A), same_operands us us' -> (forall rs, follows allowed near far (k rs) (k' rs)) ->
  follows allowed near far (in_turn c us k) (in_turn c us' k').
Proof.
  intros A c us us' k k' S. revert k k'. induction S as [|u u' us us' U S IH]; intros k k' K; cbn [in_turn]; [apply K|].
  pose proof U as (E & X & _). rewrite <- E.
  apply follows_chain; [destruct c; [destruct (kind u)|]; try exact X; apply follows_watched, U | intros r; apply IH; intros rs; apply K].
Qed.
Lemma follows_spread : forall A (us us' : list operand) (k k' : list rv -> exec A) rs, same_operands us us' ->
  (forall rs, follows allowed near far (k rs) (k' rs)) -> follows allowed near far (spread us k rs) (spread us' k' rs).
Proof.
  intros A us us' k k' rs S. revert k k' rs. induction S as [|u u' us us' U S IH]; intros k k' [|r rs] K; cbn [spread];
    [apply K | apply follows_undefined | apply follows_undefined | apply IH; intros qs; apply K].
Qed.
Lemma same_free : forall o us us', same_operands us us' -> free o us = free o us'.
Proof. intros o us us' S. unfold free. destruct (same_spent _ _ S); reflexivity. Qed.
Lemma same_unsequenced : forall us us', same_operands us us' -> same_operands (map unsequenced us) (map unsequenced us').
Proof.
  intros us us' H. induction H as [|u u' us us' U H IH]; cbn [map]; constructor; [|exact IH].
  pose proof U as (E & X & M). unfold unsequenced. rewrite <- E. destruct (kind u); try exact U.
  split; [reflexivity | split; [exact (follows_watched _ _ U) | exact M]].
Qed.
Lemma same_operator_mode : forall env env' a b, same_names env env' ->
  calls_only T env a b = calls_only T env' a b.
Proof.
  intros env env' a b H. assert (Same : operator_locals env = operator_locals env').
  { unfold operator_locals. induction H as [|[x u] [x' u'] env env' [E U] H IH]; cbn [map]; [reflexivity|].
    cbn [fst snd] in E, U. subst x'. rewrite IH.
    destruct u, u'; cbn [same_binding] in U; try reflexivity; inversion U; reflexivity. }
  unfold calls_only. now rewrite Same.
Qed.
Lemma same_operator : forall calls us us', same_operands us us' ->
  same_operands (map (operator_operand calls) us) (map (operator_operand calls) us').
Proof.
  intros [|] us us' H; [|exact (same_unsequenced _ _ H)].
  induction H as [|u u' us us' U H IH]; cbn [map]; constructor; [|exact IH].
  pose proof U as (E & X & M). split; [exact E|]. split; [|exact M].
  cbn [operator_operand act]. apply follows_chain; [exact X|].
  intros r. apply follows_chain; [apply follows_read | intros; apply follows_ret].
Qed.
Definition same_placed (a b : nat * operand) : Prop := fst a = fst b /\ same_operand (snd a) (snd b).
Lemma follows_each : forall A p p' got (k k' : list (nat * rv) -> exec A), Forall2 same_placed p p' ->
  (forall got, follows allowed near far (k got) (k' got)) -> follows allowed near far (each p got k) (each p' got k').
Proof.
  intros A p p' got k k' F K. revert got. induction F as [|[i u] [i' u'] p p' [E U] F IH]; intros got; cbn [each]; [apply K|].
  cbn [fst snd] in E, U. subst i'. apply follows_chain; [exact (proj1 (proj2 U)) | intros r; apply IH].
Qed.
Lemma same_indexed : forall us us' i, same_operands us us' -> Forall2 same_placed (indexed i us) (indexed i us').
Proof.
  intros us us' i S. revert i. induction S as [|u u' us us' U S IH]; intros i; cbn [indexed]; constructor; [split; [reflexivity | exact U] | apply IH].
Qed.
Lemma same_taken_out : forall X (R : X -> X -> Prop) xs ys, Forall2 R xs ys -> forall i,
  match taken_out i xs, taken_out i ys with
  | Some (x, xs'), Some (y, ys') => R x y /\ Forall2 R xs' ys'
  | None, None => True
  | _, _ => False
  end.
Proof.
  intros X R xs ys F. induction F as [|x y xs ys H F IH]; intros [|i]; cbn [taken_out]; try exact I; [split; assumption|].
  specialize (IH i). destruct (taken_out i xs) as [[a l]|], (taken_out i ys) as [[b l']|]; try contradiction; [|exact I].
  destruct IH as [Hab Hl]. split; [exact Hab | constructor; assumption].
Qed.
Lemma same_ordered : forall X (R : X -> X -> Prop) m code xs ys, Forall2 R xs ys -> Forall2 R (ordered m code xs) (ordered m code ys).
Proof.
  intros X R m. induction m as [|m IH]; intros code xs ys F; cbn [ordered]; [constructor|].
  pose proof (same_taken_out X R xs ys F (code mod S m)) as Tk.
  destruct (taken_out _ xs) as [[a l]|], (taken_out _ ys) as [[b l']|]; try contradiction; [|constructor].
  destruct Tk as [Hab Hl]. constructor; [exact Hab | apply IH, Hl].
Qed.
Lemma follows_any_order : forall A code us us' (k k' : list rv -> exec A), same_operands us us' ->
  (forall rs, follows allowed near far (k rs) (k' rs)) -> follows allowed near far (in_any_order code us k) (in_any_order code us' k').
Proof.
  intros A code us us' k k' S K. unfold in_any_order. rewrite <- (Forall2_length S).
  apply follows_each; [apply same_ordered, same_indexed, S|].
  intros got. destruct (gathered _ _ got); [apply K | apply follows_undefined].
Qed.
Lemma follows_among : forall A o us us' (k k' : list rv -> exec A), same_operands us us' ->
  (forall rs, follows allowed near far (k rs) (k' rs)) -> follows allowed near far (among refuse o us k) (among refuse o us' k').
Proof.
  intros A o us us' k k' So K. unfold among. rewrite <- (same_free o _ _ So). destruct (free o us).
  - intros s. exact (follows_any_order A (turn refuse (next s)) us us' k k' So K (State (memory s) (S (next s)))).
  - apply follows_tried; [apply same_trials_after; [exact So | constructor] |].
    destruct (same_spent _ _ So); apply follows_in_turn; assumption.
Qed.
Lemma follows_operands : forall A o us us' (k k' : list rv -> exec A), same_operands us us' ->
  (forall rs, follows allowed near far (k rs) (k' rs)) -> follows allowed near far (operands refuse o us k) (operands refuse o us' k').
Proof.
  intros A o us us' k k' S K. unfold operands. rewrite <- (same_interfere _ _ S). destruct (interfere us); [|apply follows_in_turn; assumption].
  apply follows_among; [exact S|].
  intros rs. apply follows_spread; assumption.
Qed.

(* Argument lists. *)
Lemma follows_argument_list : forall (ev ev' : expr -> exec rv) es, Forall (fun e => follows allowed near far (ev e) (ev' e)) es ->
  follows allowed near far (argument_list refuse ev es) (argument_list refuse ev' es).
Proof.
  intros ev ev' es F. induction F as [|e es He F IH]; cbn [argument_list]; [apply follows_ret|].
  apply follows_chain; [exact He|]. intros r. apply follows_chain; [auto with runs|]. intros v. apply follows_chain; [exact IH | follow].
Qed.

Local Abbreviation eval := (eval N global layout refuse T).
Local Abbreviation exec_stmt := (exec_stmt N global layout refuse T).
Local Abbreviation init_value := (init_value N global layout refuse T).
Local Abbreviation test := (test N global layout refuse T).
Local Abbreviation closure := (closure N global layout refuse T).

(* What the induction over the syntax shows. *)
Definition evaluates (e : expr) : Prop := clean_expr e = true -> forall sc env env', same_names env env' ->
  follows allowed near far (eval call sc env e) (eval call' sc env' e).
Definition executes (s : stmt) : Prop := clean_stmt s = true -> forall sc kind current env env' k k',
  (forall x, current = Some x -> allowed x) -> same_names env env' -> continues k k' ->
  follows allowed near far (exec_stmt call sc kind current env s k) (exec_stmt call' sc kind current env' s k').
Definition initializes (i : init) : Prop := clean_init i = true -> forall sc env env' t, same_names env env' ->
  follows allowed near far (init_value call sc env t i) (init_value call' sc env' t i).
Definition tests (c : condition) : Prop := clean_condition c = true -> forall sc env env' k k', same_names env env' ->
  (forall env env' b, same_names env env' -> follows allowed near far (k env b) (k' env' b)) ->
  follows allowed near far (test call sc env c k) (test call' sc env' c k').
Definition body_of (e : expr) : Prop := match e with ELambda _ _ _ b => executes b | _ => True end.
(* A form of which the evaluator inspects the parts needs them too. *)
Definition expression (e : expr) : Prop :=
  evaluates e /\ body_of e /\ match e with EMember a _ | EArrow a _ | EMethod a _ _ _ => evaluates a | ECall _ es => Forall evaluates es | _ => True end.
Definition initializer (i : init) : Prop :=
  initializes i /\ match i with IEq e => expression e | IParen es => Forall evaluates es | _ => True end.
Definition condition_ (c : condition) : Prop := tests c /\ match c with CExpr e => evaluates e | _ => True end.

Lemma all_evaluate : forall es sc env env', Forall evaluates es -> forallb clean_expr es = true -> same_names env env' ->
  Forall (fun e => follows allowed near far (eval call sc env e) (eval call' sc env' e)) es.
Proof.
  intros es sc env env' F. induction F as [|e es He F IH]; intros C SE; [constructor|]. cbn [forallb] in C. apply andb_prop in C as [C1 C2].
  constructor; [apply He; assumption | apply IH; assumption].
Qed.
Lemma follows_object_named : forall e sc env env', same_names env env' ->
  follows allowed near far (object_named N global T sc env e) (object_named N global T sc env' e).
Proof.
  induction e; intros sc env env' SE; cbn [object_named]; try apply follows_undefined.
  - apply follows_variable, SE.
  - apply follows_chain; [apply IHe, SE|]. intros r. destruct (intern N _); follow.
  - destruct e2; try apply follows_undefined. apply follows_chain; [apply IHe1, SE|]. follow.
  - destruct u; try apply follows_undefined. apply follows_chain; [apply IHe, SE|]. follow.
Qed.
Lemma operand_follows : forall e sc env env' m m', same_names env env' -> follows allowed near far m m' ->
  same_operand (operand_of N global T sc env e m) (operand_of N global T sc env' e m').
Proof.
  intros e sc env env' m m' SE M. split; [reflexivity|]. split; [exact M|]. cbn [operand_of spent].
  induction (moved_names e) as [|x xs IH]; constructor; [apply follows_object_named, SE | exact IH].
Qed.
Lemma roles_follow : forall es sc env env', Forall evaluates es -> forallb clean_expr es = true -> same_names env env' ->
  same_operands (roles_in (drops_self env) (fun e => operand_of N global T sc env e (eval call sc env e)) es)
    (roles_in (drops_self env') (fun e => operand_of N global T sc env' e (eval call' sc env' e)) es).
Proof.
  intros es sc env env' F. induction F as [|e es He F IH]; intros C SE; [constructor|]. cbn [forallb] in C. apply andb_prop in C as [C1 C2].
  cbn [roles_in]. rewrite <- (same_drops env env' e SE). destruct (drops_self env e); [apply IH; assumption|].
  constructor; [apply operand_follows; [exact SE | apply He; assumption] | apply IH; assumption].
Qed.
Lemma initial_roles_follow : forall es sc env env', Forall evaluates es -> forallb clean_expr es = true -> same_names env env' ->
  same_operands (initial_roles (fun e => operand_of N global T sc env e (eval call sc env e)) es)
    (initial_roles (fun e => operand_of N global T sc env' e (eval call' sc env' e)) es).
Proof.
  intros es sc env env' F. induction F as [|e es He F IH]; intros C SE; [constructor|]. cbn [forallb] in C. apply andb_prop in C as [C1 C2].
  cbn [initial_roles]. constructor; [apply operand_follows; [exact SE | apply He; assumption] | apply IH; assumption].
Qed.
Lemma all_expressions : forall es, Forall expression es -> Forall evaluates es.
Proof. intros es F. eapply Forall_impl; [|exact F]. intros e H. apply H. Qed.

Lemma follows_closure : forall b sc kind ps args env env', executes b -> clean_stmt b = true -> same_names env env' ->
  follows allowed near far (closure call sc kind ps b env args) (closure call' sc kind ps b env' args).
Proof.
  intros b sc kind ps args env env' B C SE. apply follows_bind_params; [exact SE|]. intros e e' He.
  apply follows_chain; [|auto with runs]. apply B; [exact C | discriminate | exact He |]. intros ? ? ?. apply follows_ret.
Qed.
Lemma follows_inner : forall sc kind current env env' s, executes s -> clean_stmt s = true -> (forall x, current = Some x -> allowed x) ->
  same_names env env' -> follows allowed near far (exec_stmt call sc kind current env s (fun _ => ret CNext)) (exec_stmt call' sc kind current env' s (fun _ => ret CNext)).
Proof. intros sc kind current env env' s S C HO SE. apply S; [exact C | exact HO | exact SE | intros ? ? ?; apply follows_ret]. Qed.

Ltac split_clean :=
  repeat match goal with
  | H : _ && _ = true |- _ => let A := fresh "C" in let B := fresh "C" in apply andb_prop in H as [A B]
  end.
Ltac no_rule := try lazymatch goal with |- follows _ _ _ undefined undefined => apply follows_undefined end.
Ltac piece :=
  match goal with
  | IH : evaluates ?e |- follows _ _ _ (eval call ?sc ?env ?e) (eval call' ?sc ?env' ?e) => apply IH; assumption
  | IH : expression ?e |- follows _ _ _ (eval call ?sc ?env ?e) (eval call' ?sc ?env' ?e) => apply (proj1 IH); assumption
  | |- follows _ _ _ (closure call _ _ _ _ _ _) _ => apply follows_closure; assumption
  | |- follows _ _ _ (take_arm _ _ _ _) (take_arm _ _ _ _) => apply follows_take_arm
  | |- follows _ _ _ (then_ _ _) (then_ _ _) => apply follows_then
  | |- follows _ _ _ (repeat _ _ _) (repeat _ _ _) => apply (follows_repeat allowed near far nearer)
  end.
Ltac pieces := repeat (cbv beta iota zeta; first [assumption | solve [eauto 2 with runs] | piece | follow_step]).
Ltac begin_expression :=
  let C := fresh "C" in let SE := fresh "SE" in intros C sc env env' SE; cbn [clean_expr] in C; split_clean.
Ltac begin_statement :=
  let C := fresh "C" in let SE := fresh "SE" in let HO := fresh "HO" in let K := fresh "K" in
  intros C sc kind current env env' k k' HO SE K; cbn [clean_stmt clean_init clean_expr clean_condition] in C; split_clean.

Lemma visit_follows : forall es sc env env', Forall expression es -> forallb clean_expr es = true -> same_names env env' ->
  follows allowed near far (visit_call N global layout refuse T call sc env es) (visit_call N global layout refuse T call' sc env' es).
Proof.
  intros es sc env env' He C SE. unfold visit_call. destruct es as [|a fs]; no_rule.
  apply Forall_cons_iff in He as [Ha He]. cbn [forallb] in C. split_clean. apply follows_chain; [apply Ha; assumption|]. intros x.
  apply follows_visit_instances. clear Ha C0. revert C1. induction He as [|f fs Hf He IH]; intros C; [constructor|].
  cbn [forallb] in C. split_clean. specialize (IH C1).
  destruct f as [| | | | | | | | | | | | | | | | | | | |cs ps r b| |]; cbn [instances]; (constructor; [|exact IH]); try (intros ?; apply follows_undefined).
  destruct Hf as [_ [Hb _]]. cbn [body_of] in Hb. cbn [clean_expr] in C0. destruct (result_of N sc r) as [rk|]; intros p; [|apply follows_undefined].
  apply follows_closure; assumption.
Qed.
Lemma merge_follows : forall es sc env env', Forall expression es -> forallb clean_expr es = true -> same_names env env' ->
  follows allowed near far (merge_call N global layout refuse T call sc env es) (merge_call N global layout refuse T call' sc env' es).
Proof.
  intros es sc env env' He C SE. unfold merge_call. destruct es as [|a [|b [|o [|[] [|e es]]]]]; no_rule.
  apply Forall_cons_iff in He as [Ha He]. apply Forall_cons_iff in He as [Hb He]. apply Forall_cons_iff in He as [Ho He].
  apply Forall_inv in He. destruct He as [_ [Hl _]]. cbn [body_of] in Hl. cbn [forallb clean_expr] in C. split_clean.
  pieces. apply (follows_merge refuse allowed refusal others). intros p q. apply follows_chain; [apply follows_closure; assumption | auto with runs].
Qed.
Lemma units_follow : forall ms us us', same_operands us us' ->
  same_operands (prepared (value_unit refuse layout) ms us) (prepared (value_unit refuse layout) ms us').
Proof.
  intros ms us us' H. revert ms.
  induction H as [|u u' us us' U H IH]; intros [|m ms]; cbn [prepared]; constructor;
    first [exact U | exact H | apply IH | idtac].
  destruct U as (E & X & M). rewrite !unit_shape. split; [destruct m; cbn [value_unit NativeCxxUnits.unit_kind kind]; rewrite E; reflexivity|].
  split; [|exact M]. cbn [value_unit act].
  apply follows_chain; [exact X|]. intros r. destruct (pending_view m r); [apply follows_ret|]. destruct m; cbn [NativeCxxUnits.settle]; [apply follows_ret|].
  apply follows_chain; [apply follows_into; assumption | intros; apply follows_ret].
Qed.
Lemma follows_units : forall A modes us us' (k k' : list rv -> exec A), same_operands us us' ->
  (forall rs, follows allowed near far (k rs) (k' rs)) ->
  follows allowed near far (argument_units refuse layout modes us k) (argument_units refuse layout modes us' k').
Proof.
  intros A [ms|] us us' k k' H K; [rewrite !argument_units_order; cbv zeta | cbn [argument_units]; apply follows_operands; assumption].
  pose proof (units_follow ms _ _ H) as S.
  rewrite <- (same_interfere _ _ S). destruct (interfere _); [|apply follows_in_turn; assumption].
  intros s. refine (follows_any_order _ (turn refuse (next s)) _ _ _ _ S _ (State (memory s) (Datatypes.S (next s)))).
  intros rs. apply follows_spread; assumption.
Qed.

Lemma call_follows : forall f es, expression f -> Forall expression es -> evaluates (ECall f es).
Proof.
  intros f es [Hf [_ Ff]] He. begin_expression.
  assert (Args : forall modes, forall k k' : list rv -> exec rv, (forall rs, follows allowed near far (k rs) (k' rs)) ->
    follows allowed near far (argument_units refuse layout modes (roles_in (drops_self env) (fun e => operand_of N global T sc env e (eval call sc env e)) es) k)
      (argument_units refuse layout modes (roles_in (drops_self env') (fun e => operand_of N global T sc env' e (eval call' sc env' e)) es) k')).
  { intros modes k k' K. apply follows_units; [exact (roles_follow es sc env env' (all_expressions _ He) C1 SE) | exact K]. }
  assert (Kept : filter (fun e => negb (drops_self env e)) es =
                 filter (fun e => negb (drops_self env' e)) es)
    by (apply filter_ext_in; intros e _; rewrite (same_drops env env' e SE); reflexivity).
  destruct f as [| | | | | |x targs|o m|o m| | | | | | | | | | | | |i|o through c i]; try exact (follows_undefined _ _ _ _).
  - rewrite !eval_call. look_up SE; no_rule; [apply (Args None), A|].
    destruct (String.eqb x "std::visit"); [apply visit_follows; assumption|].
    destruct (String.eqb x "std::ranges::merge"); [apply merge_follows; assumption|].
    destruct (is_library x && negb (String.eqb x "std::string")).
    { apply follows_type_arguments; [exact SE|]. intros us. apply (Args None). auto with runs. }
    destruct (resolved N sc (TyName x targs)); no_rule. apply (Args None); intros rs; pieces.
  - rewrite !eval_method. cbn [clean_expr] in C0. apply follows_chain; [apply Ff; assumption|]. intros r. apply (Args None). auto with runs.
  - rewrite !eval_arrow_method. cbn [clean_expr] in C0. apply follows_chain; [apply Ff; assumption|].
    intros r. apply follows_chain; [auto with runs|]. intros q. apply (Args None). auto with runs.
  - rewrite !eval_function, <- Kept. apply (Args (modes_for (param_kinds T) i (filter (fun e => negb (drops_self env e)) es))). auto with runs.
  - rewrite !eval_member_function, <- Kept. cbn [clean_expr] in C0. apply follows_chain; [apply Ff; assumption|]. intros r.
    destruct through; [apply follows_chain; [auto with runs|]; intros q|]; apply (Args (modes_for (param_kinds T) i (filter (fun e => negb (drops_self env e)) es))); auto with runs.
Qed.

Lemma declaration_follows : forall t x i, initializer i -> executes (SDecl t x i).
Proof.
  intros t x i [Hi Ii]. begin_statement. rewrite !exec_declaration.
  assert (Plain : follows allowed near far (plain_declaration N global layout refuse T call sc env k t x i) (plain_declaration N global layout refuse T call' sc env' k' t x i)).
  { unfold plain_declaration. destruct (is_reference t).
    - destruct i; no_rule. cbn [clean_init] in C. apply follows_chain; [apply (proj1 Ii); assumption|].
      intros r. apply follows_declare; assumption.
    - rewrite <- (same_local_type sc env env' t SE). destruct (local_type N sc env t) as [u|]; [|apply follows_undefined].
      apply follows_chain; [apply Hi; assumption|]. intros v. apply follows_with_object. intros p. apply K.
      rewrite (same_declared_type sc env env' u i SE). apply same_plain; [exact I | exact SE]. }
  destruct i as [|e|es|es]; [exact Plain | | exact Plain | exact Plain].
  destruct e as [| | | | | | | | | | | | | | | | | | | |cs ps r body| |]; try exact Plain. clear Plain. destruct Ii as [_ [Hb _]]. cbn [body_of] in Hb. cbn [clean_init clean_expr] in C.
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
  assert (B : forall p, follows allowed near far (body p) (body' p)).
  { assert (Ka : continues (fun env => exec_stmt call sc kind current env a (fun _ => ret CNext)) (fun env => exec_stmt call' sc kind current env a (fun _ => ret CNext)))
      by (intros ? ? ?; apply follows_inner; assumption).
    intros p. unfold body, body', element_body. destruct xs as [|x [|y xs]]; [| apply follows_declare; assumption |]; apply follows_declare_names; assumption. }
  assert (O : forall r, follows allowed near far (ps <- elements r ; for_each ps body) (ps <- elements r ; for_each ps body'))
    by (intros r; apply follows_chain; [auto with runs | intros ps; apply follows_for_each, B]).
  assert (Forwards : follows allowed near far (forwards N global layout refuse T call sc env e body) (forwards N global layout refuse T call' sc env' e body')).
  { unfold forwards. cbv zeta. apply follows_chain; [apply He; assumption|]. intros [v|p|p]; [destruct v|..]; cbv beta iota;
      lazymatch goal with |- follows _ _ _ (with_cell _ _) _ => apply follows_cell; intros ? | _ => idtac end; apply O. }
  destruct e as [| | | | | | | | | |f es| | | | | | | | | | | |]; try exact Forwards. destruct f; try exact Forwards.
  destruct es as [|e [|e' es]]; try exact Forwards. cbn [on_reversed]. destruct (String.eqb _ "std::views::reverse"); [|exact Forwards].
  apply Forall_inv in Ie. cbn [clean_expr forallb] in C0. split_clean.
  apply follows_chain; [apply Ie; assumption|]. intros r. apply follows_chain; [auto with runs|]. intros ps. apply follows_for_each, B.
Qed.
Lemma switch_follows : forall e gs, expression e -> Forall (fun g => executes (snd g)) gs -> executes (SSwitch e gs).
Proof.
  intros e gs [He _] Hg. begin_statement. rewrite !exec_switch.
  apply follows_chain; [apply He; assumption|]. intros r. apply follows_chain; [auto with runs|]. intros v.
  apply follows_then; [|apply K, SE]. apply follows_switch. clear C0. unfold same_groups.
  induction Hg as [|[ls a] gs Ha Hg IH]; [constructor|]. cbn [forallb snd switch_groups] in *. split_clean.
  constructor; [|apply IH; assumption]. split; [reflexivity|]. apply follows_inner; assumption.
Qed.
Lemma try_follows : forall a hs, executes a -> Forall (fun h => executes (snd h)) hs -> executes (STry a hs).
Proof.
  intros a hs Ha Hh. begin_statement. rewrite !exec_try. apply follows_then; [|apply K, SE].
  apply follows_catching; [apply follows_inner; assumption|]. intros ex Ok. clear C0.
  induction Hh as [|[t h] hs Hs Hh IH]; [exact I|]. cbn [forallb snd handler] in *. split_clean.
  destruct (catches t ex); [|apply IH; assumption]. apply follows_inner; try assumption. intros y E. injection E as <-. exact Ok.
Qed.
Lemma return_follows : forall o, held expression o -> executes (SReturn o).
Proof.
  intros [e|] H; begin_statement; [|apply follows_ret]. destruct H as [He _]. rewrite !exec_return.
  assert (Plain : follows allowed near far (r <- eval call sc env e ; finish layout refuse kind r) (r <- eval call' sc env' e ; finish layout refuse kind r))
    by (apply follows_chain; [apply He; assumption | auto with runs]).
  destruct e; try exact Plain. destruct kind; [|exact Plain]. look_up SE; try exact Plain.
  apply follows_chain; [auto with runs|]. intros v. apply follows_chain; [auto with runs | follow].
Qed.
Lemma throw_follows : forall o, executes (SThrow o).
Proof.
  intros [e|]; begin_statement.
  - destruct e as [| | | | | | | | | | |c es| | | | | | | | | | |]; try exact (follows_undefined _ _ _ _).
    destruct c; try exact (follows_undefined _ _ _ _). destruct es; [|exact (follows_undefined _ _ _ _)].
    apply follows_raise, others. cbn [clean_stmt] in C. apply negb_true_iff in C. exact C.
  - change (follows allowed near far (match current with Some e => raise e | None => undefined end : exec control) (match current with Some e => raise e | None => undefined end : exec control)).
    destruct current; [apply follows_raise, HO; reflexivity | apply follows_undefined].
Qed.
Lemma using_follows : forall x t, executes (SUsing x t).
Proof.
  intros x t. begin_statement.
  change (follows allowed near far
    (match declared_like t with Some y => match assoc y env with Some (BObj _ p) | Some (BRef _ p) => k ((x, BTypeOf p) :: env)%list | _ => undefined end
     | None => match resolved N sc t with Some u => k ((x, BType u) :: env)%list | None => undefined end end)
    (match declared_like t with Some y => match assoc y env' with Some (BObj _ p) | Some (BRef _ p) => k' ((x, BTypeOf p) :: env')%list | _ => undefined end
     | None => match resolved N sc t with Some u => k' ((x, BType u) :: env')%list | None => undefined end end)).
  destruct (declared_like t) as [y|]; [look_up SE; no_rule | destruct (resolved N sc t); no_rule]; apply K, same_plain; first [exact I | exact SE].
Qed.

Lemma conditional_follows : forall c a b, expression c -> expression a -> expression b -> evaluates (ECond c a b).
Proof.
  intros c a b [Hc _] [Ha _] [Hb _]. begin_expression. rewrite !eval_conditional. cbv zeta.
  rewrite <- !(same_arm_type _ _ sc env env' SE), <- !(same_static_category _ sc env env' SE). pieces.
Qed.

(* A part's clauses that its own form does not need. *)
Ltac simple_form := split; [begin_expression | split; [exact I | exact I]].
Theorem syntax_follows : (forall e, expression e) /\ (forall s, executes s) /\ (forall i, initializer i) /\ (forall c, condition_ c).
Proof.
  apply syntax_induction.
  - intros z s. simple_form. apply follows_chain; [auto with runs | follow].
  - intros b. simple_form. apply follows_ret.
  - intros s. simple_form. apply follows_chain; [apply (follows_acquire refuse allowed refusal) | intros _; apply follows_ret].
  - intros z. simple_form. apply follows_ret.
  - simple_form. apply follows_ret.
  - simple_form. change (follows allowed near far
      (match this_place env with Some p => ret (RVal (VPtr (Some p))) | None => undefined end : exec rv)
      (match this_place env' with Some p => ret (RVal (VPtr (Some p))) | None => undefined end : exec rv)).
    rewrite (same_this _ _ SE). follow.
  - intros x ts. simple_form. rewrite !eval_name. destruct (String.eqb x "std::is_same_v"); [|apply follows_variable; exact SE].
    destruct ts as [|[a [|u us]| | | | | | | | ] [|b [|c ts]]]; no_rule. look_up SE; no_rule. destruct (resolved N sc b); no_rule. follow.
  - intros a f [Ha _]. split; [begin_expression; rewrite !eval_member; pieces | split; [exact I | exact Ha]].
  - intros a f [Ha _]. split; [begin_expression; rewrite !eval_arrow; pieces | split; [exact I | exact Ha]].
  - intros a b Ha Hb. simple_form. rewrite !eval_index. pieces.
  - intros f es Hf He. split; [exact (call_follows f es Hf He) | split; [exact I | exact (all_expressions es He)]].
  - intros t es He. simple_form. rewrite !eval_braced. destruct (resolved N sc t); [|apply follows_undefined].
    apply follows_operands; [exact (roles_follow es sc env env' (all_expressions _ He) C SE) | intros rs; pieces].
  - intros es He. simple_form. rewrite !eval_list. apply follows_chain; [|follow].
    apply follows_argument_list. exact (all_evaluate _ sc env env' (all_expressions _ He) C SE).
  - intros o a Ha. simple_form. rewrite !eval_unary. pieces.
  - intros o a b Ha Hb. simple_form. rewrite !eval_binary. cbv zeta.
    assert (S : same_operands [operand_of N global T sc env a (eval call sc env a); operand_of N global T sc env b (eval call sc env b)]
                  [operand_of N global T sc env' a (eval call' sc env' a); operand_of N global T sc env' b (eval call' sc env' b)]).
    { constructor; [apply operand_follows; [exact SE | apply (proj1 Ha); assumption]|].
      constructor; [apply operand_follows; [exact SE | apply (proj1 Hb); assumption] | constructor]. }
    rewrite <- (same_interfere _ _ S), <- (same_operator_mode _ _ a b SE).
    destruct o; cbv iota; try (destruct (interfere _); [apply follows_operands; [exact (same_operator _ _ _ S) | intros [|r [|q [|r' rs]]]]|]); pieces.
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
  - intros t xs e He. begin_statement. apply follows_chain; [apply He; assumption | intros r; apply follows_declare_names; assumption].
  - exact using_follows.
  - begin_statement. apply K, SE.
  - exact return_follows.
  - intros es He. begin_statement. rewrite !exec_return_list. destruct kind; [|apply follows_undefined].
    apply follows_chain; [|follow]. apply follows_argument_list. exact (all_evaluate _ sc env env' (all_expressions _ He) C SE).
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
    change (follows allowed near far
      (if aggregate T t 0 then of_option (fresh layout 8 t) else undefined) (if aggregate T t 0 then of_option (fresh layout 8 t) else undefined)).
    destruct (aggregate T t 0); follow.
  - intros e He. split; [|exact He]. intros C sc env env' t SE. apply follows_chain; [apply He; assumption | auto with runs].
  - intros es He. split; [|exact (all_expressions es He)]. intros C sc env env' t SE.
    apply (follows_operands value); [exact (initial_roles_follow es sc env env' (all_expressions _ He) C SE) | auto with runs].
  - intros es He. split; [|exact I]. intros C sc env env' t SE.
    apply (follows_operands value); [exact (initial_roles_follow es sc env env' (all_expressions _ He) C SE) | auto with runs].
  - intros e [He _]. split; [|exact He]. intros C sc env env' k k' SE K.
    apply follows_chain; [apply He; assumption|]. intros r. apply follows_chain; [auto with runs | intros b; apply K, SE].
  - intros t x e [He _]. split; [|exact I]. intros C sc env env' k k' SE K.
    rewrite !test_declaration. apply follows_chain; [apply He; assumption|]. intros r. apply follows_declare; [exact SE|]. intros i i' Hi.
    pose proof Hi as Hj. destruct Hj as [|[y b] [y' b'] i i' [E B] Hj]; [apply follows_undefined|]. cbn [fst snd] in E, B. subst y'.
    destruct b, b'; cbn [same_binding] in B; try contradiction; try discriminate B; try apply follows_undefined;
      injection B as; subst; (apply follows_chain; [auto with runs | intros b; apply K, Hi]).
Qed.

(* Whole functions. *)
Lemma evaluation_follows : forall e sc env env', clean_expr e = true -> same_names env env' -> follows allowed near far (eval call sc env e) (eval call' sc env' e).
Proof. intros e sc env env' C SE. exact (proj1 (proj1 syntax_follows e) C sc env env' SE). Qed.
Lemma initialization_follows : forall i sc env env' t, clean_init i = true -> same_names env env' ->
  follows allowed near far (init_value call sc env t i) (init_value call' sc env' t i).
Proof. intros i sc env env' t C SE. exact (proj1 (proj1 (proj2 (proj2 syntax_follows)) i) C sc env env' t SE). Qed.
Lemma execution_follows : forall s sc kind env env', clean_stmt s = true -> same_names env env' ->
  follows allowed near far (exec_stmt call sc kind None env s (fun _ => ret CNext)) (exec_stmt call' sc kind None env' s (fun _ => ret CNext)).
Proof. intros s sc kind env env' C SE. apply follows_inner; [apply (proj1 (proj2 syntax_follows)) | exact C | discriminate | exact SE]. Qed.

Local Abbreviation complete := (complete N global layout refuse T).
Local Abbreviation init_members := (init_members N global layout refuse T).
Lemma follows_complete : forall A sc f args (k k' : list rv -> exec A), forallb clean_default (fn_defaults f) = true ->
  (forall rs, follows allowed near far (k rs) (k' rs)) -> follows allowed near far (complete call sc f args k) (complete call' sc f args k').
Proof.
  intros A sc f args k k' C. unfold NativeCxxSemantics.complete. revert args k k'. induction (fn_defaults f) as [|d ds IH]; intros [|a args] k k' K.
  - apply K.
  - apply follows_undefined.
  - cbn [forallb] in C. apply andb_prop in C as [C1 C2]. destruct d as [e|]; [|apply follows_undefined].
    apply follows_chain; [apply evaluation_follows; [exact C1 | constructor]|]. intros r. apply (IH C2 [] (fun rs => k (r :: rs)) (fun rs => k' (r :: rs))). intros rs. apply K.
  - cbn [forallb] in C. apply andb_prop in C as [C1 C2]. destruct d; apply (IH C2 args (fun rs => k (a :: rs)) (fun rs => k' (a :: rs))); intros rs; apply K.
Qed.
Lemma clean_member : forall inits x i, forallb (fun i => clean_init (snd i)) inits = true -> assoc x inits = Some i -> clean_init i = true.
Proof.
  intros inits x i C. induction inits as [|[y j] inits IH]; cbn [assoc forallb snd] in *; [discriminate|]. apply andb_prop in C as [C1 C2].
  destruct (String.eqb _ _); intros E; [injection E as <-; exact C1 | exact (IH C2 E)].
Qed.
Lemma follows_init_members : forall sc env env' this inits fields, same_names env env' ->
  forallb (fun i => clean_init (snd i)) inits = true -> forallb (fun x => clean_init (fld_init x)) fields = true ->
  follows allowed near far (init_members call sc env this inits fields) (init_members call' sc env' this inits fields).
Proof.
  intros sc env env' this inits fields SE Ci. induction fields as [|f fields IH]; intros Cf; cbn [NativeCxxSemantics.init_members]; [apply follows_ret|].
  cbn [forallb] in Cf. apply andb_prop in Cf as [C1 C2].
  destruct (intern N (fld_name f)); [|apply follows_undefined]. destruct (resolved N sc (fld_type f)); [|apply follows_undefined].
  apply follows_chain; [|intros v; apply follows_chain; [auto with runs | intros _; exact (IH C2)]].
  destruct (assoc (fld_name f) inits) as [i|] eqn:A; [|apply initialization_follows; [exact C1 | constructor]].
  pose proof (clean_member _ _ _ Ci A) as C. destruct (is_reference (fld_type f)); [|apply initialization_follows; [exact C | exact SE]].
  destruct i as [| |es|]; try apply follows_undefined. destruct es as [|e [|e' es]]; try apply follows_undefined.
  cbn [clean_init forallb] in C. apply andb_prop in C as [C _]. apply follows_chain; [apply evaluation_follows; assumption | follow].
Qed.

Theorem follows_run_function : forall f args, clean_function N f = true ->
  follows allowed near far (run_function N global layout refuse T call f args) (run_function N global layout refuse T call' f args).
Proof.
  intros f args C. unfold clean_function in C. split_clean. unfold run_function. cbv zeta.
  destruct (fn_body f) as [body|].
  2: { destruct (fn_noexcept f); try apply follows_quiet;
       repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; follow. }
  destruct (kind_of N (scope_of f) (fn_return f)) as [kind|]; [|apply follows_undefined].
  assert (Run : forall env args, same_names env env -> follows allowed near far
    (complete call (scope_of f) f args (fun args => bind_params N layout refuse (scope_of f) (fn_params f) args env (fun env =>
       c <- exec_stmt call (scope_of f) kind None env body (fun _ => ret CNext) ; returned kind c)))
    (complete call' (scope_of f) f args (fun args => bind_params N layout refuse (scope_of f) (fn_params f) args env (fun env =>
       c <- exec_stmt call' (scope_of f) kind None env body (fun _ => ret CNext) ; returned kind c)))).
  { intros env bs SE. apply follows_complete; [assumption|]. intros rs. apply follows_bind_params; [exact SE|]. intros e e' He.
    apply follows_chain; [apply execution_follows; assumption | auto with runs]. }
  assert (This : forall p, same_names [("this"%string, BRef RAny p)] [("this"%string, BRef RAny p)]) by (intros p; apply same_plain; [exact I | constructor]).
  assert (All : forall m m' : exec rv, follows allowed near far m m' -> follows allowed near far (if fn_noexcept f then quiet m else m) (if fn_noexcept f then quiet m' else m'))
    by (intros m m' M; destruct (fn_noexcept f); [apply follows_quiet, M | exact M]).
  apply All. destruct (_ || _); [apply Run; constructor|]. destruct (String.eqb (fn_name f) _).
  - destruct (intern N (fn_class f)); [|apply follows_undefined]. apply follows_complete; [assumption|]. intros rs. apply follows_cell. intros this.
    apply follows_bind_params; [apply This|]. intros e e' He. apply follows_chain; [apply follows_init_members; assumption|]. intros _.
    apply follows_chain; [apply execution_follows; assumption|]. intros c. apply follows_chain; [auto with runs | follow].
  - destruct args as [|this args]; [apply follows_undefined|]. apply follows_located. intros p. apply Run, This.
Qed.
End Program.

(* Keep the loop body shared for all object and temporary forms of a range. *)
Lemma follows_range_over : forall allowed near far r b b',
  (forall p, follows allowed near far (b p) (b' p)) ->
  follows allowed near far (range_over r b) (range_over r b').
Proof.
  intros allowed near far r b b' B.
  assert (O : forall x, follows allowed near far (ps <- elements x ; for_each ps b) (ps <- elements x ; for_each ps b'))
    by (intros x; apply follows_chain; [apply follows_elements | intros ps; apply follows_for_each, B]).
  destruct r as [v|p|p]; [destruct v|..]; cbn [range_over];
    first [apply O | apply follows_cell; intros q; apply O].
Qed.

(* Two runs of a piece of evaluated code, down to the calls they make. *)
#[export] Hint Resolve follows_call_member follows_truth follows_dereference follows_arrow
  follows_field_access follows_index_any follows_map_method follows_library_method follows_construct follows_constructed
  follows_library_function follows_finish follows_returned : runs.
Ltac code_step :=
  lazymatch goal with
  | |- follows _ _ _ (among _ _ _ _) _ =>
    apply follows_among; [unfold same_operands | intros ?]
  | |- Forall2 _ _ _ => constructor
  | |- same_operand _ _ _ _ _ => unfold same_operand; cbn [kind act spent]; split; [reflexivity|split]
  | |- follows _ _ _ (bind_reference _ _ _ _ _) _ => apply follows_reference; [assumption | assumption | intros ?]
  | |- follows _ _ _ (then_ _ _) _ => apply follows_then
  | |- follows _ _ _ (range_over _ _) _ => apply follows_range_over; intros ?
  | |- follows _ _ _ (for_each _ _) _ => apply follows_for_each; intros ?
  | |- follows _ _ _ (repeat _ _ _) _ => apply follows_repeat; [assumption | ..]
  | |- follows _ _ _ (destroying _ _) _ => apply follows_destroying
  | |- follows _ _ _ (take_arm _ _ _ _) _ => apply follows_take_arm
  end.
Ltac follow_code := repeat (cbv beta iota zeta; first [assumption | solve [eauto 3 with runs] | code_step | follow_step]).

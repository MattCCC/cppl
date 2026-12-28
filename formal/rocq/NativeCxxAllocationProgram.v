(* Storage failures escape the checker. A handler for any such failure
   would invalidate this comparison, as it could change the result on
   just one platform. Inspect every handler, including in lambdas,
   default arguments and member initializers. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxOperands NativeCxxSemantics NativeCxxInduction NativeCxxEquations
  NativeCxxAllocationAgreement NativeCxxAllocationLibrary NativeCxxAllocationControl.
Import ListNotations.
Local Open Scope exec_scope.

Definition propagates (t : option cty) : bool :=
  match t with
  | None => false
  | Some t =>
    (fix check u := match u with
     | TyConst v | TyRef v => check v
     | TyName c _ => negb (storage_failure (exception_named c))
     | _ => true end) t
  end.

Lemma caught_exception : forall t e, propagates t = true -> catches t e = true ->
  storage_failure e = false.
Proof.
  intros [t|] e; [|discriminate]. unfold propagates, catches.
  induction t; cbn; try discriminate; try assumption.
  destruct (exception_named _), e; cbn; intros; congruence.
Qed.

Fixpoint escapes_expr (e : expr) : bool :=
  match e with
  | EMember a _ | EArrow a _ | EUn _ a | ECast _ a | EExpand a | EMethod a _ _ _ => escapes_expr a
  | EIndex a b | EBin _ a b | EAssign a b | EOpAssign _ a b => escapes_expr a && escapes_expr b
  | ECall f es => escapes_expr f && forallb escapes_expr es
  | EBraced _ es | EList es => forallb escapes_expr es
  | ECond c a b => escapes_expr c && escapes_expr a && escapes_expr b
  | ELambda _ _ _ b => escapes_stmt b
  | _ => true
  end
with escapes_stmt (s : stmt) : bool :=
  match s with
  | SSeq a b => escapes_stmt a && escapes_stmt b
  | SBlock a => escapes_stmt a
  | SExpr e => escapes_expr e
  | SDecl _ _ i => escapes_init i
  | SBind _ _ e => escapes_expr e
  | SReturn (Some e) => escapes_expr e
  | SReturnList es => forallb escapes_expr es
  | SIf _ f c a b => escapes_stmt f && escapes_condition c && escapes_stmt a && escapes_stmt b
  | SWhile c a => escapes_condition c && escapes_stmt a
  | SFor f c e a => escapes_stmt f && escapes_expr c && escapes_expr e && escapes_stmt a
  | SForRange _ _ e a => escapes_expr e && escapes_stmt a
  | SSwitch e gs => escapes_expr e && forallb (fun g => escapes_stmt (snd g)) gs
  | STry a hs => escapes_stmt a && forallb (fun h => propagates (fst h) && escapes_stmt (snd h)) hs
  | _ => true
  end
with escapes_init (i : init) : bool :=
  match i with INone => true | IEq e => escapes_expr e | IParen es | IBrace es => forallb escapes_expr es end
with escapes_condition (c : condition) : bool :=
  match c with CExpr e => escapes_expr e | CDecl _ _ e => escapes_expr e end.
Definition escapes_default (o : option expr) : bool := match o with Some e => escapes_expr e | None => true end.
Definition escapes_function (N : names) (f : func) : bool :=
  match fn_body f with Some b => escapes_stmt b | None => true end && forallb escapes_default (fn_defaults f)
  && forallb (fun i => escapes_init (snd i)) (fn_inits f)
  && forallb (fun x => escapes_init (fld_init x)) (fields_of_class N (fn_class f)).

(* A destructor runs at normal exit and during unwinding. A second
   exception terminates execution, and cannot resume a caller. *)
Lemma agree_destroying : forall A d last last' (m m' : exec A),
  agrees d last last' -> agrees d m m' ->
  agrees d (destroying last m) (destroying last' m').
Proof.
  intros A d last last' m m' D H s. unfold destroying.
  destruct (H s) as [->|[X|Y]].
  - destruct (m' d s) as [[t a|t e| |]|]; try solve [left; reflexivity];
      destruct (D t) as [->|[Bad|Bad]]; try solve [left; reflexivity].
    all: first [right; left; destruct (last d t) as [[]|]; first [exfalso; exact Bad | exact I]
               |right; right; destruct (last' d t) as [[]|]; first [exfalso; exact Bad | exact I]].
  - right; left. destruct (m d s) as [[|t e| |]|]; try exact X; try (exfalso; exact X).
    destruct (last d t) as [[]|]; first [exact X | exact I].
  - right; right. destruct (m' d s) as [[|t e| |]|]; try exact Y; try (exfalso; exact Y).
    destruct (last' d t) as [[]|]; first [exact Y | exact I].
Qed.

(* This syntax induction follows NativeCxxProgramDepth. Here both
   evaluations have equal depth, but each operation runs with its own
   platform. In particular a successful operand trial may have queried
   a later allocator entry than the committing evaluation has reached. *)
Set Default Proof Using "All".
Section Program.

Variables left_alloc right_alloc : platform.
Hypothesis turns : forall n, turn right_alloc n = turn left_alloc n.
Variable depth : nat.
Variable N : names.
Variable global : string -> option value.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable T : tables.
Variables call call' : positive -> list rv -> exec rv.
Hypothesis calls : forall i args, agrees depth (call i args) (call' i args).
Hint Resolve calls : pairs.

Ltac close := pair_up; auto with pairs.

Lemma agree_call_member : forall c i o args, agrees depth (call_member call c i o args) (call_member call' c i o args).
Proof. intros c i o args. unfold call_member. pair_up. Qed.
Hint Resolve agree_call_member : pairs.
Lemma agree_truth : forall us r, agrees depth (truth call us r) (truth call' us r).
Proof. intros us r. unfold truth. pair_up. Qed.
Lemma agree_dereference : forall us r, agrees depth (dereference call us r) (dereference call' us r).
Proof. intros us r. unfold dereference. pair_up. Qed.
Lemma agree_arrow : forall us r, agrees depth (arrow call us r) (arrow call' us r).
Proof. intros us r. unfold arrow. pair_up. Qed.
Hint Resolve agree_truth agree_dereference agree_arrow : pairs.
Lemma agree_map_order : forall us o, orders depth (map_order call us o) (map_order call' us o).
Proof. intros us o a b. unfold map_order. destruct o; [pair_up | apply orders_natural]. Qed.
Hint Resolve agree_map_order : pairs.
Lemma agree_with_order : forall A us p (k k' : precedes -> exec A),
  (forall less less', orders depth less less' -> agrees depth (k less) (k' less')) ->
  agrees depth (with_order call us p k) (with_order call' us p k').
Proof. intros A us p k k' K. unfold with_order. apply agree_chain; [pair_up|]. intros m. apply K, agree_map_order. Qed.
Lemma agree_map_compare : forall us c, orders_at depth (map_compare call us c) (map_compare call' us c).
Proof. intros us c a b. unfold map_compare. pair_up. Qed.
Lemma agree_index_any : forall us r i, agrees depth (index_any layout left_alloc call us r i) (index_any layout right_alloc call' us r i).
Proof.
  intros us r i. unfold index_any. pair_up;
    first [apply agree_with_order; intros; auto with pairs
    | apply agree_compared_emplace; solve [apply agree_map_compare|auto|pair_up]].
Qed.
Lemma agree_by_order : forall A us p (k k' : precedes_at -> exec A) (m m' : precedes -> exec A),
  (forall less less', orders_at depth less less' -> agrees depth (k less) (k' less')) ->
  (forall less less', orders depth less less' -> agrees depth (m less) (m' less')) ->
  agrees depth (by_order call us p k m) (by_order call' us p k' m').
Proof.
  intros A us p k k' m m' K M. unfold by_order. apply agree_chain; [pair_up|]. intros x.
  destruct (fst (fst (fst x))); [apply K, agree_map_compare | apply M, agree_map_order].
Qed.
Lemma agree_compared_method : forall less less' m p args, orders_at depth less less' ->
  agrees depth (compared_method layout left_alloc less m p args) (compared_method layout right_alloc less' m p args).
Proof.
  intros less less' m p args O. unfold compared_method.
  destruct args as [|a [|b [|c [|d args]]]]; pair_up;
    first [apply agree_compared_find | apply agree_compared_emplace]; auto; pair_up.
Qed.
Lemma agree_map_method : forall us m r args, agrees depth (map_method layout left_alloc call us m r args) (map_method layout right_alloc call' us m r args).
Proof.
  intros us m r args. unfold map_method. apply agree_located. intros p. apply agree_by_order.
  - intros less less' O. apply agree_compared_method, O.
  - intros less less' O.
    destruct args as [|a [|b [|c [|d args]]]]; pair_up; apply agree_map_emplace; auto; pair_up.
Qed.
Hint Resolve agree_index_any agree_map_method : pairs.
Lemma agree_library_method : forall us m r args, agrees depth (library_method layout left_alloc call us m r args) (library_method layout right_alloc call' us m r args).
Proof. intros us m r args. unfold library_method. pair_up. Qed.
Hint Resolve agree_library_method : pairs.
Lemma agree_visit_instances : forall fs fs' r, Forall2 (fun f f' => forall p, agrees depth (f p) (f' p)) fs fs' ->
  agrees depth (visit_instances fs r) (visit_instances fs' r).
Proof.
  intros fs fs' r F. unfold visit_instances. apply agree_located. intros p. apply agree_chain; [pair_up|]. intros v. destruct v; try apply same_execution.
  assert (G : match nth_error fs i, nth_error fs' i with Some f, Some f' => forall p, agrees depth (f p) (f' p) | None, None => True | _, _ => False end).
  { clear -F. revert i. induction F as [|f f' fs fs' H F IH]; intros [|i]; cbn [nth_error]; [exact I | exact I | exact H | apply IH]. }
  destruct (nth_error fs i), (nth_error fs' i); try contradiction; [|apply same_execution]. apply agree_chain; [pair_up|]. intros q. apply G.
Qed.
Definition obtained E := fix go (rs : list rv) : exec (list value) := match rs with
  | [] => ret []
  | r :: rs => v <- obtain E r ; vs <- go rs ; ret (v :: vs)%list end.
Lemma agree_obtained : forall args, agrees depth (obtained left_alloc args) (obtained right_alloc args).
Proof.
  induction args as [|r args IH]; [apply same_execution|]. unfold obtained in *. cbn.
  apply agree_chain; [apply agree_obtain|]. intros v. apply agree_chain; [exact IH | intros vs; apply same_execution].
Qed.
Lemma agree_construct : forall t b args, agrees depth (construct layout left_alloc t b args) (construct layout right_alloc t b args).
Proof.
  intros t b args. unfold construct. destruct args as [|x [|y args]]; [pair_up | pair_up |].
  apply agree_chain; [exact (agree_obtained (x :: y :: args)) | auto with pairs].
Qed.
Lemma agree_constructed : forall t b args, agrees depth (constructed layout left_alloc T t b args) (constructed layout right_alloc T t b args).
Proof. intros t b args. unfold constructed. destruct (aggregate T t _); [apply agree_construct | pair_up]. Qed.
Lemma agree_library_function : forall f ts args, agrees depth (library_function layout left_alloc f ts args) (library_function layout right_alloc f ts args).
Proof.
  intros f ts args. unfold library_function. destruct args as [|a [|b [|c [|d args]]]]; cbv zeta; pair_up.
Qed.
Lemma agree_finish : forall k r, agrees depth (finish layout left_alloc k r) (finish layout right_alloc k r).
Proof. intros k r. unfold finish. pair_up. Qed.
Hint Resolve agree_construct agree_constructed agree_library_function agree_finish : pairs.
Lemma agree_take_arm : forall rule copy m m', agrees depth m m' -> agrees depth (take_arm left_alloc rule copy m) (take_arm right_alloc rule copy m').
Proof. intros rule copy m m' M. unfold take_arm. pair_up. Qed.

(* Names: two environments differ only in what their lambdas call. *)
Definition same_binding (b b' : binding) : Prop :=
  match b, b' with
  | BFun g, BFun g' => forall args, agrees depth (g args) (g' args)
  | _, _ => b = b'
  end.
Definition same_names (env env' : environment) : Prop :=
  Forall2 (fun x x' => fst x = fst x' /\ same_binding (snd x) (snd x')) env env'.
Definition continues {A} (k k' : environment -> exec A) : Prop := forall env env', same_names env env' -> agrees depth (k env) (k' env').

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

Lemma agree_declare : forall A sc t x r env env' (k k' : environment -> exec A), same_names env env' -> continues k k' ->
  agrees depth (declare N layout left_alloc sc t x r env k) (declare N layout right_alloc sc t x r env' k').
Proof.
  intros A sc t x r env env' k k' H K. unfold declare. destruct (resolved N sc t) as [u|]; [|pair_up].
  destruct (is_reference t).
  - apply agree_reference. intros p. apply K, same_plain; [exact I | exact H].
  - cbv zeta.
    assert (B : forall r0, agrees depth
      (chain (into left_alloc layout u r0) (fun v => with_cell v (fun p => k ((x, BObj u p) :: env)%list)))
      (chain (into right_alloc layout u r0) (fun v => with_cell v (fun p => k' ((x, BObj u p) :: env')%list)))).
    { intros r0. apply agree_chain; [pair_up|]. intros v. apply agree_cell. intros p. apply K, same_plain; [exact I | exact H]. }
    destruct u; try apply B. apply agree_spanned. exact B.
Qed.
Lemma agree_bind_names : forall A xs ps env env' (k k' : environment -> exec A), same_names env env' -> continues k k' ->
  agrees depth (bind_names xs ps env k) (bind_names xs ps env' k').
Proof.
  intros A xs. induction xs as [|x xs IH]; intros [|p ps] env env' k k' H K; cbn [bind_names]; [apply K, H | pair_up | pair_up |].
  apply IH; [apply same_plain; [exact I | exact H] | exact K].
Qed.
Lemma agree_declare_names : forall A sc t xs r env env' (k k' : environment -> exec A), same_names env env' -> continues k k' ->
  agrees depth (declare_names layout left_alloc sc t xs r env k) (declare_names layout right_alloc sc t xs r env' k').
Proof.
  intros A sc t xs r env env' k k' H K. unfold declare_names. cbv zeta.
  assert (Pa : forall p, agrees depth (ps <- members_of p ; bind_names xs ps env k) (ps <- members_of p ; bind_names xs ps env' k')).
  { intros p. apply agree_chain; [pair_up|]. intros ps. apply agree_bind_names; assumption. }
  destruct (is_reference t); [apply agree_reference; exact Pa|]. apply agree_chain; [pair_up|]. intros v. apply agree_cell, Pa.
Qed.
Lemma agree_with_object : forall A t v (k k' : place -> exec A), (forall p, agrees depth (k p) (k' p)) ->
  agrees depth (with_object T call t v k) (with_object T call' t v k').
Proof.
  intros A t v k k' K. unfold with_object. apply agree_cell. intros p. destruct (destructor T t); [|apply K].
  apply agree_destroying; [pair_up | apply K].
Qed.
Lemma agree_variable : forall sc env env' x, same_names env env' ->
  agrees depth (variable_named N global T sc env x) (variable_named N global T sc env' x).
Proof.
  intros sc env env' x H. unfold variable_named. rewrite (same_this _ _ H). look_up H; pair_up.
Qed.
Lemma agree_bind_params : forall A sc ps args env env' (k k' : environment -> exec A), same_names env env' -> continues k k' ->
  agrees depth (bind_params N layout left_alloc sc ps args env k) (bind_params N layout right_alloc sc ps args env' k').
Proof.
  intros A sc ps. induction ps as [|p ps IH]; intros [|a args] env env' k k' H K; cbn [bind_params]; [apply K, H | pair_up | pair_up |].
  apply agree_declare; [exact H|]. intros e e' He. apply IH; assumption.
Qed.
Lemma agree_type_arguments : forall A sc ts env env' (k k' : list (option rty) -> exec A), same_names env env' ->
  (forall us, agrees depth (k us) (k' us)) -> agrees depth (type_arguments N sc env ts k) (type_arguments N sc env' ts k').
Proof.
  intros A sc ts. induction ts as [|t ts IH]; intros env env' k k' H K; cbn [type_arguments]; [apply K|].
  assert (D : forall o, agrees depth (type_arguments N sc env ts (fun us => k (o :: us))) (type_arguments N sc env' ts (fun us => k' (o :: us)))).
  { intros o. apply IH; [exact H | intros us; apply K]. }
  destruct t as [n [|a l]| | | | | | | | ]; try apply D. look_up H; try apply D.
  apply agree_chain; [pair_up|]. intros v. apply D.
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
  kind u = kind u' /\ agrees depth (act u) (act u') /\ Forall2 (agrees depth) (spent u) (spent u').
Definition same_operands : list operand -> list operand -> Prop := Forall2 same_operand.
Definition same_trials : list (list (exec rv) * operand) -> list (list (exec rv) * operand) -> Prop :=
  Forall2 (fun u u' => Forall2 (agrees depth) (fst u) (fst u') /\ same_operand (snd u) (snd u')).
Lemma same_joined : forall X (P : X -> X -> Prop) xs xs' ys ys', Forall2 P xs xs' -> Forall2 P ys ys' -> Forall2 P (joined xs ys) (joined xs' ys').
Proof. intros X P xs xs' ys ys' F G. induction F; [exact G | constructor; assumption]. Qed.
Lemma same_spent : forall us us', same_operands us us' -> Forall2 (agrees depth) (all_spent us) (all_spent us').
Proof.
  intros us us' S. induction S as [|u u' us us' (_ & _ & X) S IH]; [constructor|]. cbn [all_spent]. apply same_joined; assumption.
Qed.
Lemma same_trials_after : forall o us us', same_operands us us' -> forall b b' a, Forall2 (agrees depth) b b' ->
  same_trials (trials_after o b a us) (trials_after o b' a us').
Proof.
  intros o us us' S. induction S as [|u u' us us' U S IH]; intros b b' a B; [constructor|]. cbn [trials_after]. cbv zeta.
  pose proof U as (E & _ & X). rewrite <- E. apply same_joined; [|apply IH, same_joined; assumption].
  assert (V : Forall2 (agrees depth) (joined b (if o then [] else all_spent us)) (joined b' (if o then [] else all_spent us'))).
  { apply same_joined; [exact B | destruct o; [constructor | apply same_spent, S]]. }
  assert (O1 : forall l l', Forall2 (agrees depth) l l' -> same_trials [(l, u)] [(l', u')])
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
Lemma agree_places_named : forall ms ms', Forall2 (agrees depth) ms ms' ->
  agrees depth (places_named ms) (places_named ms').
Proof.
  intros ms ms' F. induction F as [|m m' ms ms' M F IH]; [apply same_execution|]. cbn [places_named]. apply agree_chain; [exact M|].
  intros r. destruct r; [apply same_execution | |]; (apply agree_chain; [exact IH | intros; apply same_execution]).
Qed.
Lemma agree_watched : forall u u', same_operand u u' -> agrees depth (watched u) (watched u').
Proof.
  intros u u' (_ & M & X). unfold watched. apply agree_chain; [apply same_execution|]. intros M0.
  apply agree_chain; [exact M|]. intros r. apply agree_chain; [apply agree_places_named, X|]. intros ps.
  apply agree_chain; [apply same_execution | intros _; apply same_execution].
Qed.
Lemma agree_alone : forall ms ms' u u', Forall2 (agrees depth) ms ms' -> same_operand u u' ->
  agrees depth (alone ms u) (alone ms' u').
Proof.
  intros ms ms' u u' F M. unfold alone. pose proof (agree_places_named _ _ F) as P.
  destruct F; [apply agree_chain; [apply agree_watched, M | intros _; apply same_execution]|].
  apply agree_chain; [exact P|]. intros ps. apply agree_chain; [apply same_execution|]. intros _.
  apply agree_chain; [apply agree_watched, M | intros r; apply same_execution].
Qed.
Lemma agree_attempt : forall ms ms' u u', Forall2 (agrees depth) ms ms' -> same_operand u u' ->
  agrees depth (attempt ms u) (attempt ms' u').
Proof.
  intros ms ms' u u' F M. pose proof (agree_alone _ _ _ _ F M) as L.
  unfold attempt. destruct F; [|exact L]. destruct M as (_ & X & S).
  destruct S; [apply agree_chain; [exact X|intros; apply same_execution]|exact L].
Qed.
Lemma same_trials_nth : forall us us' n, same_trials us us' -> match nth_error us n, nth_error us' n with
  | Some u, Some u' => Forall2 (agrees depth) (fst u) (fst u') /\ same_operand (snd u) (snd u')
  | None, None => True | _, _ => False end.
Proof. intros us us' n S. revert n. induction S as [|u u' us us' U S IH]; intros [|n]; cbn [nth_error]; [exact I | exact I | exact U | apply IH]. Qed.
Lemma agree_tried : forall A us us' (k k' : exec A), same_trials us us' -> agrees depth k k' ->
  agrees depth (tried left_alloc us k) (tried right_alloc us' k').
Proof.
  intros A us us' k k' S K s. unfold tried. rewrite turns. pose proof (same_trials_nth _ _ (turn left_alloc (next s)) S) as X.
  destruct (nth_error us _) as [[ms m]|], (nth_error us' _) as [[ms' m']|]; try contradiction; [|exact (K s)].
  destruct X as [F M]. cbn [fst snd] in F, M. pose proof (agree_attempt _ _ _ _ F M s) as L.
  destruct L as [->|[Bad|Bad]].
  - destruct (attempt ms' m' depth s) as [[]|]; first [apply K | now left].
  - right; left. destruct (attempt ms m depth s) as [[]|]; first [exact Bad | exfalso; exact Bad].
  - right; right. destruct (attempt ms' m' depth s) as [[]|]; first [exact Bad | exfalso; exact Bad].
Qed.
Lemma agree_in_turn : forall A c us us' (k k' : list rv -> exec A), same_operands us us' -> (forall rs, agrees depth (k rs) (k' rs)) ->
  agrees depth (in_turn c us k) (in_turn c us' k').
Proof.
  intros A c us us' k k' S. revert k k'. induction S as [|u u' us us' U S IH]; intros k k' K; cbn [in_turn]; [apply K|].
  pose proof U as (E & X & _). rewrite <- E.
  apply agree_chain; [destruct c; [destruct (kind u)|]; try exact X; apply agree_watched, U | intros r; apply IH; intros rs; apply K].
Qed.
Lemma agree_spread : forall A (us us' : list operand) (k k' : list rv -> exec A) rs, same_operands us us' ->
  (forall rs, agrees depth (k rs) (k' rs)) -> agrees depth (spread us k rs) (spread us' k' rs).
Proof.
  intros A us us' k k' rs S. revert k k' rs. induction S as [|u u' us us' U S IH]; intros k k' [|r rs] K; cbn [spread];
    [apply K | apply same_execution | apply same_execution | apply IH; intros qs; apply K].
Qed.
(* Operands in the order the platform takes, each kept with its position. *)
Definition same_placed : list (nat * operand) -> list (nat * operand) -> Prop :=
  Forall2 (fun p p' => fst p = fst p' /\ same_operand (snd p) (snd p')).
Lemma same_indexed : forall us us' i, same_operands us us' -> same_placed (indexed i us) (indexed i us').
Proof.
  intros us us' i Same. revert i. induction Same as [|u u' us us' U Same IH]; intros i; cbn [indexed]; constructor;
    [split; [reflexivity | exact U] | apply IH].
Qed.
Lemma same_taken_out : forall X (P : X -> X -> Prop) xs xs' i, Forall2 P xs xs' ->
  match taken_out i xs, taken_out i xs' with
  | Some (x, rest), Some (x', rest') => P x x' /\ Forall2 P rest rest'
  | None, None => True
  | _, _ => False
  end.
Proof.
  intros X P xs xs' i F. revert i. induction F as [|x x' xs xs' H F IH]; intros [|i]; cbn [taken_out];
    [exact I | exact I | split; assumption |].
  specialize (IH i). destruct (taken_out i xs) as [[y ys]|], (taken_out i xs') as [[y' ys']|]; try contradiction; [|exact I].
  destruct IH as [Y Ys]. split; [exact Y | constructor; assumption].
Qed.
Lemma same_ordered : forall X (P : X -> X -> Prop) m code xs xs', Forall2 P xs xs' ->
  Forall2 P (ordered m code xs) (ordered m code xs').
Proof.
  intros X P m. induction m as [|m IH]; intros code xs xs' F; [constructor|]. cbn [ordered].
  pose proof (same_taken_out X P xs xs' (code mod S m) F) as Taken.
  destruct (taken_out (code mod S m) xs) as [[y ys]|], (taken_out (code mod S m) xs') as [[y' ys']|];
    try contradiction; [|constructor].
  destruct Taken as [Y Ys]. constructor; [exact Y | apply IH, Ys].
Qed.
Lemma agree_each : forall A ps ps' got (k k' : list (nat * rv) -> exec A), same_placed ps ps' ->
  (forall got, agrees depth (k got) (k' got)) -> agrees depth (each ps got k) (each ps' got k').
Proof.
  intros A ps ps' got k k' F. revert got. induction F as [|[i u] [i' u'] ps ps' H F IH]; intros got K; cbn [each];
    [apply K|].
  destruct H as (Same & _ & X & _). cbn [fst snd] in Same, X. subst i'.
  apply agree_chain; [exact X | intros r; apply IH, K].
Qed.
Lemma agree_in_any_order : forall A code us us' (k k' : list rv -> exec A), same_operands us us' ->
  (forall rs, agrees depth (k rs) (k' rs)) -> agrees depth (in_any_order code us k) (in_any_order code us' k').
Proof.
  intros A code us us' k k' Same K. unfold in_any_order. rewrite <- (Forall2_length Same).
  apply agree_each; [apply same_ordered, same_indexed, Same|].
  intros got. cbv beta. destruct (gathered (length us) 0 got); [apply K | apply same_execution].
Qed.
Lemma agree_among : forall A o us us' (k k' : list rv -> exec A), same_operands us us' ->
  (forall rs, agrees depth (k rs) (k' rs)) -> agrees depth (among left_alloc o us k) (among right_alloc o us' k').
Proof.
  intros A o us us' k k' Same K. unfold among.
  assert (F : free o us = free o us') by (unfold free; destruct (same_spent _ _ Same); reflexivity).
  rewrite <- F. destruct (free o us).
  - intros s. cbv beta. rewrite turns. exact (agree_in_any_order _ _ _ _ _ _ Same K (State (memory s) (S (next s)))).
  - apply agree_tried; [apply same_trials_after; [exact Same | constructor] |].
    destruct (same_spent _ _ Same); apply agree_in_turn; assumption.
Qed.
Lemma agree_operands : forall A o us us' (k k' : list rv -> exec A), same_operands us us' ->
  (forall rs, agrees depth (k rs) (k' rs)) -> agrees depth (operands left_alloc o us k) (operands right_alloc o us' k').
Proof.
  intros A o us us' k k' S K. unfold operands. rewrite <- (same_interfere _ _ S). destruct (interfere us); [|apply agree_in_turn; assumption].
  apply agree_among; [exact S|].
  intros rs. apply agree_spread; assumption.
Qed.
Lemma same_unsequenced : forall us us', same_operands us us' -> same_operands (map unsequenced us) (map unsequenced us').
Proof.
  intros us us' Same. induction Same as [|u u' us us' U Same IH]; cbn [map]; constructor; [|exact IH].
  pose proof U as (E & _ & X). unfold unsequenced. rewrite <- E.
  destruct (kind u); [exact U | exact U | split; [reflexivity | split; [apply agree_watched, U | exact X]]].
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
  cbn [operator_operand act]. apply agree_chain; [exact X|].
  intros r. apply same_execution.
Qed.

(* Argument lists. *)
Lemma agree_argument_list : forall (ev ev' : expr -> exec rv) es, Forall (fun e => agrees depth (ev e) (ev' e)) es ->
  agrees depth (argument_list left_alloc ev es) (argument_list right_alloc ev' es).
Proof.
  intros ev ev' es F. induction F as [|e es He F IH]; cbn [argument_list]; [apply same_execution|].
  apply agree_chain; [exact He|]. intros r. apply agree_chain; [auto with pairs|]. intros v. apply agree_chain; [exact IH | pair_up].
Qed.

Local Abbreviation eval_left := (eval N global layout left_alloc T).
Local Abbreviation eval_right := (eval N global layout right_alloc T).
Local Abbreviation exec_stmt_left := (exec_stmt N global layout left_alloc T).
Local Abbreviation exec_stmt_right := (exec_stmt N global layout right_alloc T).
Local Abbreviation init_value_left := (init_value N global layout left_alloc T).
Local Abbreviation init_value_right := (init_value N global layout right_alloc T).
Local Abbreviation test_left := (test N global layout left_alloc T).
Local Abbreviation test_right := (test N global layout right_alloc T).
Local Abbreviation closure_left := (closure N global layout left_alloc T).
Local Abbreviation closure_right := (closure N global layout right_alloc T).

(* What the induction over the syntax shows. *)
Definition evaluates (e : expr) : Prop := escapes_expr e = true -> forall sc env env', same_names env env' ->
  agrees depth (eval_left call sc env e) (eval_right call' sc env' e).
Definition executes (s : stmt) : Prop := escapes_stmt s = true -> forall sc kind current env env' k k',
  (forall x, current = Some x -> storage_failure x = false) -> same_names env env' -> continues k k' ->
  agrees depth (exec_stmt_left call sc kind current env s k) (exec_stmt_right call' sc kind current env' s k').
Definition initializes (i : init) : Prop := escapes_init i = true -> forall sc env env' t, same_names env env' ->
  agrees depth (init_value_left call sc env t i) (init_value_right call' sc env' t i).
Definition tests (c : condition) : Prop := escapes_condition c = true -> forall sc env env' k k', same_names env env' ->
  (forall env env' b, same_names env env' -> agrees depth (k env b) (k' env' b)) ->
  agrees depth (test_left call sc env c k) (test_right call' sc env' c k').
Definition body_of (e : expr) : Prop := match e with ELambda _ _ _ b => executes b | _ => True end.
(* A form of which the evaluator inspects the parts needs them too. *)
Definition expression (e : expr) : Prop :=
  evaluates e /\ body_of e /\ match e with EMember a _ | EArrow a _ | EMethod a _ _ _ => evaluates a | ECall _ es => Forall evaluates es | _ => True end.
Definition initializer (i : init) : Prop :=
  initializes i /\ match i with IEq e => expression e | IParen es => Forall evaluates es | _ => True end.
Definition condition_ (c : condition) : Prop := tests c /\ match c with CExpr e => evaluates e | _ => True end.

Lemma all_evaluate : forall es sc env env', Forall evaluates es -> forallb escapes_expr es = true -> same_names env env' ->
  Forall (fun e => agrees depth (eval_left call sc env e) (eval_right call' sc env' e)) es.
Proof.
  intros es sc env env' F. induction F as [|e es He F IH]; intros C SE; [constructor|]. cbn [forallb] in C. apply andb_prop in C as [C1 C2].
  constructor; [apply He; assumption | apply IH; assumption].
Qed.
Lemma agree_object_named : forall e sc env env', same_names env env' ->
  agrees depth (object_named N global T sc env e) (object_named N global T sc env' e).
Proof.
  induction e; intros sc env env' SE; cbn [object_named]; try apply same_execution.
  - apply agree_variable, SE.
  - apply agree_chain; [apply IHe, SE|]. intros r. destruct (intern N _); pair_up.
  - destruct e2; try apply same_execution. apply agree_chain; [apply IHe1, SE|]. pair_up.
  - destruct u; try apply same_execution. apply agree_chain; [apply IHe, SE|]. pair_up.
Qed.
Lemma operand_agreement : forall e sc env env' m m', same_names env env' -> agrees depth m m' ->
  same_operand (operand_of N global T sc env e m) (operand_of N global T sc env' e m').
Proof.
  intros e sc env env' m m' SE M. split; [reflexivity|]. split; [exact M|]. cbn [operand_of spent].
  induction (moved_names e) as [|x xs IH]; constructor; [apply agree_object_named, SE | exact IH].
Qed.
Lemma roles_follow : forall es sc env env', Forall evaluates es -> forallb escapes_expr es = true -> same_names env env' ->
  same_operands (roles_in (drops_self env) (fun e => operand_of N global T sc env e (eval_left call sc env e)) es)
    (roles_in (drops_self env') (fun e => operand_of N global T sc env' e (eval_right call' sc env' e)) es).
Proof.
  intros es sc env env' F. induction F as [|e es He F IH]; intros C SE; [constructor|]. cbn [forallb] in C. apply andb_prop in C as [C1 C2].
  cbn [roles_in]. rewrite <- (same_drops env env' e SE). destruct (drops_self env e); [apply IH; assumption|].
  constructor; [apply operand_agreement; [exact SE | apply He; assumption] | apply IH; assumption].
Qed.
Lemma initial_roles_follow : forall es sc env env', Forall evaluates es -> forallb escapes_expr es = true -> same_names env env' ->
  same_operands (initial_roles (fun e => operand_of N global T sc env e (eval_left call sc env e)) es)
    (initial_roles (fun e => operand_of N global T sc env' e (eval_right call' sc env' e)) es).
Proof.
  intros es sc env env' F. induction F as [|e es He F IH]; intros C SE; [constructor|]. cbn [forallb] in C. apply andb_prop in C as [C1 C2].
  cbn [initial_roles]. constructor; [apply operand_agreement; [exact SE | apply He; assumption] | apply IH; assumption].
Qed.
Lemma all_expressions : forall es, Forall expression es -> Forall evaluates es.
Proof. intros es F. eapply Forall_impl; [|exact F]. intros e H. apply H. Qed.

Lemma agree_closure : forall b sc kind ps args env env', executes b -> escapes_stmt b = true -> same_names env env' ->
  agrees depth (closure_left call sc kind ps b env args) (closure_right call' sc kind ps b env' args).
Proof.
  intros b sc kind ps args env env' B C SE. apply agree_bind_params; [exact SE|]. intros e e' He.
  apply agree_chain; [|auto with pairs]. apply B; [exact C | discriminate | exact He |]. intros ? ? ?. apply same_execution.
Qed.
Lemma agree_inner : forall sc kind current env env' s, executes s -> escapes_stmt s = true -> (forall x, current = Some x -> storage_failure x = false) ->
  same_names env env' -> agrees depth (exec_stmt_left call sc kind current env s (fun _ => ret CNext)) (exec_stmt_right call' sc kind current env' s (fun _ => ret CNext)).
Proof. intros sc kind current env env' s S C HO SE. apply S; [exact C | exact HO | exact SE | intros ? ? ?; apply same_execution]. Qed.

Ltac split_guards :=
  repeat match goal with
  | H : _ && _ = true |- _ => let A := fresh "C" in let B := fresh "C" in apply andb_prop in H as [A B]
  end.
Ltac no_rule := try lazymatch goal with |- agrees _ undefined undefined => apply same_execution end.
Ltac piece :=
  match goal with
  | IH : evaluates ?e |- agrees _ (eval_left call ?sc ?env ?e) (eval_right call' ?sc ?env' ?e) => apply IH; assumption
  | IH : expression ?e |- agrees _ (eval_left call ?sc ?env ?e) (eval_right call' ?sc ?env' ?e) => apply (proj1 IH); assumption
  | |- agrees _ (closure_left call _ _ _ _ _ _) _ => apply agree_closure; assumption
  | |- agrees _ (take_arm _ _ _ _) (take_arm _ _ _ _) => apply agree_take_arm
  | |- agrees _ (then_ _ _) (then_ _ _) => apply agree_then
  | |- agrees _ (repeat _ _ _) (repeat _ _ _) => apply agree_repeat
  end.
Ltac pieces := repeat (cbv beta iota zeta; first [assumption | solve [eauto 2 with pairs] | piece | pair_step]).
Ltac begin_expression :=
  let C := fresh "C" in let SE := fresh "SE" in intros C sc env env' SE; cbn [escapes_expr] in C; split_guards.
Ltac begin_statement :=
  let C := fresh "C" in let SE := fresh "SE" in let HO := fresh "HO" in let K := fresh "K" in
  intros C sc kind current env env' k k' HO SE K; cbn [escapes_stmt escapes_init escapes_expr escapes_condition] in C; split_guards.

Lemma visit_agreement : forall es sc env env', Forall expression es -> forallb escapes_expr es = true -> same_names env env' ->
  agrees depth (visit_call N global layout left_alloc T call sc env es) (visit_call N global layout right_alloc T call' sc env' es).
Proof.
  intros es sc env env' He C SE. unfold visit_call. destruct es as [|a fs]; no_rule.
  apply Forall_cons_iff in He as [Ha He]. cbn [forallb] in C. split_guards. apply agree_chain; [apply Ha; assumption|]. intros x.
  apply agree_visit_instances. clear Ha C0. revert C1. induction He as [|f fs Hf He IH]; intros C; [constructor|].
  cbn [forallb] in C. split_guards. specialize (IH C1).
  destruct f as [| | | | | | | | | | | | | | | | | | | |cs ps r b| |]; cbn [instances]; (constructor; [|exact IH]); try (intros ?; apply same_execution).
  destruct Hf as [_ [Hb _]]. cbn [body_of] in Hb. cbn [escapes_expr] in C0. destruct (result_of N sc r) as [rk|]; intros p; [|apply same_execution].
  apply agree_closure; assumption.
Qed.
Lemma merge_agreement : forall es sc env env', Forall expression es -> forallb escapes_expr es = true -> same_names env env' ->
  agrees depth (merge_call N global layout left_alloc T call sc env es) (merge_call N global layout right_alloc T call' sc env' es).
Proof.
  intros es sc env env' He C SE. unfold merge_call. destruct es as [|a [|b [|o [|[] [|e es]]]]]; no_rule.
  apply Forall_cons_iff in He as [Ha He]. apply Forall_cons_iff in He as [Hb He]. apply Forall_cons_iff in He as [Ho He].
  apply Forall_inv in He. destruct He as [_ [Hl _]]. cbn [body_of] in Hl. cbn [forallb escapes_expr] in C. split_guards.
  pieces. apply agree_merge. intros p q. apply agree_chain; [apply agree_closure; assumption | auto with pairs].
Qed.
Lemma units_agree : forall ms us us', same_operands us us' ->
  same_operands (prepared (value_unit left_alloc layout) ms us) (prepared (value_unit right_alloc layout) ms us').
Proof.
  intros ms us us' H. revert ms.
  induction H as [|u u' us us' U H IH]; intros [|m ms]; cbn [prepared]; constructor;
    first [exact U | exact H | apply IH | idtac].
  destruct U as (E & X & M). rewrite !unit_shape. split; [destruct m; cbn [value_unit NativeCxxUnits.unit_kind kind]; rewrite E; reflexivity|].
  split; [|exact M]. cbn [value_unit act].
  apply agree_chain; [exact X|]. intros r. destruct (pending_view m r); [apply same_execution|]. destruct m; cbn [NativeCxxUnits.settle]; [apply same_execution|].
  apply agree_chain; [apply agree_into | intros; apply same_execution].
Qed.
Lemma agree_units : forall A modes us us' (k k' : list rv -> exec A), same_operands us us' ->
  (forall rs, agrees depth (k rs) (k' rs)) ->
  agrees depth (argument_units left_alloc layout modes us k) (argument_units right_alloc layout modes us' k').
Proof.
  intros A [ms|] us us' k k' H K; [rewrite !argument_units_order; cbv zeta | cbn [argument_units]; apply agree_operands; assumption].
  pose proof (units_agree ms _ _ H) as S.
  rewrite <- (same_interfere _ _ S). destruct (interfere _); [|apply agree_in_turn; assumption].
  intros s. cbv beta. rewrite turns.
  refine (agree_in_any_order _ _ _ _ _ _ S _ (State (memory s) (Datatypes.S (next s)))).
  intros rs. apply agree_spread; assumption.
Qed.

Lemma call_agreement : forall f es, expression f -> Forall expression es -> evaluates (ECall f es).
Proof.
  intros f es [Hf [_ Ff]] He. begin_expression.
  assert (Args : forall modes, forall k k' : list rv -> exec rv, (forall rs, agrees depth (k rs) (k' rs)) ->
    agrees depth (argument_units left_alloc layout modes (roles_in (drops_self env) (fun e => operand_of N global T sc env e (eval_left call sc env e)) es) k)
      (argument_units right_alloc layout modes (roles_in (drops_self env') (fun e => operand_of N global T sc env' e (eval_right call' sc env' e)) es) k')).
  { intros modes k k' K. apply agree_units; [exact (roles_follow es sc env env' (all_expressions _ He) C1 SE) | exact K]. }
  assert (Kept : filter (fun e => negb (drops_self env e)) es =
                 filter (fun e => negb (drops_self env' e)) es)
    by (apply filter_ext_in; intros e _; rewrite (same_drops env env' e SE); reflexivity).
  destruct f as [| | | | | |x targs|o m|o m| | | | | | | | | | | | |i|o through c i]; try exact (same_execution _ _ undefined).
  - rewrite !eval_call. look_up SE; no_rule; [apply (Args None), A|].
    destruct (String.eqb x "std::visit"); [apply visit_agreement; assumption|].
    destruct (String.eqb x "std::ranges::merge"); [apply merge_agreement; assumption|].
    destruct (is_library x && negb (String.eqb x "std::string")).
    { apply agree_type_arguments; [exact SE|]. intros us. apply (Args None). auto with pairs. }
    destruct (resolved N sc (TyName x targs)); no_rule. apply (Args None); intros rs; pieces.
  - rewrite !eval_method. cbn [escapes_expr] in C0. apply agree_chain; [apply Ff; assumption|]. intros r. apply (Args None). auto with pairs.
  - rewrite !eval_arrow_method. cbn [escapes_expr] in C0. apply agree_chain; [apply Ff; assumption|].
    intros r. apply agree_chain; [auto with pairs|]. intros q. apply (Args None). auto with pairs.
  - rewrite !eval_function, <- Kept. apply (Args (modes_for (param_kinds T) i (filter (fun e => negb (drops_self env e)) es))). auto with pairs.
  - rewrite !eval_member_function, <- Kept. cbn [escapes_expr] in C0. apply agree_chain; [apply Ff; assumption|]. intros r.
    destruct through; [apply agree_chain; [auto with pairs|]; intros q|]; apply (Args (modes_for (param_kinds T) i (filter (fun e => negb (drops_self env e)) es))); auto with pairs.
Qed.

Lemma declaration_agreement : forall t x i, initializer i -> executes (SDecl t x i).
Proof.
  intros t x i [Hi Ii]. begin_statement. rewrite !exec_declaration.
  assert (Plain : agrees depth (plain_declaration N global layout left_alloc T call sc env k t x i) (plain_declaration N global layout right_alloc T call' sc env' k' t x i)).
  { unfold plain_declaration. destruct (is_reference t).
    - destruct i; no_rule. cbn [escapes_init] in C. apply agree_chain; [apply (proj1 Ii); assumption|].
      intros r. apply agree_declare; assumption.
    - rewrite <- (same_local_type sc env env' t SE). destruct (local_type N sc env t) as [u|]; [|apply same_execution].
      apply agree_chain; [apply Hi; assumption|]. intros v. apply agree_with_object. intros p. apply K.
      rewrite (same_declared_type sc env env' u i SE). apply same_plain; [exact I | exact SE]. }
  destruct i as [|e|es|es]; [exact Plain | | exact Plain | exact Plain].
  destruct e as [| | | | | | | | | | | | | | | | | | | |cs ps r body| |]; try exact Plain. clear Plain. destruct Ii as [_ [Hb _]]. cbn [body_of] in Hb. cbn [escapes_init escapes_expr] in C.
  unfold lambda_declaration. destruct (result_of N sc r) as [rk|]; [|apply same_execution].
  assert (Run : forall ps e e', same_names e e' -> same_names ((x, BFun (closure_left call sc rk ps body e)) :: env) ((x, BFun (closure_right call' sc rk ps body e')) :: env')).
  { intros qs e e' He. apply same_cons; [|exact SE]. intros args. apply agree_closure; assumption. }
  destruct ps as [|[u y] qs]; [apply K, Run, SE|]. destruct (String.eqb y "self"); [|apply K, Run, SE].
  apply K, same_cons; [|exact SE]. intros args. apply agree_recursive. intros self self' Sf bs.
  apply agree_closure; [assumption | assumption |]. apply same_cons; [exact Sf | exact SE].
Qed.

Lemma range_agreement : forall t xs e a, expression e -> executes a -> executes (SForRange t xs e a).
Proof.
  intros t xs e a [He [_ Ie]] Ha. begin_statement. rewrite !exec_range. apply agree_then; [|apply K, SE].
  set (body := element_body N global layout left_alloc T call sc env kind current t xs a).
  set (body' := element_body N global layout right_alloc T call' sc env' kind current t xs a).
  assert (B : forall p, agrees depth (body p) (body' p)).
  { assert (Ka : continues (fun env => exec_stmt_left call sc kind current env a (fun _ => ret CNext)) (fun env => exec_stmt_right call' sc kind current env a (fun _ => ret CNext)))
      by (intros ? ? ?; apply agree_inner; assumption).
    intros p. unfold body, body', element_body. destruct xs as [|x [|y xs]]; [| apply agree_declare; assumption |]; apply agree_declare_names; assumption. }
  assert (O : forall r, agrees depth (ps <- elements r ; for_each ps body) (ps <- elements r ; for_each ps body'))
    by (intros r; apply agree_chain; [auto with pairs | intros ps; apply agree_for_each, B]).
  assert (Forwards : agrees depth (forwards N global layout left_alloc T call sc env e body) (forwards N global layout right_alloc T call' sc env' e body')).
  { unfold forwards. cbv zeta. apply agree_chain; [apply He; assumption|]. intros [v|p|p]; [destruct v|..]; cbv beta iota;
      lazymatch goal with |- agrees _ (with_cell _ _) _ => apply agree_cell; intros ? | _ => idtac end; apply O. }
  destruct e as [| | | | | | | | | |f es| | | | | | | | | | | |]; try exact Forwards. destruct f; try exact Forwards.
  destruct es as [|e [|e' es]]; try exact Forwards. cbn [on_reversed]. destruct (String.eqb _ "std::views::reverse"); [|exact Forwards].
  apply Forall_inv in Ie. cbn [escapes_expr forallb] in C0. split_guards.
  apply agree_chain; [apply Ie; assumption|]. intros r. apply agree_chain; [auto with pairs|]. intros ps. apply agree_for_each, B.
Qed.
Lemma switch_agreement : forall e gs, expression e -> Forall (fun g => executes (snd g)) gs -> executes (SSwitch e gs).
Proof.
  intros e gs [He _] Hg. begin_statement. rewrite !exec_switch.
  apply agree_chain; [apply He; assumption|]. intros r. apply agree_chain; [auto with pairs|]. intros v.
  apply agree_then; [|apply K, SE]. apply agree_switch. clear C0. unfold same_groups.
  induction Hg as [|[ls a] gs Ha Hg IH]; [constructor|]. cbn [forallb snd switch_groups] in *. split_guards.
  constructor; [|apply IH; assumption]. split; [reflexivity|]. apply agree_inner; assumption.
Qed.
Lemma try_agreement : forall a hs, executes a -> Forall (fun h => executes (snd h)) hs -> executes (STry a hs).
Proof.
  intros a hs Ha Hh. begin_statement. rewrite !exec_try. apply agree_then; [|apply K, SE].
  apply agree_catching; [apply agree_inner; assumption|]. intros ex. clear C0.
  induction Hh as [|[t h] hs Hs Hh IH]; [exact I|]. cbn [forallb fst snd handler] in *. split_guards.
  destruct (catches t ex) eqn:Match; [|apply IH; assumption].
  assert (Ok : storage_failure ex = false) by (eapply caught_exception; eassumption).
  split; [exact Ok|]. apply agree_inner; try assumption. intros y E. injection E as <-. exact Ok.
Qed.
Lemma return_agreement : forall o, held expression o -> executes (SReturn o).
Proof.
  intros [e|] H; begin_statement; [|apply same_execution]. destruct H as [He _]. rewrite !exec_return.
  assert (Plain : agrees depth (r <- eval_left call sc env e ; finish layout left_alloc kind r) (r <- eval_right call' sc env' e ; finish layout right_alloc kind r))
    by (apply agree_chain; [apply He; assumption | auto with pairs]).
  destruct e; try exact Plain. destruct kind; [|exact Plain]. look_up SE; try exact Plain.
  apply agree_chain; [auto with pairs|]. intros v. apply agree_chain; [auto with pairs | pair_up].
Qed.
Lemma throw_agreement : forall o, executes (SThrow o).
Proof.
  intros [e|]; begin_statement; [|apply same_execution].
  destruct e as [| | | | | | | | | | |c es| | | | | | | | | | |]; try exact (same_execution _ _ undefined).
  destruct c; try exact (same_execution _ _ undefined). destruct es; apply same_execution.
Qed.
Lemma using_agreement : forall x t, executes (SUsing x t).
Proof.
  intros x t. begin_statement.
  change (agrees depth
    (match declared_like t with Some y => match assoc y env with Some (BObj _ p) | Some (BRef _ p) => k ((x, BTypeOf p) :: env)%list | _ => undefined end
     | None => match resolved N sc t with Some u => k ((x, BType u) :: env)%list | None => undefined end end)
    (match declared_like t with Some y => match assoc y env' with Some (BObj _ p) | Some (BRef _ p) => k' ((x, BTypeOf p) :: env')%list | _ => undefined end
     | None => match resolved N sc t with Some u => k' ((x, BType u) :: env')%list | None => undefined end end)).
  destruct (declared_like t) as [y|]; [look_up SE; no_rule | destruct (resolved N sc t); no_rule]; apply K, same_plain; first [exact I | exact SE].
Qed.

Lemma conditional_agreement : forall c a b, expression c -> expression a -> expression b -> evaluates (ECond c a b).
Proof.
  intros c a b [Hc _] [Ha _] [Hb _]. begin_expression. rewrite !eval_conditional. cbv zeta.
  rewrite <- !(same_arm_type _ _ sc env env' SE), <- !(same_static_category _ sc env env' SE). pieces.
Qed.

(* A part's clauses that its own form does not need. *)
Ltac simple_form := split; [begin_expression | split; [exact I | exact I]].
Theorem syntax_agreement : (forall e, expression e) /\ (forall s, executes s) /\ (forall i, initializer i) /\ (forall c, condition_ c).
Proof.
  apply syntax_induction.
  - intros z s. simple_form. apply agree_chain; [auto with pairs | pair_up].
  - intros b. simple_form. apply same_execution.
  - intros s. simple_form. apply agree_chain; [apply agree_acquire | intros _; apply same_execution].
  - intros z. simple_form. apply same_execution.
  - simple_form. apply same_execution.
  - simple_form. change (agrees depth
      (match this_place env with Some p => ret (RVal (VPtr (Some p))) | None => undefined end : exec rv)
      (match this_place env' with Some p => ret (RVal (VPtr (Some p))) | None => undefined end : exec rv)).
    rewrite (same_this _ _ SE). pair_up.
  - intros x ts. simple_form. rewrite !eval_name. destruct (String.eqb x "std::is_same_v"); [|apply agree_variable; exact SE].
    destruct ts as [|[a [|u us]| | | | | | | | ] [|b [|c ts]]]; no_rule. look_up SE; no_rule. destruct (resolved N sc b); no_rule. pair_up.
  - intros a f [Ha _]. split; [begin_expression; rewrite !eval_member; pieces | split; [exact I | exact Ha]].
  - intros a f [Ha _]. split; [begin_expression; rewrite !eval_arrow; pieces | split; [exact I | exact Ha]].
  - intros a b Ha Hb. simple_form. rewrite !eval_index. pieces.
  - intros f es Hf He. split; [exact (call_agreement f es Hf He) | split; [exact I | exact (all_expressions es He)]].
  - intros t es He. simple_form. rewrite !eval_braced. destruct (resolved N sc t); [|apply same_execution].
    apply agree_operands; [exact (roles_follow es sc env env' (all_expressions _ He) C SE) | intros rs; pieces].
  - intros es He. simple_form. rewrite !eval_list. apply agree_chain; [|pair_up].
    apply agree_argument_list. exact (all_evaluate _ sc env env' (all_expressions _ He) C SE).
  - intros o a Ha. simple_form. rewrite !eval_unary. pieces.
  - intros o a b Ha Hb. simple_form. rewrite !eval_binary. cbv zeta.
    assert (S : same_operands [operand_of N global T sc env a (eval_left call sc env a); operand_of N global T sc env b (eval_left call sc env b)]
                  [operand_of N global T sc env' a (eval_right call' sc env' a); operand_of N global T sc env' b (eval_right call' sc env' b)]).
    { constructor; [apply operand_agreement; [exact SE | apply (proj1 Ha); assumption]|].
      constructor; [apply operand_agreement; [exact SE | apply (proj1 Hb); assumption] | constructor]. }
    rewrite <- (same_interfere _ _ S), <- (same_operator_mode _ _ a b SE).
    destruct o; cbv iota; try (destruct (interfere _); [apply agree_operands; [apply same_operator, S | intros [|r [|q [|r' rs]]]]|]); pieces.
  - intros a b Ha Hb. simple_form. rewrite !eval_assign. pieces.
  - intros o a b Ha Hb. simple_form. rewrite !eval_compound. pieces.
  - intros c a b Hc Ha Hb. split; [exact (conditional_agreement c a b Hc Ha Hb) | split; exact I].
  - intros t a Ha. simple_form. rewrite !eval_cast. pieces.
  - intros a Ha. simple_form. apply same_execution.
  - intros cs ps r b Hb. split; [begin_expression; apply same_execution | split; [exact Hb | exact I]].
  - intros i. simple_form. apply same_execution.
  - intros a t c i [Ha _]. split; [begin_expression; apply same_execution | split; [exact I | exact Ha]].
  - begin_statement. apply K, SE.
  - intros a b Ha Hb. begin_statement. apply Ha; [assumption | assumption | assumption |]. intros e e' He. apply Hb; assumption.
  - intros a Ha. begin_statement. apply agree_then; [apply agree_inner; assumption | apply K, SE].
  - intros e He. begin_statement. apply agree_chain; [apply He; assumption | intros _; apply K, SE].
  - exact declaration_agreement.
  - intros t xs e He. begin_statement. apply agree_chain; [apply He; assumption | intros r; apply agree_declare_names; assumption].
  - exact using_agreement.
  - begin_statement. apply K, SE.
  - exact return_agreement.
  - intros es He. begin_statement. rewrite !exec_return_list. destruct kind; [|apply same_execution].
    apply agree_chain; [|pair_up]. apply agree_argument_list. exact (all_evaluate _ sc env env' (all_expressions _ He) C SE).
  - intros b f c s s' Hf [Hc _] Hs Hs'. begin_statement. rewrite !exec_if. apply agree_then; [|apply K, SE].
    apply Hf; [assumption | assumption | assumption |]. intros e e' He. apply Hc; [assumption | exact He |].
    intros i i' [] Hi; apply agree_inner; assumption.
  - intros [e|t x e] s [Hc Ic] Hs; begin_statement.
    + rewrite !exec_while. apply agree_then; [|apply K, SE]. apply (agree_repeat depth);
        [apply agree_chain; [apply Ic; assumption | auto with pairs] | apply agree_inner; assumption | apply same_execution].
    + rewrite !exec_while_declaring. apply agree_then; [|apply K, SE]. apply (agree_repeat depth); [apply same_execution | | apply same_execution].
      apply Hc; [assumption | exact SE |]. intros i i' [] Hi; [apply agree_inner; assumption | apply same_execution].
  - intros f c e s Hf [Hc _] [He _] Hs. begin_statement. rewrite !exec_for. apply agree_then; [|apply K, SE].
    apply Hf; [assumption | assumption | assumption |]. intros i i' Hi. apply (agree_repeat depth).
    + apply agree_chain; [apply Hc; assumption | auto with pairs].
    + apply agree_inner; assumption.
    + apply agree_chain; [apply He; assumption | intros _; apply same_execution].
  - exact range_agreement.
  - exact switch_agreement.
  - begin_statement. apply same_execution.
  - begin_statement. apply same_execution.
  - intros o _. exact (throw_agreement o).
  - exact try_agreement.
  - split; [|exact I]. intros C sc env env' t SE.
    change (agrees depth
      (if aggregate T t 0 then of_option (fresh layout 8 t) else undefined) (if aggregate T t 0 then of_option (fresh layout 8 t) else undefined)).
    destruct (aggregate T t 0); pair_up.
  - intros e He. split; [|exact He]. intros C sc env env' t SE. apply agree_chain; [apply He; assumption | auto with pairs].
  - intros es He. split; [|exact (all_expressions es He)]. intros C sc env env' t SE.
    apply (agree_operands value); [exact (initial_roles_follow es sc env env' (all_expressions _ He) C SE) | auto with pairs].
  - intros es He. split; [|exact I]. intros C sc env env' t SE.
    apply (agree_operands value); [exact (initial_roles_follow es sc env env' (all_expressions _ He) C SE) | auto with pairs].
  - intros e [He _]. split; [|exact He]. intros C sc env env' k k' SE K.
    apply agree_chain; [apply He; assumption|]. intros r. apply agree_chain; [auto with pairs | intros b; apply K, SE].
  - intros t x e [He _]. split; [|exact I]. intros C sc env env' k k' SE K.
    rewrite !test_declaration. apply agree_chain; [apply He; assumption|]. intros r. apply agree_declare; [exact SE|]. intros i i' Hi.
    pose proof Hi as Hj. destruct Hj as [|[y b] [y' b'] i i' [E B] Hj]; [apply same_execution|]. cbn [fst snd] in E, B. subst y'.
    destruct b, b'; cbn [same_binding] in B; try contradiction; try discriminate B; try apply same_execution;
      injection B as; subst; (apply agree_chain; [auto with pairs | intros b; apply K, Hi]).
Qed.

(* Whole functions. *)
Lemma evaluation_agreement : forall e sc env env', escapes_expr e = true -> same_names env env' -> agrees depth (eval_left call sc env e) (eval_right call' sc env' e).
Proof. intros e sc env env' C SE. exact (proj1 (proj1 syntax_agreement e) C sc env env' SE). Qed.
Lemma initialization_agreement : forall i sc env env' t, escapes_init i = true -> same_names env env' ->
  agrees depth (init_value_left call sc env t i) (init_value_right call' sc env' t i).
Proof. intros i sc env env' t C SE. exact (proj1 (proj1 (proj2 (proj2 syntax_agreement)) i) C sc env env' t SE). Qed.
Lemma execution_agreement : forall s sc kind env env', escapes_stmt s = true -> same_names env env' ->
  agrees depth (exec_stmt_left call sc kind None env s (fun _ => ret CNext)) (exec_stmt_right call' sc kind None env' s (fun _ => ret CNext)).
Proof. intros s sc kind env env' C SE. apply agree_inner; [apply (proj1 (proj2 syntax_agreement)) | exact C | discriminate | exact SE]. Qed.

Local Abbreviation complete_left := (complete N global layout left_alloc T).
Local Abbreviation complete_right := (complete N global layout right_alloc T).
Local Abbreviation init_members_left := (init_members N global layout left_alloc T).
Local Abbreviation init_members_right := (init_members N global layout right_alloc T).
Lemma agree_complete : forall A sc f args (k k' : list rv -> exec A), forallb escapes_default (fn_defaults f) = true ->
  (forall rs, agrees depth (k rs) (k' rs)) -> agrees depth (complete_left call sc f args k) (complete_right call' sc f args k').
Proof.
  intros A sc f args k k' C. unfold NativeCxxSemantics.complete. revert args k k'. induction (fn_defaults f) as [|d ds IH]; intros [|a args] k k' K.
  - apply K.
  - apply same_execution.
  - cbn [forallb] in C. apply andb_prop in C as [C1 C2]. destruct d as [e|]; [|apply same_execution].
    apply agree_chain; [apply evaluation_agreement; [exact C1 | constructor]|]. intros r. apply (IH C2 [] (fun rs => k (r :: rs)) (fun rs => k' (r :: rs))). intros rs. apply K.
  - cbn [forallb] in C. apply andb_prop in C as [C1 C2]. destruct d; apply (IH C2 args (fun rs => k (a :: rs)) (fun rs => k' (a :: rs))); intros rs; apply K.
Qed.
Lemma escapes_member : forall inits x i, forallb (fun i => escapes_init (snd i)) inits = true -> assoc x inits = Some i -> escapes_init i = true.
Proof.
  intros inits x i C. induction inits as [|[y j] inits IH]; cbn [assoc forallb snd] in *; [discriminate|]. apply andb_prop in C as [C1 C2].
  destruct (String.eqb _ _); intros E; [injection E as <-; exact C1 | exact (IH C2 E)].
Qed.
Lemma agree_init_members : forall sc env env' this inits fields, same_names env env' ->
  forallb (fun i => escapes_init (snd i)) inits = true -> forallb (fun x => escapes_init (fld_init x)) fields = true ->
  agrees depth (init_members_left call sc env this inits fields) (init_members_right call' sc env' this inits fields).
Proof.
  intros sc env env' this inits fields SE Ci. induction fields as [|f fields IH]; intros Cf; cbn [NativeCxxSemantics.init_members]; [apply same_execution|].
  cbn [forallb] in Cf. apply andb_prop in Cf as [C1 C2].
  destruct (intern N (fld_name f)); [|apply same_execution]. destruct (resolved N sc (fld_type f)); [|apply same_execution].
  apply agree_chain; [|intros v; apply agree_chain; [auto with pairs | intros _; exact (IH C2)]].
  destruct (assoc (fld_name f) inits) as [i|] eqn:A; [|apply initialization_agreement; [exact C1 | constructor]].
  pose proof (escapes_member _ _ _ Ci A) as C. destruct (is_reference (fld_type f)); [|apply initialization_agreement; [exact C | exact SE]].
  destruct i as [| |es|]; try apply same_execution. destruct es as [|e [|e' es]]; try apply same_execution.
  cbn [escapes_init forallb] in C. apply andb_prop in C as [C _]. apply agree_chain; [apply evaluation_agreement; assumption | pair_up].
Qed.

Theorem agree_run_function : forall f args, escapes_function N f = true ->
  agrees depth (run_function N global layout left_alloc T call f args) (run_function N global layout right_alloc T call' f args).
Proof.
  intros f args C. unfold escapes_function in C. split_guards. unfold run_function. cbv zeta.
  destruct (fn_body f) as [body|].
  2: { destruct (fn_noexcept f); try apply agree_quiet;
       repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; pair_up. }
  destruct (kind_of N (scope_of f) (fn_return f)) as [kind|]; [|apply same_execution].
  assert (Run : forall env args, same_names env env -> agrees depth
    (complete_left call (scope_of f) f args (fun args => bind_params N layout left_alloc (scope_of f) (fn_params f) args env (fun env =>
       c <- exec_stmt_left call (scope_of f) kind None env body (fun _ => ret CNext) ; returned kind c)))
    (complete_right call' (scope_of f) f args (fun args => bind_params N layout right_alloc (scope_of f) (fn_params f) args env (fun env =>
       c <- exec_stmt_right call' (scope_of f) kind None env body (fun _ => ret CNext) ; returned kind c)))).
  { intros env bs SE. apply agree_complete; [assumption|]. intros rs. apply agree_bind_params; [exact SE|]. intros e e' He.
    apply agree_chain; [apply execution_agreement; assumption | auto with pairs]. }
  assert (This : forall p, same_names [("this"%string, BRef RAny p)] [("this"%string, BRef RAny p)]) by (intros p; apply same_plain; [exact I | constructor]).
  assert (All : forall m m' : exec rv, agrees depth m m' -> agrees depth (if fn_noexcept f then quiet m else m) (if fn_noexcept f then quiet m' else m'))
    by (intros m m' M; destruct (fn_noexcept f); [apply agree_quiet, M | exact M]).
  apply All. destruct (_ || _); [apply Run; constructor|]. destruct (String.eqb (fn_name f) _).
  - destruct (intern N (fn_class f)); [|apply same_execution]. apply agree_complete; [assumption|]. intros rs. apply agree_cell. intros this.
    apply agree_bind_params; [apply This|]. intros e e' He. apply agree_chain; [apply agree_init_members; assumption|]. intros _.
    apply agree_chain; [apply execution_agreement; assumption|]. intros c. apply agree_chain; [auto with pairs | pair_up].
  - destruct args as [|this args]; [apply same_execution|]. apply agree_located. intros p. apply Run, This.
Qed.
End Program.

(* The stores on which a function of a program calls another one.

   Two runs of one function on one store, whose callees answer alike on every
   store of a set that no run leaves (NativeCxxCallPoints): an induction over
   the syntax like that of NativeCxxProgramTokens, which says what the part
   before has left behind. The runs end alike, so the function calls nothing on
   a store outside the set; in particular nothing on a store with a revision
   token at or above its counter (run_function_calls_below). *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxSemantics NativeCxxInduction NativeCxxEquations NativeCxxLogic.
From CppL Require Import NativeCxxTokens NativeCxxProgramTokens NativeCxxCallPoints.
From CppL Require NativeCxxDepth NativeCxxProgramDepth.
Import ListNotations.
Local Open Scope exec_scope.

Section ImportedTokens.
Context {basis : token_basis}.

(* What the static parts of the evaluator read of an environment does not
   depend on its functions. NativeCxxProgramDepth shows that for environments
   whose functions follow one another, and a function that never ends is
   followed by every other. *)
Definition silent (env : environment) : environment :=
  map (fun x => (fst x, match snd x with BFun _ => BFun (fun _ => diverge) | b => b end)) env.
Local Abbreviation same_names := (NativeCxxProgramDepth.same_names (fun _ => True) 0 0).
Lemma silent_same : forall env, same_names (silent env) env.
Proof.
  intros env. induction env as [|[x b] env IH]; [constructor|]. constructor; [|exact IH].
  split; [reflexivity|]. destruct b; try reflexivity. intros args s. exact I.
Qed.

Section Runs.
Variable G : state -> Prop.
Hypothesis stores : kept_stores G.
Variables (here : Prop) (h : halt).
Local Abbreviation linked_operand := (operand_runs G here h).
Local Abbreviation aligned := (runs_as G here h).

Lemma prepared_runs : forall E layout, layout_free layout -> forall ms us us', Forall2 linked_operand us us' ->
  Forall2 linked_operand (prepared (value_unit E layout) ms us) (prepared (value_unit E layout) ms us').
Proof.
  intros E layout F ms us us' H. revert ms.
  induction H as [|u u' us us' U H IH]; intros [|m ms]; cbn [prepared]; constructor;
    first [exact U | exact H | apply IH | idtac].
  destruct U as [K X S R]. constructor; [apply unit_keeps; assumption | | |].
  all: rewrite !unit_shape.
  - destruct m; cbn [value_unit NativeCxxUnits.unit_kind kind]; rewrite X; reflexivity.
  - exact S.
  - intros n. cbn [value_unit act].
    apply (runs_chain _ stores _ _ _ _ n rv_under); [apply (proj1 K) | apply R | intros; apply runs_refl].
Qed.
Lemma runs_units : forall A E layout modes us us' n (k k' : list rv -> exec A),
  layout_free layout -> Forall2 linked_operand us us' ->
  (forall n' rs, n <= n' -> rvs_under n' rs -> aligned n' (k rs) (k' rs)) ->
  aligned n (argument_units E layout modes us k) (argument_units E layout modes us' k').
Proof.
  intros A E layout [ms|] us us' n k k' F H K; [rewrite !argument_units_order; cbv zeta | cbn [argument_units]; apply runs_operands; assumption].
  pose proof (prepared_runs E layout F ms _ _ H) as Z.
  rewrite (interfere_alike _ _ _ _ _ Z). destruct (interfere _); [|apply runs_in_turn; assumption].
  intros d s L Gs. refine (runs_any_order G stores here h A (turn E (next s)) _ _ n _ _ Z _ d _ _ _).
  - intros n' rs M Rs. apply runs_spread; [exact (pairs_length _ _ _ _ _ Z) | | exact Rs].
    intros n'' qs L' Q. apply K; [lia | exact Q].
  - cbn [next]; lia.
  - exact (kept_on _ stores _ _ Gs (later_tick s (kept_under _ stores s Gs))).
Qed.
End Runs.

Section Program.
Variable refuse : platform.
Variable N : names.
Variable global : string -> option value.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable T : tables.
Variables call call' : positive -> list rv -> exec rv.
Variable G : state -> Prop.
Hypothesis stores : kept_stores G.
Variables (here : Prop) (h : halt).
Hypothesis calls : forall i n args, rvs_under n args -> keeps_from n rv_under (call i args).
Hypothesis answers : forall i n args, rvs_under n args -> runs_as G here h n (call i args) (call' i args).
Hypothesis free : layout_free layout.
Hypothesis globals : forall x v, global x = Some v -> value_under 0 v.
Hypothesis enumerators : forall x v, look (nm_enumerators N) x = Some v -> value_under 0 v.

Local Abbreviation chained := (runs_chain G stores here h).

(* ------------------------------------------------------------------------ *)
(* Names.                                                                    *)

(* Two environments differ only in their functions, and these answer alike. *)
Definition binding_runs (b b' : binding) : Prop :=
  match b, b' with
  | BFun g, BFun g' => forall n args, rvs_under n args -> keeps_from n rv_under (g args) /\ runs_as G here h n (g args) (g' args)
  | _, _ => b = b'
  end.
Definition env_runs (env env' : environment) : Prop :=
  Forall2 (fun x x' => fst x' = fst x /\ binding_runs (snd x) (snd x')) env env'.
Definition continues {A} (n : nat) (k k' : environment -> exec A) : Prop :=
  forall env env', env_runs env env' -> runs_as G here h n (k env) (k' env').

Lemma continues_weaken : forall A n n' (k k' : environment -> exec A), n <= n' -> continues n k k' -> continues n' k k'.
Proof. intros A n n' k k' L K env env' E. exact (runs_weaken _ _ _ _ _ _ _ _ L (K env env' E)). Qed.
Lemma env_runs_ok : forall env env', env_runs env env' -> env_ok env.
Proof.
  intros env env' E. induction E as [|[x b] [x' b'] env env' [_ B] E IH]; [constructor|]. apply env_cons; [|exact IH].
  cbn [snd] in B. destruct b as [t p|t p|f|t|p]; try exact I. destruct b' as [t p|t p|f'|t|p]; try discriminate B.
  intros n args A. exact (proj1 (B n args A)).
Qed.
Lemma env_with : forall x b b' env env', binding_runs b b' -> env_runs env env' -> env_runs ((x, b) :: env) ((x, b') :: env').
Proof. intros x b b' env env' B E. constructor; [split; [reflexivity | exact B] | exact E]. Qed.
Lemma env_plain : forall x b env env', match b with BFun _ => False | _ => True end -> env_runs env env' ->
  env_runs ((x, b) :: env) ((x, b) :: env').
Proof. intros x b env env' P E. apply env_with; [destruct b; first [reflexivity | contradiction] | exact E]. Qed.
Lemma assoc_alike : forall env env' x, env_runs env env' ->
  match assoc x env, assoc x env' with Some b, Some b' => binding_runs b b' | None, None => True | _, _ => False end.
Proof.
  intros env env' x E. induction E as [|[y b] [y' b'] env env' [Y B] E IH]; cbn [assoc fst snd] in *; [exact I|].
  subst y'. destruct (String.eqb _ _); [exact B | exact IH].
Qed.
Ltac look_up E :=
  let A := fresh "A" in
  lazymatch type of E with env_runs ?env ?env' =>
    match goal with |- context [assoc ?x env] =>
      pose proof (assoc_alike _ _ x E) as A;
      destruct (assoc x env) as [[]|]; destruct (assoc x env') as [[]|]; cbn [binding_runs] in A;
      try contradiction; try discriminate A; try (injection A as; subst)
    end
  end.

Lemma silent_alike : forall env env', env_runs env env' -> silent env' = silent env.
Proof.
  intros env env' E. induction E as [|[x b] [x' b'] env env' [X B] E IH]; [reflexivity|]. cbn [fst snd] in X, B. subst x'.
  unfold silent in *. cbn [map fst snd]. rewrite IH.
  destruct b, b'; cbn [binding_runs] in B; try discriminate B; try (injection B as; subst); reflexivity.
Qed.
Lemma static_alike : forall X (f : environment -> X), (forall env env', same_names env env' -> f env = f env') ->
  forall env env', env_runs env env' -> f env' = f env.
Proof.
  intros X f F env env' E. rewrite <- (F _ _ (silent_same env)), <- (F _ _ (silent_same env')), (silent_alike _ _ E). reflexivity.
Qed.
Ltac static f := intros; apply (static_alike _ f); [|assumption]; intros ? ? ?.
Lemma this_alike : forall env env', env_runs env env' -> this_place env' = this_place env.
Proof. static this_place. eapply NativeCxxProgramDepth.same_this; eassumption. Qed.
Lemma drops_alike : forall e env env', env_runs env env' -> drops_self env' e = drops_self env e.
Proof. intros e. static (fun env => drops_self env e). eapply NativeCxxProgramDepth.same_drops; eassumption. Qed.
Lemma local_alike : forall sc t env env', env_runs env env' -> local_type N sc env' t = local_type N sc env t.
Proof. intros sc t. static (fun env => local_type N sc env t). eapply NativeCxxProgramDepth.same_local_type; eassumption. Qed.
Lemma arm_alike : forall sc a b env env', env_runs env env' -> arm_type N global T sc env' a b = arm_type N global T sc env a b.
Proof. intros sc a b. static (fun env => arm_type N global T sc env a b). eapply NativeCxxProgramDepth.same_arm_type; eassumption. Qed.
Lemma category_alike : forall sc a env env', env_runs env env' ->
  static_category N global T sc env' a = static_category N global T sc env a.
Proof. intros sc a. static (fun env => static_category N global T sc env a). eapply NativeCxxProgramDepth.same_static_category; eassumption. Qed.
Lemma declared_alike : forall sc t i env env', env_runs env env' ->
  declared_type N global T sc env' t i = declared_type N global T sc env t i.
Proof. intros sc t i. static (fun env => declared_type N global T sc env t i). eapply NativeCxxProgramDepth.same_declared_type; eassumption. Qed.

Lemma variable_alike : forall sc x env env', env_runs env env' ->
  variable_named N global T sc env' x = variable_named N global T sc env x.
Proof. intros sc x env env' E. unfold variable_named. rewrite (this_alike _ _ E). look_up E; reflexivity. Qed.
Lemma object_alike : forall e sc env env', env_runs env env' ->
  object_named N global T sc env' e = object_named N global T sc env e.
Proof.
  induction e; intros sc env env' E; cbn [object_named]; try reflexivity.
  - apply variable_alike, E.
  - rewrite (IHe sc env env' E). reflexivity.
  - destruct e2; try reflexivity. rewrite (IHe1 sc env env' E). reflexivity.
  - destruct u; try reflexivity. rewrite (IHe sc env env' E). reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* What calls the operators of the program.                                  *)

Ltac apply_any ::= first [apply keeps_copy | apply keeps_obtain | apply keeps_read | apply keeps_located | apply keeps_spanned
  | apply keeps_initialize | apply keeps_into | apply keeps_reference | apply keeps_store_converted | apply keeps_assign_from
  | apply keeps_compound | apply keeps_pointee | apply keeps_subscript | apply keeps_holds | apply keeps_get_if
  | apply keeps_get_alternative | apply keeps_visit].
Ltac bind_runs :=
  lazymatch goal with |- runs_as _ _ _ ?n (@chain ?A ?B ?m ?k) (@chain _ _ ?m' ?k') =>
    let U := pred_of A in
    apply (runs_chain G stores here h A B n U m m' k k');
    [ | | let n' := fresh "n" in let a := fresh "a" in let L := fresh "L" in let H := fresh "H" in intros n' a L H; lift L ]
  end.
Ltac alike_step :=
  lazymatch goal with
  | |- forall _, _ => intro
  | |- runs_as _ _ _ _ ?m ?m => apply runs_refl
  | |- runs_as _ _ _ _ (chain _ _) (chain _ _) => bind_runs
  | |- runs_as _ _ _ _ (call _ _) (call' _ _) => apply answers; solve [under_tac]
  | |- runs_as _ _ _ _ (let _ := _ in _) _ => cbv zeta
  | |- runs_as _ _ _ _ (match ?x with _ => _ end) (match ?x with _ => _ end) => destruct_x x
  | |- keeps_from _ _ (call _ _) => apply calls; solve [under_tac]
  | |- keeps_from _ _ _ => solve [keep]
  end.
Ltac alike := repeat (cbv beta iota zeta; unpack; first [assumption | alike_step]).

Lemma runs_call_member : forall n c i o args, rv_under n o -> rvs_under n args ->
  runs_as G here h n (call_member call c i o args) (call_member call' c i o args).
Proof. intros n c i o args H Hs. unfold call_member. alike. Qed.
Lemma runs_truth : forall n us r, rv_under n r -> runs_as G here h n (truth call us r) (truth call' us r).
Proof. intros n us r H. unfold truth. alike. Qed.
Lemma runs_dereference : forall n us r, rv_under n r -> runs_as G here h n (dereference call us r) (dereference call' us r).
Proof. intros n us r H. unfold dereference. alike. Qed.
Lemma runs_arrow : forall n us r, rv_under n r -> runs_as G here h n (arrow call us r) (arrow call' us r).
Proof. intros n us r H. unfold arrow. alike. Qed.
Lemma map_order_runs : forall us o, order_runs G here h (map_order call us o) (map_order call' us o).
Proof. intros us [c|] n a b A B; unfold map_order; alike. Qed.
Lemma map_compare_runs : forall us c, order_runs_at G here h (map_compare call us c) (map_compare call' us c).
Proof. intros us c n a b A B. unfold map_compare. alike. Qed.
Lemma runs_with_order : forall A n us p (k k' : precedes -> exec A),
  (forall less less', order_keeps less -> order_runs G here h less less' -> runs_as G here h n (k less) (k' less')) ->
  runs_as G here h n (with_order call us p k) (with_order call' us p k').
Proof.
  intros A n us p k k' K. unfold with_order. apply (chained _ _ n map_under); [apply keeps_as_map | apply runs_refl|].
  intros n' m L _. apply (runs_weaken _ _ _ _ n); [exact L|]. apply K; [apply (map_order_keeps call calls) | apply map_order_runs].
Qed.
Lemma runs_by_order : forall A n us p (k k' : precedes_at -> exec A) (m m' : precedes -> exec A),
  (forall less less', order_keeps_at less -> order_runs_at G here h less less' -> runs_as G here h n (k less) (k' less')) ->
  (forall less less', order_keeps less -> order_runs G here h less less' -> runs_as G here h n (m less) (m' less')) ->
  runs_as G here h n (by_order call us p k m) (by_order call' us p k' m').
Proof.
  intros A n us p k k' m m' K M. unfold by_order. apply (chained _ _ n map_under); [apply keeps_as_map | apply runs_refl|].
  intros n' x L _. apply (runs_weaken _ _ _ _ n); [exact L|]. destruct (fst (fst (fst x))).
  - apply K; [apply (map_compare_keeps call calls) | apply map_compare_runs].
  - apply M; [apply (map_order_keeps call calls) | apply map_order_runs].
Qed.
Lemma runs_index_any : forall n us r i, rv_under n r -> rv_under n i ->
  runs_as G here h n (index_any layout refuse call us r i) (index_any layout refuse call' us r i).
Proof.
  intros n us r i H J. unfold index_any.
  apply (chained _ _ n value_under); [apply keeps_read, H | apply runs_refl|]. intros n' v L _. lift L.
  destruct v as [| | | | | | | | | | |[c|] ? ? ?| | | | | | | | |]; try apply runs_refl.
  all: destruct r as [w|p|p]; try apply runs_refl.
  all: try solve [
    apply (chained _ _ n' value_under); [apply keeps_obtain, J | apply runs_refl|]; intros n'' key _ Key;
    apply runs_with_order; intros less less' O R; apply (runs_map_subscript G stores here h refuse layout free); assumption].
  all: destruct i; try apply runs_refl.
  all: apply (chained _ _ n' rv_under);
    [apply (keeps_compared_emplace refuse layout free); [apply (map_compare_keeps call calls)|exact I|keep]
    |apply (runs_compared_emplace G stores here h refuse layout free);
       [apply (map_compare_keeps call calls)|apply map_compare_runs|exact I|keep]
    |intros; apply runs_refl].
Qed.
Lemma runs_compared_method : forall n less less' m p args, order_keeps_at less -> order_runs_at G here h less less' -> rvs_under n args ->
  runs_as G here h n (compared_method layout refuse less m p args) (compared_method layout refuse less' m p args).
Proof.
  intros n less less' m p args O R Hs. unfold compared_method. destruct args as [|a [|b [|c [|d args]]]]; unpack.
  1, 5: apply runs_refl.
  - destruct (String.eqb m "find"); [apply (runs_compared_find G stores here h refuse layout free); assumption|].
    destruct (String.eqb m "erase"); [|apply runs_refl].
    apply (chained _ _ n value_under); [apply keeps_read; assumption | apply runs_refl|].
    intros n' x L _. destruct (iterator_argument x); [apply runs_refl|].
    apply (runs_weaken _ _ _ _ n); [exact L|].
    apply (chained _ _ n rv_under);
      [apply (keeps_compared_find refuse layout free); assumption
      |apply (runs_compared_find G stores here h refuse layout free); assumption
      |intros; apply runs_refl].
  - apply (runs_compared_emplace G stores here h refuse layout free); [exact O | exact R | assumption | apply keeps_obtain; assumption].
  - apply (runs_compared_emplace G stores here h refuse layout free); [exact O | exact R | assumption | keep].
Qed.
Lemma runs_map_method : forall n us m r args, rv_under n r -> rvs_under n args ->
  runs_as G here h n (map_method layout refuse call us m r args) (map_method layout refuse call' us m r args).
Proof.
  intros n us m r args H Hs. unfold map_method. apply (runs_located G stores here h); [exact H|]. intros p. apply runs_by_order.
  - intros less less' O R. apply runs_compared_method; assumption.
  - intros less less' O R. destruct args as [|a [|b [|c [|d args]]]]; unpack; try apply runs_refl.
    + apply (chained _ _ n value_under); [apply keeps_obtain; assumption | apply runs_refl|]. intros n' key _ Key.
      destruct (String.eqb m "find"); [apply (runs_map_find G stores here h layout free); assumption|].
      destruct (String.eqb m "erase"); [apply (runs_map_erase G stores here h layout free); assumption | apply runs_refl].
    + bind_runs; [apply keeps_obtain; assumption | apply runs_refl|]. bind_runs; [apply keeps_obtain; assumption | apply runs_refl|].
      apply (runs_map_emplace G stores here h refuse layout free); assumption.
    + do 3 (bind_runs; [apply keeps_obtain; assumption | apply runs_refl|]).
      apply (runs_map_emplace G stores here h refuse layout free); assumption.
Qed.
Lemma runs_library_method : forall n us m r args, rv_under n r -> rvs_under n args ->
  runs_as G here h n (library_method layout refuse call us m r args) (library_method layout refuse call' us m r args).
Proof.
  intros n us m r args H Hs. unfold library_method. destruct (member_of _ _); [apply runs_map_method; assumption | apply runs_refl].
Qed.
Lemma runs_visit_instances : forall n fs fs' r, Forall2 (fun f f' => forall n p, runs_as G here h n (f p) (f' p)) fs fs' -> rv_under n r ->
  runs_as G here h n (visit_instances fs r) (visit_instances fs' r).
Proof.
  intros n fs fs' r F R. unfold visit_instances. apply (runs_located G stores here h); [exact R|]. intros p.
  apply (chained _ _ n value_under); [apply keeps_load | apply runs_refl|]. intros n' v _ _. destruct v; try apply runs_refl.
  pose proof (nth_error_pairs _ _ _ _ _ i F) as X.
  destruct (nth_error fs i) as [f|], (nth_error fs' i) as [f'|]; try contradiction; [|apply runs_refl].
  apply (chained _ _ n' anything); [apply keeps_part | apply runs_refl|]. intros n'' q _ _. apply X.
Qed.
Lemma runs_take_arm : forall n rule copy m m', keeps_from n rv_under m -> runs_as G here h n m m' ->
  runs_as G here h n (take_arm refuse rule copy m) (take_arm refuse rule copy m').
Proof. intros n rule copy m m' M R. unfold take_arm. alike. Qed.

(* ------------------------------------------------------------------------ *)
(* Declarations.                                                             *)

Lemma runs_declare : forall A n sc t x r env env' (k k' : environment -> exec A), rv_under n r -> env_runs env env' ->
  continues n k k' -> runs_as G here h n (declare N layout refuse sc t x r env k) (declare N layout refuse sc t x r env' k').
Proof.
  intros A n sc t x r env env' k k' R E K. unfold declare. destruct (resolved N sc t) as [u|]; [|apply runs_refl].
  destruct (is_reference t).
  - apply (runs_reference G stores here h refuse layout free); [exact R|]. intros p. apply K, env_plain; [exact I | exact E].
  - cbv zeta.
    assert (B : forall r', rv_under n r' -> runs_as G here h n
      (v <- into refuse layout u r' ; with_cell v (fun p => k ((x, BObj u p) :: env)%list))
      (v <- into refuse layout u r' ; with_cell v (fun p => k' ((x, BObj u p) :: env')%list))).
    { intros r' R'. apply (chained _ _ n value_under); [apply keeps_into; [exact free | exact R'] | apply runs_refl|].
      intros n' v L V. apply (runs_cell G stores here h); [exact V|]. intros p. apply (runs_weaken _ _ _ _ n); [exact L|].
      apply K, env_plain; [exact I | exact E]. }
    destruct u; try (apply B, R). apply (runs_spanned G stores here h); [exact R | exact B].
Qed.
Lemma runs_bind_names : forall A n xs ps env env' (k k' : environment -> exec A), env_runs env env' -> continues n k k' ->
  runs_as G here h n (bind_names xs ps env k) (bind_names xs ps env' k').
Proof.
  intros A n xs. induction xs as [|x xs IH]; intros [|p ps] env env' k k' E K; cbn [bind_names]; try apply runs_refl; [apply K, E|].
  apply IH; [apply env_plain; [exact I | exact E] | exact K].
Qed.
Lemma runs_declare_names : forall A n sc t xs r env env' (k k' : environment -> exec A), rv_under n r -> env_runs env env' ->
  continues n k k' -> runs_as G here h n (declare_names layout refuse sc t xs r env k) (declare_names layout refuse sc t xs r env' k').
Proof.
  intros A n sc t xs r env env' k k' R E K. unfold declare_names. cbv zeta.
  assert (Pa : forall n' p, n <= n' -> runs_as G here h n' (ps <- members_of p ; bind_names xs ps env k) (ps <- members_of p ; bind_names xs ps env' k')).
  { intros n' p L. apply (chained _ _ n' anything); [apply keeps_members_of | apply runs_refl|]. intros n'' ps L' _.
    apply runs_bind_names; [exact E|]. apply (continues_weaken _ n); [lia | exact K]. }
  destruct (is_reference t).
  - apply (runs_reference G stores here h refuse layout free); [exact R|]. intros p. apply Pa. lia.
  - apply (chained _ _ n value_under); [apply keeps_obtain, R | apply runs_refl|]. intros n' v L V.
    apply (runs_cell G stores here h); [exact V|]. intros p. apply Pa, L.
Qed.
Lemma runs_with_object : forall A n (P : nat -> A -> Prop) t v (k k' : place -> exec A), value_under n v ->
  (forall p, keeps_from n P (k p)) -> (forall p, runs_as G here h n (k p) (k' p)) ->
  runs_as G here h n (with_object T call t v k) (with_object T call' t v k').
Proof.
  intros A n P t v k k' V K R. unfold with_object. apply (runs_cell G stores here h); [exact V|]. intros p.
  destruct (destructor T t) as [i|]; [|apply R]. apply (runs_destroying G stores here h _ n P); [apply K | | apply R].
  apply (chained _ _ n rv_under); [apply calls; repeat constructor | apply answers; repeat constructor|]. intros n' r _ _. apply runs_refl.
Qed.
Lemma runs_bind_params : forall A n sc ps args env env' (k k' : environment -> exec A), rvs_under n args -> env_runs env env' ->
  continues n k k' -> runs_as G here h n (bind_params N layout refuse sc ps args env k) (bind_params N layout refuse sc ps args env' k').
Proof.
  intros A n sc ps. induction ps as [|p ps IH]; intros [|a args] env env' k k' R E K; cbn [bind_params]; try apply runs_refl; [apply K, E|].
  apply Forall_cons_iff in R as [Ra R]. apply runs_declare; [exact Ra | exact E|]. intros e e' He. apply IH; assumption.
Qed.
Lemma runs_type_arguments : forall A n sc ts env env' (k k' : list (option rty) -> exec A), env_runs env env' ->
  (forall us, runs_as G here h n (k us) (k' us)) -> runs_as G here h n (type_arguments N sc env ts k) (type_arguments N sc env' ts k').
Proof.
  intros A n sc ts. induction ts as [|t ts IH]; intros env env' k k' E K; cbn [type_arguments]; [apply K|].
  assert (D : forall o, runs_as G here h n (type_arguments N sc env ts (fun us => k (o :: us))) (type_arguments N sc env' ts (fun us => k' (o :: us)))).
  { intros o. apply IH; [exact E | intros us; apply K]. }
  destruct t as [m [|a l]| | | | | | | | ]; try apply D. look_up E; try apply D.
  apply (chained _ _ n value_under); [apply keeps_peek | apply runs_refl|]. intros n' v L _. apply (runs_weaken _ _ _ _ n); [exact L | apply D].
Qed.
(* A lambda that is passed to itself. *)
Lemma runs_recursive : forall body body',
  (forall self self', binding_runs (BFun self) (BFun self') -> binding_runs (BFun (body self)) (BFun (body' self'))) ->
  binding_runs (BFun (recursive body)) (BFun (recursive body')).
Proof.
  intros body body' B.
  assert (U : forall m, binding_runs (BFun (unrolled m body)) (BFun (unrolled m body'))).
  { induction m as [|m IH]; cbn [unrolled]; [intros n args _; split; [apply keeps_diverge | apply runs_refl] | apply B, IH]. }
  intros n args R. split.
  - intros d s o L S E. exact (proj1 (U d n args R) d s o L S E).
  - intros d s L Gs. exact (proj2 (U d n args R) d s L Gs).
Qed.

(* ------------------------------------------------------------------------ *)
(* The induction over the syntax.                                            *)

Local Abbreviation eval := (eval N global layout refuse T).
Local Abbreviation exec_stmt := (exec_stmt N global layout refuse T).
Local Abbreviation init_value := (init_value N global layout refuse T).
Local Abbreviation test := (test N global layout refuse T).
Local Abbreviation closure := (closure N global layout refuse T).
Local Abbreviation kept := (syntax_keeps refuse N global layout T call calls free globals enumerators).

(* What the part that ran before leaves behind (NativeCxxProgramTokens). *)
Lemma value_kept : forall e sc env env' n, env_runs env env' -> keeps_from n rv_under (eval call sc env e).
Proof. intros e sc env env' n E. exact (proj1 (proj1 kept e) sc env n (env_runs_ok _ _ E)). Qed.
Lemma statement_kept : forall s sc kind current env env' k n, env_runs env env' -> env_keeps n control_under k ->
  keeps_from n control_under (exec_stmt call sc kind current env s k).
Proof. intros s sc kind current env env' k n E K. exact (proj1 (proj2 kept) s sc kind current env k n (env_runs_ok _ _ E) K). Qed.
Lemma inner_kept : forall s sc kind current env env' n, env_runs env env' ->
  keeps_from n control_under (exec_stmt call sc kind current env s (fun _ => ret CNext)).
Proof. intros s sc kind current env env' n E. exact (statement_kept s sc kind current env env' _ n E (ret_next n)). Qed.
Lemma object_kept : forall i sc env env' t n, env_runs env env' -> keeps_from n value_under (init_value call sc env t i).
Proof. intros i sc env env' t n E. exact (proj1 (proj1 (proj2 (proj2 kept)) i) sc env t n (env_runs_ok _ _ E)). Qed.
Lemma condition_kept : forall c sc env k n, env_ok env -> (forall env b, env_ok env -> keeps_from n control_under (k env b)) ->
  keeps_from n control_under (test call sc env c k).
Proof. intros c. exact (proj1 (proj2 (proj2 (proj2 kept)) c)). Qed.

Definition evaluates (e : expr) : Prop := forall sc env env' n, env_runs env env' ->
  runs_as G here h n (eval call sc env e) (eval call' sc env' e).
Definition executes (s : stmt) : Prop := forall sc kind current env env' k k' n, env_runs env env' -> env_keeps n control_under k ->
  continues n k k' -> runs_as G here h n (exec_stmt call sc kind current env s k) (exec_stmt call' sc kind current env' s k').
Definition initializes (i : init) : Prop := forall sc env env' t n, env_runs env env' ->
  runs_as G here h n (init_value call sc env t i) (init_value call' sc env' t i).
Definition tests (c : condition) : Prop := forall sc env env' k k' n, env_runs env env' ->
  (forall env env' b, env_runs env env' -> runs_as G here h n (k env b) (k' env' b)) ->
  runs_as G here h n (test call sc env c k) (test call' sc env' c k').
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
Lemma next_alike : forall n, continues n (fun _ => ret CNext) (fun _ => ret CNext).
Proof. intros n env env' _. apply runs_refl. Qed.
Lemma inner_runs : forall s sc kind current env env' n, executes s -> env_runs env env' ->
  runs_as G here h n (exec_stmt call sc kind current env s (fun _ => ret CNext)) (exec_stmt call' sc kind current env' s (fun _ => ret CNext)).
Proof. intros s sc kind current env env' n S E. apply S; [exact E | apply ret_next | apply next_alike]. Qed.
Lemma runs_argument_list : forall es sc env env' n, Forall evaluates es -> env_runs env env' ->
  runs_as G here h n (argument_list refuse (eval call sc env) es) (argument_list refuse (eval call' sc env') es).
Proof.
  intros es sc env env' n F E. revert n. induction F as [|e es He F IH]; intros n; cbn [argument_list]; [apply runs_refl|].
  apply (chained _ _ n rv_under); [exact (value_kept e sc env env' n E) | apply He, E|]. intros n' r _ R.
  apply (chained _ _ n' value_under); [apply keeps_obtain, R | apply runs_refl|]. intros n'' v _ _.
  apply (chained _ _ n'' values_under); [|apply IH|intros m vs _ _; apply runs_refl].
  apply keeps_argument_list. apply Forall_forall. intros x _ m. exact (value_kept x sc env env' m E).
Qed.
Lemma arguments_kept : forall es sc env env' n, env_runs env env' -> keeps_from n values_under (argument_list refuse (eval call sc env) es).
Proof. intros es sc env env' n E. apply keeps_argument_list. apply Forall_forall. intros x _ m. exact (value_kept x sc env env' m E). Qed.
Lemma operand_alike : forall e sc env env', evaluates e -> env_runs env env' ->
  operand_runs G here h (operand_of N global T sc env e (eval call sc env e)) (operand_of N global T sc env' e (eval call' sc env' e)).
Proof.
  intros e sc env env' He E. constructor.
  - apply (operand_of_keeps N global T globals enumerators); [exact (env_runs_ok _ _ E)|]. intros n. exact (value_kept e sc env env' n E).
  - reflexivity.
  - cbn [operand_of spent]. apply map_ext. intros x. apply object_alike, E.
  - intros n. apply He, E.
Qed.
Lemma roles_alike : forall es sc env env', Forall evaluates es -> env_runs env env' ->
  Forall2 (operand_runs G here h) (roles_in (drops_self env) (fun e => operand_of N global T sc env e (eval call sc env e)) es)
    (roles_in (drops_self env') (fun e => operand_of N global T sc env' e (eval call' sc env' e)) es).
Proof.
  intros es sc env env' F E. induction F as [|e es He F IH]; cbn [roles_in]; [constructor|].
  rewrite (drops_alike e _ _ E). destruct (drops_self env e); [exact IH|]. constructor; [apply operand_alike; assumption | exact IH].
Qed.
Lemma initial_roles_alike : forall es sc env env', Forall evaluates es -> env_runs env env' ->
  Forall2 (operand_runs G here h) (initial_roles (fun e => operand_of N global T sc env e (eval call sc env e)) es)
    (initial_roles (fun e => operand_of N global T sc env' e (eval call' sc env' e)) es).
Proof.
  intros es sc env env' F E. induction F as [|e es He F IH]; cbn [initial_roles]; constructor; [apply operand_alike; assumption | exact IH].
Qed.

Lemma runs_closure : forall b sc kind ps env env', executes b -> env_runs env env' ->
  binding_runs (BFun (closure call sc kind ps b env)) (BFun (closure call' sc kind ps b env')).
Proof.
  intros b sc kind ps env env' B E n args R. split.
  - apply (keeps_closure refuse N global layout T call free); [exact (proj1 (proj2 kept) b) | exact (env_runs_ok _ _ E) | exact R].
  - unfold NativeCxxEquations.closure. apply runs_bind_params; [exact R | exact E|]. intros e e' He.
    apply (chained _ _ n control_under); [exact (inner_kept b sc kind None e e' n He) | apply inner_runs; assumption|].
    intros n' c _ _. apply runs_refl.
Qed.

Lemma visit_runs : forall es sc env env' n, Forall expression es -> env_runs env env' ->
  runs_as G here h n (visit_call N global layout refuse T call sc env es) (visit_call N global layout refuse T call' sc env' es).
Proof.
  intros es sc env env' n He E. unfold visit_call. destruct es as [|a fs]; [apply runs_refl|].
  apply Forall_cons_iff in He as [Ha He].
  apply (chained _ _ n rv_under); [exact (value_kept a sc env env' n E) | apply (proj1 Ha), E|]. intros n' x L X.
  apply runs_visit_instances; [|exact X]. clear Ha. induction He as [|f fs Hf He IH]; [constructor|].
  destruct f as [| | | | | | | | | | | | | | | | | | | |cs ps r b| |]; cbn [instances];
    (constructor; [|exact IH]); try (intros ? ?; apply runs_refl).
  destruct Hf as [_ [Hb _]]. cbn [body_of] in Hb. destruct (result_of N sc r) as [rk|]; intros m p; [|apply runs_refl].
  apply (runs_closure b sc rk ps env env' Hb E). repeat constructor.
Qed.
Lemma merge_runs : forall es sc env env' n, Forall expression es -> env_runs env env' ->
  runs_as G here h n (merge_call N global layout refuse T call sc env es) (merge_call N global layout refuse T call' sc env' es).
Proof.
  intros es sc env env' n He E. unfold merge_call.
  destruct es as [|a [|b [|o [|[| | | | | | | | | | | | | | | | | | | |cs ps r body| |] [|e es]]]]]; try apply runs_refl.
  apply Forall_cons_iff in He as [Ha He]. apply Forall_cons_iff in He as [Hb He]. apply Forall_cons_iff in He as [Ho He].
  apply Forall_inv in He. destruct He as [_ [Hl _]]. cbn [body_of] in Hl.
  apply (chained _ _ n rv_under); [exact (value_kept a sc env env' n E) | apply (proj1 Ha), E|]. intros n1 x L1 X.
  apply (chained _ _ n1 rv_under); [exact (value_kept b sc env env' n1 E) | apply (proj1 Hb), E|]. intros n2 y L2 Y.
  apply (chained _ _ n2 rv_under); [exact (value_kept o sc env env' n2 E) | apply (proj1 Ho), E|]. intros n3 z L3 Z.
  assert (C : forall m p q, keeps_from m rv_under (closure call sc (ByValue (RInt KBool)) ps body env [RLoc p; RLoc q]) /\
    runs_as G here h m (closure call sc (ByValue (RInt KBool)) ps body env [RLoc p; RLoc q])
      (closure call' sc (ByValue (RInt KBool)) ps body env' [RLoc p; RLoc q]))
    by (intros m p q; apply (runs_closure body sc _ ps env env' Hl E); repeat constructor).
  apply (runs_merge G stores here h refuse).
  - intros m p q. apply (keeps_chain _ _ m rv_under); [apply C|]. intros m' w _ W. apply (keeps_truth call calls), W.
  - intros m p q. apply (chained _ _ m rv_under); [apply C | apply C|]. intros m' w _ W. apply runs_truth, W.
Qed.

Lemma call_runs : forall f es, expression f -> Forall expression es -> evaluates (ECall f es).
Proof.
  intros f es [Hf [_ Ff]] He sc env env' n E.
  assert (Args : forall modes, forall n' (k k' : list rv -> exec rv), (forall n'' rs, n' <= n'' -> rvs_under n'' rs -> runs_as G here h n'' (k rs) (k' rs)) ->
    runs_as G here h n' (argument_units refuse layout modes (roles_in (drops_self env) (fun e => operand_of N global T sc env e (eval call sc env e)) es) k)
      (argument_units refuse layout modes (roles_in (drops_self env') (fun e => operand_of N global T sc env' e (eval call' sc env' e)) es) k')).
  { intros modes n' k k' K. apply (runs_units G stores here h); [exact free | exact (roles_alike es sc env env' (all_expressions _ He) E) | exact K]. }
  assert (Kept : filter (fun e => negb (drops_self env e)) es =
                 filter (fun e => negb (drops_self env' e)) es)
    by (apply filter_ext_in; intros e _; rewrite (drops_alike e _ _ E); reflexivity).
  destruct f as [| | | | | |x targs|o m|o m| | | | | | | | | | | | |i|o through c i].
  1-6, 10-21: apply runs_refl.
  - rewrite !eval_call. pose proof (assoc_alike _ _ x E) as A.
    destruct (assoc x env) as [b|], (assoc x env') as [b'|]; try contradiction.
    + destruct b as [t p|t p|g|t|p]; try (cbn [binding_runs] in A; subst b'; apply runs_refl).
      destruct b' as [t p|t p|g'|t|p]; try discriminate A. apply (Args None). intros n' rs _ R. exact (proj2 (A n' rs R)).
    + destruct (String.eqb x "std::visit"); [apply visit_runs; assumption|].
      destruct (String.eqb x "std::ranges::merge"); [apply merge_runs; assumption|].
      destruct (is_library x && negb (String.eqb x "std::string")).
      * apply runs_type_arguments; [exact E|]. intros us. apply (Args None). intros n' rs _ _. apply runs_refl.
      * destruct (resolved N sc (TyName x targs)) as [t|]; [|apply runs_refl]. apply (Args None). intros n' rs _ _. apply runs_refl.
  - rewrite !eval_method. apply (chained _ _ n rv_under); [exact (value_kept o sc env env' n E) | apply Ff, E|]. intros n' r _ R.
    apply (Args None). intros n'' rs L Rs. apply runs_library_method; [eapply rv_mono; eassumption | exact Rs].
  - rewrite !eval_arrow_method. apply (chained _ _ n rv_under); [exact (value_kept o sc env env' n E) | apply Ff, E|]. intros n' r _ R.
    apply (chained _ _ n' rv_under); [apply (keeps_arrow call calls), R | apply runs_arrow, R|]. intros n'' q _ Q.
    apply (Args None). intros n3 rs L Rs. apply runs_library_method; [eapply rv_mono; eassumption | exact Rs].
  - rewrite !eval_function, <- Kept. apply (Args (modes_for (param_kinds T) i (filter (fun e => negb (drops_self env e)) es))). intros n' rs _ R. apply answers, R.
  - rewrite !eval_member_function, <- Kept. apply (chained _ _ n rv_under); [exact (value_kept o sc env env' n E) | apply Ff, E|]. intros n' r _ R.
    destruct through.
    + apply (chained _ _ n' rv_under); [apply (keeps_arrow call calls), R | apply runs_arrow, R|]. intros n'' q _ Q.
      apply (Args (modes_for (param_kinds T) i (filter (fun e => negb (drops_self env e)) es))). intros n3 rs L Rs. apply runs_call_member; [eapply rv_mono; eassumption | exact Rs].
    + apply (Args (modes_for (param_kinds T) i (filter (fun e => negb (drops_self env e)) es))). intros n3 rs L Rs. apply runs_call_member; [eapply rv_mono; eassumption | exact Rs].
Qed.

Lemma operator_mode_alike : forall env env' a b, env_runs env env' ->
  calls_only T env a b = calls_only T env' a b.
Proof.
  intros env env' a b H. assert (Same : operator_locals env = operator_locals env').
  { unfold operator_locals. induction H as [|[x u] [x' u'] env env' [E U] H IH]; cbn [map]; [reflexivity|].
    cbn [fst snd] in E, U. subst x'. rewrite IH.
    destruct u, u'; cbn [binding_runs] in U; try reflexivity; inversion U; reflexivity. }
  unfold calls_only. now rewrite Same.
Qed.

Lemma binary_runs : forall o a b, expression a -> expression b -> evaluates (EBin o a b).
Proof.
  intros o a b [Ha _] [Hb _] sc env env' n E. rewrite !eval_binary. cbv zeta.
  assert (U : Forall2 (operand_runs G here h)
    [operand_of N global T sc env a (eval call sc env a); operand_of N global T sc env b (eval call sc env b)]
    [operand_of N global T sc env' a (eval call' sc env' a); operand_of N global T sc env' b (eval call' sc env' b)])
    by (constructor; [|constructor; [|constructor]]; apply operand_alike; assumption).
  rewrite (interfere_alike G here h _ _ U), <- (operator_mode_alike _ _ a b E).
  assert (Plain : runs_as G here h n
    (r <- eval call sc env a ; x <- read r ; r <- eval call sc env b ; y <- read r ; v <- binary refuse o x y ; ret (RVal v))
    (r <- eval call' sc env' a ; x <- read r ; r <- eval call' sc env' b ; y <- read r ; v <- binary refuse o x y ; ret (RVal v))).
  { apply (chained _ _ n rv_under); [exact (value_kept a sc env env' n E) | apply Ha, E|]. intros n1 r _ R.
    apply (chained _ _ n1 value_under); [apply keeps_read, R | apply runs_refl|]. intros n2 x _ _.
    apply (chained _ _ n2 rv_under); [exact (value_kept b sc env env' n2 E) | apply Hb, E|]. intros n3 q _ _. apply runs_refl. }
  assert (Mixed : runs_as G here h n
    (operands refuse false (map (operator_operand (calls_only T env a b))
        [operand_of N global T sc env a (eval call sc env a); operand_of N global T sc env b (eval call sc env b)])
      (fun rs => match rs with [r; q] => x <- read r ; y <- read q ; v <- binary refuse o x y ; ret (RVal v) | _ => undefined end))
    (operands refuse false (map (operator_operand (calls_only T env a b))
        [operand_of N global T sc env' a (eval call' sc env' a); operand_of N global T sc env' b (eval call' sc env' b)])
      (fun rs => match rs with [r; q] => x <- read r ; y <- read q ; v <- binary refuse o x y ; ret (RVal v) | _ => undefined end))).
  { apply (runs_operands G stores here h); [|intros n' rs _ _; apply runs_refl].
    cbn [map]. inversion U as [|? ? ? ? U1 U2]; subst. inversion U2 as [|? ? ? ? U3 _]; subst.
    constructor; [|constructor; [|constructor]]; apply (operator_runs G stores here h); assumption. }
  destruct o; first [exact Plain | destruct (interfere _); [exact Mixed | exact Plain] | idtac].
  - apply (chained _ _ n rv_under); [exact (value_kept a sc env env' n E) | apply Ha, E|]. intros n1 r _ R.
    apply (chained _ _ n1 anything); [apply (keeps_truth call calls), R | apply runs_truth, R|]. intros n2 x _ _. destruct x; [|apply runs_refl].
    apply (chained _ _ n2 rv_under); [exact (value_kept b sc env env' n2 E) | apply Hb, E|]. intros n3 q _ Q.
    apply (chained _ _ n3 anything); [apply (keeps_truth call calls), Q | apply runs_truth, Q|]. intros n4 y _ _. apply runs_refl.
  - apply (chained _ _ n rv_under); [exact (value_kept a sc env env' n E) | apply Ha, E|]. intros n1 r _ R.
    apply (chained _ _ n1 anything); [apply (keeps_truth call calls), R | apply runs_truth, R|]. intros n2 x _ _. destruct x; [apply runs_refl|].
    apply (chained _ _ n2 rv_under); [exact (value_kept b sc env env' n2 E) | apply Hb, E|]. intros n3 q _ Q.
    apply (chained _ _ n3 anything); [apply (keeps_truth call calls), Q | apply runs_truth, Q|]. intros n4 y _ _. apply runs_refl.
Qed.
Lemma conditional_runs : forall c a b, expression c -> expression a -> expression b -> evaluates (ECond c a b).
Proof.
  intros c a b [Hc _] [Ha _] [Hb _] sc env env' n E. rewrite !eval_conditional. cbv zeta.
  rewrite !(arm_alike sc _ _ _ _ E), !(category_alike sc _ _ _ E).
  apply (chained _ _ n rv_under); [exact (value_kept c sc env env' n E) | apply Hc, E|]. intros n1 r _ R.
  apply (chained _ _ n1 anything); [apply (keeps_truth call calls), R | apply runs_truth, R|]. intros n2 x _ _.
  destruct x; apply runs_take_arm; first [exact (value_kept a sc env env' n2 E) | exact (value_kept b sc env env' n2 E) | apply Ha, E | apply Hb, E].
Qed.

Lemma declaration_runs : forall t x i, initializer i -> executes (SDecl t x i).
Proof.
  intros t x i [Hi Ii] sc kind current env env' k k' n E Kk K. rewrite !exec_declaration.
  assert (Plain : runs_as G here h n (plain_declaration N global layout refuse T call sc env k t x i)
    (plain_declaration N global layout refuse T call' sc env' k' t x i)).
  { unfold plain_declaration. destruct (is_reference t).
    - destruct i as [|e|es|es]; try apply runs_refl.
      apply (chained _ _ n rv_under); [exact (value_kept e sc env env' n E) | apply (proj1 Ii), E|].
      intros n' r L R. apply runs_declare; [exact R | exact E | exact (continues_weaken _ _ _ _ _ L K)].
    - rewrite (local_alike sc t _ _ E). destruct (local_type N sc env t) as [u|]; [|apply runs_refl].
      apply (chained _ _ n value_under); [exact (object_kept i sc env env' u n E) | apply Hi, E|]. intros n' v L V.
      rewrite (declared_alike sc u i _ _ E). apply (runs_with_object _ n' control_under); [exact V | |].
      + intros p. apply (env_keeps_weaken _ _ _ _ _ L Kk). apply env_cons; [exact I | exact (env_runs_ok _ _ E)].
      + intros p. apply (continues_weaken _ _ _ _ _ L K). apply env_plain; [exact I | exact E]. }
  destruct i as [|e|es|es]; [exact Plain | | exact Plain | exact Plain].
  destruct e as [| | | | | | | | | | | | | | | | | | | |cs ps r body| |]; try exact Plain. clear Plain.
  destruct Ii as [_ [Hb _]]. cbn [body_of] in Hb.
  unfold lambda_declaration. destruct (result_of N sc r) as [rk|]; [|apply runs_refl].
  destruct ps as [|[u y] qs]; [apply K, env_with; [apply runs_closure; assumption | exact E]|].
  destruct (String.eqb y "self"); [|apply K, env_with; [apply runs_closure; assumption | exact E]].
  apply K, env_with; [|exact E]. apply runs_recursive. intros self self' S.
  apply runs_closure; [exact Hb | apply env_with; [exact S | exact E]].
Qed.

(* What a statement leaves behind when nothing follows, its own part does. *)
Lemma then_kept : forall n m, keeps_from n control_under (then_ m (ret CNext)) -> keeps_from n control_under m.
Proof.
  intros n m W d s o L S R. specialize (W d s). unfold then_, chain in W. rewrite R in W.
  destruct o as [u c|u ex| |]; [destruct c as [| | |r]; exact (W _ L S eq_refl) | exact (W _ L S eq_refl) | exact I | exact I].
Qed.
Lemma range_runs : forall t xs e a, expression e -> executes a -> executes (SForRange t xs e a).
Proof.
  intros t xs e a [He [_ Ie]] Ha sc kind current env env' k k' n E Kk K. rewrite !exec_range.
  assert (All : keeps_from n control_under (on_reversed e
      (fun a0 => r <- eval call sc env a0 ; ps <- elements r ; for_each (rev ps) (element_body N global layout refuse T call sc env kind current t xs a))
      (forwards N global layout refuse T call sc env e (element_body N global layout refuse T call sc env kind current t xs a)))).
  { pose proof (inner_kept (SForRange t xs e a) sc kind current env env' n E) as W. rewrite exec_range in W. exact (then_kept _ _ W). }
  apply (runs_then G stores here h); [exact All | clear All | apply K, E].
  set (body := element_body N global layout refuse T call sc env kind current t xs a).
  set (body' := element_body N global layout refuse T call' sc env' kind current t xs a).
  assert (Bk : forall n' p, keeps_from n' control_under (body p)).
  { intros n' p. unfold body, element_body.
    assert (In : env_keeps n' control_under (fun env => exec_stmt call sc kind current env a (fun _ => ret CNext)))
      by (intros e' He'; apply (proj1 (proj2 kept) a); [exact He' | apply ret_next]).
    destruct xs as [|x [|y xs]]; first [apply keeps_declare_names | apply keeps_declare]; try exact free; try exact I;
      first [exact (env_runs_ok _ _ E) | exact In]. }
  assert (B : forall n' p, runs_as G here h n' (body p) (body' p)).
  { intros n' p. unfold body, body', element_body.
    assert (In : continues n' (fun env => exec_stmt call sc kind current env a (fun _ => ret CNext))
        (fun env => exec_stmt call' sc kind current env a (fun _ => ret CNext))) by (intros e1 e2 He'; apply inner_runs; assumption).
    destruct xs as [|x [|y xs]]; first [apply runs_declare_names | apply runs_declare]; first [exact I | exact E | exact In]. }
  assert (O : forall n' r, runs_as G here h n' (ps <- elements r ; for_each ps body) (ps <- elements r ; for_each ps body')).
  { intros n' r. apply (chained _ _ n' anything); [apply keeps_elements | apply runs_refl|]. intros n'' ps _ _.
    apply (runs_for_each G stores here h); [exact Bk | exact B]. }
  assert (Forwards : runs_as G here h n (forwards N global layout refuse T call sc env e body) (forwards N global layout refuse T call' sc env' e body')).
  { unfold forwards. cbv zeta. apply (chained _ _ n rv_under); [exact (value_kept e sc env env' n E) | apply He, E|]. intros n' r _ R.
    destruct r as [v|p|p]; [destruct v|..]; cbv beta iota; try apply O;
      apply (runs_cell G stores here h); try (intros q; apply O); first [exact R | apply under_vec; exact R]. }
  destruct e as [| | | | | | | | | |f es| | | | | | | | | | | |]; try exact Forwards. destruct f; try exact Forwards.
  destruct es as [|e [|e' es]]; try exact Forwards. cbn [on_reversed]. destruct (String.eqb _ "std::views::reverse"); [|exact Forwards].
  apply Forall_inv in Ie.
  apply (chained _ _ n rv_under); [exact (value_kept e sc env env' n E) | apply Ie, E|]. intros n' r _ _.
  apply (chained _ _ n' anything); [apply keeps_elements | apply runs_refl|]. intros n'' ps _ _.
  apply (runs_for_each G stores here h); [exact Bk | exact B].
Qed.
Lemma switch_runs : forall e gs, expression e -> Forall (fun g => executes (snd g)) gs -> executes (SSwitch e gs).
Proof.
  intros e gs [He _] Hg sc kind current env env' k k' n E Kk K. rewrite !exec_switch.
  apply (chained _ _ n rv_under); [exact (value_kept e sc env env' n E) | apply He, E|]. intros n' r L R.
  apply (chained _ _ n' value_under); [apply keeps_read, R | apply runs_refl|]. intros n'' v L' _.
  apply (runs_then G stores here h); [| |apply (continues_weaken _ n); [lia | exact K | exact E]].
  - apply keeps_switch. clear Hg. induction gs as [|[ls a] gs IH]; [constructor|]. cbn [switch_groups map snd].
    constructor; [exact (inner_kept a sc kind current env env' n'' E) | exact IH].
  - apply (runs_switch G stores here h). induction Hg as [|[ls a] gs Ha Hg IH]; [constructor|]. cbn [switch_groups snd] in *.
    constructor; [|exact IH]. split; [reflexivity|]. cbn [snd]. split; [exact (inner_kept a sc kind current env env' n'' E) | apply inner_runs; assumption].
Qed.
Lemma try_runs : forall a hs, executes a -> Forall (fun h => executes (snd h)) hs -> executes (STry a hs).
Proof.
  intros a hs Ha Hh sc kind current env env' k k' n E Kk K. rewrite !exec_try.
  apply (runs_then G stores here h); [| |apply K, E].
  - apply keeps_catching; [exact (inner_kept a sc kind current env env' n E)|]. intros ex m. clear Hh.
    induction hs as [|[t s] hs IH]; cbn [handler]; [discriminate|].
    destruct (catches t ex); [|exact IH]. intros M. injection M as <-. exact (inner_kept s sc kind (Some ex) env env' n E).
  - apply (runs_catching G stores here h _ n control_under); [exact (inner_kept a sc kind current env env' n E) | apply inner_runs; assumption|].
    intros ex. induction Hh as [|[t s] hs Hs Hh IH]; cbn [handler]; [exact I|]. cbn [snd] in Hs.
    destruct (catches t ex); [apply inner_runs; assumption | exact IH].
Qed.
Lemma return_runs : forall o, held expression o -> executes (SReturn o).
Proof.
  intros [e|] H sc kind current env env' k k' n E Kk K; [|apply runs_refl]. destruct H as [He _]. rewrite !exec_return.
  assert (Plain : runs_as G here h n (r <- eval call sc env e ; finish layout refuse kind r) (r <- eval call' sc env' e ; finish layout refuse kind r)).
  { apply (chained _ _ n rv_under); [exact (value_kept e sc env env' n E) | apply He, E|]. intros n' r _ _. apply runs_refl. }
  destruct e; try exact Plain. destruct kind; [|exact Plain]. look_up E; first [exact Plain | apply runs_refl].
Qed.
Lemma using_runs : forall x t, executes (SUsing x t).
Proof.
  intros x t sc kind current env env' k k' n E Kk K.
  change (runs_as G here h n
    (match declared_like t with Some y => match assoc y env with Some (BObj _ p) | Some (BRef _ p) => k ((x, BTypeOf p) :: env)%list | _ => undefined end
     | None => match resolved N sc t with Some u => k ((x, BType u) :: env)%list | None => undefined end end)
    (match declared_like t with Some y => match assoc y env' with Some (BObj _ p) | Some (BRef _ p) => k' ((x, BTypeOf p) :: env')%list | _ => undefined end
     | None => match resolved N sc t with Some u => k' ((x, BType u) :: env')%list | None => undefined end end)).
  destruct (declared_like t) as [y|]; [look_up E | destruct (resolved N sc t)]; try apply runs_refl;
    apply K, env_plain; first [exact I | exact E].
Qed.

(* A part whose own form needs no clauses. *)
Ltac simple_form := split; [intros sc env env' n E | split; exact I].
Theorem syntax_runs : (forall e, expression e) /\ (forall s, executes s) /\ (forall i, initializer i) /\ (forall c, condition_ c).
Proof.
  apply syntax_induction.
  (* EInt *)
  - intros z s. simple_form. apply runs_refl.
  (* EBool *)
  - intros b. simple_form. apply runs_refl.
  (* EStr *)
  - intros s. simple_form. apply runs_refl.
  (* EChr *)
  - intros z. simple_form. apply runs_refl.
  (* ENull *)
  - simple_form. apply runs_refl.
  (* EThis *)
  - simple_form. change (runs_as G here h n
      (match this_place env with Some p => ret (RVal (VPtr (Some p))) | None => undefined end : exec rv)
      (match this_place env' with Some p => ret (RVal (VPtr (Some p))) | None => undefined end : exec rv)).
    rewrite (this_alike _ _ E). apply runs_refl.
  (* EId *)
  - intros x ts. simple_form. rewrite !eval_name. destruct (String.eqb x "std::is_same_v"); [|rewrite (variable_alike sc x _ _ E); apply runs_refl].
    destruct ts as [|[a [|u us]| | | | | | | | ] [|b [|c ts]]]; try apply runs_refl. look_up E; apply runs_refl.
  (* EMember *)
  - intros a f [Ha _]. split; [|split; [exact I | exact Ha]]. intros sc env env' n E. rewrite !eval_member.
    apply (chained _ _ n rv_under); [exact (value_kept a sc env env' n E) | apply Ha, E|]. intros n' r _ _. apply runs_refl.
  (* EArrow *)
  - intros a f [Ha _]. split; [|split; [exact I | exact Ha]]. intros sc env env' n E. rewrite !eval_arrow.
    apply (chained _ _ n rv_under); [exact (value_kept a sc env env' n E) | apply Ha, E|]. intros n' r _ R.
    apply (chained _ _ n' rv_under); [apply (keeps_arrow call calls), R | apply runs_arrow, R|]. intros n'' q _ _. apply runs_refl.
  (* EIndex *)
  - intros a b [Ha _] [Hb _]. simple_form. rewrite !eval_index.
    apply (chained _ _ n rv_under); [exact (value_kept a sc env env' n E) | apply Ha, E|]. intros n' r _ R.
    apply (chained _ _ n' rv_under); [exact (value_kept b sc env env' n' E) | apply Hb, E|]. intros n'' q L Q.
    apply runs_index_any; [eapply rv_mono; eassumption | exact Q].
  (* ECall *)
  - intros f es Hf He. split; [exact (call_runs f es Hf He) | split; [exact I | exact (all_expressions es He)]].
  (* EBraced *)
  - intros t es He. simple_form. rewrite !eval_braced. destruct (resolved N sc t) as [u|]; [|apply runs_refl].
    apply (runs_operands G stores here h); [exact (roles_alike es sc env env' (all_expressions _ He) E)|]. intros n' rs _ _. apply runs_refl.
  (* EList *)
  - intros es He. simple_form. rewrite !eval_list.
    apply (chained _ _ n values_under); [exact (arguments_kept es sc env env' n E) | exact (runs_argument_list es sc env env' n (all_expressions _ He) E)|].
    intros n' vs _ _. apply runs_refl.
  (* EUn *)
  - intros o a [Ha _]. simple_form. rewrite !eval_unary.
    apply (chained _ _ n rv_under); [exact (value_kept a sc env env' n E) | apply Ha, E|]. intros n' r _ R.
    destruct o; try apply runs_refl; [|apply runs_dereference, R].
    apply (chained _ _ n' anything); [apply (keeps_truth call calls), R | apply runs_truth, R|]. intros n'' b _ _. apply runs_refl.
  (* EBin *)
  - intros o a b Ha Hb. split; [exact (binary_runs o a b Ha Hb) | split; exact I].
  (* EAssign *)
  - intros a b [Ha _] [Hb _]. simple_form. rewrite !eval_assign.
    apply (chained _ _ n rv_under); [exact (value_kept b sc env env' n E) | apply Hb, E|]. intros n' r _ _.
    apply (chained _ _ n' rv_under); [exact (value_kept a sc env env' n' E) | apply Ha, E|]. intros n'' q _ _. apply runs_refl.
  (* EOpAssign *)
  - intros o a b [Ha _] [Hb _]. simple_form. rewrite !eval_compound.
    apply (chained _ _ n rv_under); [exact (value_kept b sc env env' n E) | apply Hb, E|]. intros n' r _ _.
    apply (chained _ _ n' rv_under); [exact (value_kept a sc env env' n' E) | apply Ha, E|]. intros n'' q _ _. apply runs_refl.
  (* ECond *)
  - intros c a b Hc Ha Hb. split; [exact (conditional_runs c a b Hc Ha Hb) | split; exact I].
  (* ECast *)
  - intros t a [Ha _]. simple_form. rewrite !eval_cast. destruct (resolved N sc t); [|apply runs_refl].
    apply (chained _ _ n rv_under); [exact (value_kept a sc env env' n E) | apply Ha, E|]. intros n' q _ _. apply runs_refl.
  (* EExpand *)
  - intros a _. simple_form. apply runs_refl.
  (* ELambda *)
  - intros cs ps r b Hb. split; [intros sc env env' n E; apply runs_refl | split; [exact Hb | exact I]].
  (* EFunction *)
  - intros i. simple_form. apply runs_refl.
  (* EMethod *)
  - intros a t c i [Ha _]. split; [intros sc env env' n E; apply runs_refl | split; [exact I | exact Ha]].
  (* SSkip *)
  - intros sc kind current env env' k k' n E Kk K. apply K, E.
  (* SSeq *)
  - intros a b Ha Hb sc kind current env env' k k' n E Kk K. apply Ha; [exact E | |].
    + intros e He. exact (proj1 (proj2 kept) b sc kind current e k n He Kk).
    + intros e e' He. apply Hb; assumption.
  (* SBlock *)
  - intros a Ha sc kind current env env' k k' n E Kk K.
    apply (runs_then G stores here h); [exact (inner_kept a sc kind current env env' n E) | apply inner_runs; assumption | apply K, E].
  (* SExpr *)
  - intros e [He _] sc kind current env env' k k' n E Kk K.
    apply (chained _ _ n rv_under); [exact (value_kept e sc env env' n E) | apply He, E|]. intros n' _ L _.
    apply (continues_weaken _ _ _ _ _ L K), E.
  (* SDecl *)
  - exact declaration_runs.
  (* SBind *)
  - intros t xs e [He _] sc kind current env env' k k' n E Kk K.
    apply (chained _ _ n rv_under); [exact (value_kept e sc env env' n E) | apply He, E|]. intros n' r L R.
    apply runs_declare_names; [exact R | exact E | exact (continues_weaken _ _ _ _ _ L K)].
  (* SUsing *)
  - exact using_runs.
  (* SStaticAssert *)
  - intros sc kind current env env' k k' n E Kk K. apply K, E.
  (* SReturn *)
  - exact return_runs.
  (* SReturnList *)
  - intros es He sc kind current env env' k k' n E Kk K. rewrite !exec_return_list. destruct kind as [t|]; [|apply runs_refl].
    apply (chained _ _ n values_under); [exact (arguments_kept es sc env env' n E) | exact (runs_argument_list es sc env env' n (all_expressions _ He) E)|].
    intros n' vs _ _. apply runs_refl.
  (* SIf *)
  - intros b f c s s' Hf [Hc _] Hs Hs' sc kind current env env' k k' n E Kk K. rewrite !exec_if.
    assert (Arms : env_keeps n control_under (fun env => test call sc env c (fun env x => if x
        then exec_stmt call sc kind current env s (fun _ => ret CNext) else exec_stmt call sc kind current env s' (fun _ => ret CNext)))).
    { intros e He. apply condition_kept; [exact He|]. intros e' x He'.
      destruct x; [apply (proj1 (proj2 kept) s) | apply (proj1 (proj2 kept) s')]; first [exact He' | apply ret_next]. }
    apply (runs_then G stores here h); [exact (statement_kept f sc kind current env env' _ n E Arms) | | apply K, E].
    apply Hf; [exact E | exact Arms|]. intros e e' He. apply Hc; [exact He|]. intros i i' [|] Hi; apply inner_runs; assumption.
  (* SWhile *)
  - intros [e|t x e] s [Hc Ic] Hs sc kind current env env' k k' n E Kk K.
    + rewrite !exec_while.
      assert (C : keeps_from n anything (r <- eval call sc env e ; truth call (casts T) r)).
      { apply (keeps_chain _ _ n rv_under); [exact (value_kept e sc env env' n E)|]. intros n' r _ R. apply (keeps_truth call calls), R. }
      apply (runs_then G stores here h); [| |apply K, E].
      * apply keeps_repeat; [exact C | exact (inner_kept s sc kind current env env' n E) | apply keeps_ret; [exact mono_control | exact I]].
      * apply (runs_repeat G stores here h);
          [exact C | exact (inner_kept s sc kind current env env' n E) | apply keeps_ret; [exact mono_control | exact I]
          | | apply inner_runs; assumption | apply runs_refl].
        apply (chained _ _ n rv_under); [exact (value_kept e sc env env' n E) | apply Ic, E|]. intros n' r _ R. apply runs_truth, R.
    + rewrite !exec_while_declaring.
      assert (B : keeps_from n control_under (test call sc env (CDecl t x e)
        (fun env x => if x then exec_stmt call sc kind current env s (fun _ => ret CNext) else ret CBreak))).
      { apply condition_kept; [exact (env_runs_ok _ _ E)|]. intros e' [|] He';
          [apply (proj1 (proj2 kept) s); [exact He' | apply ret_next] | apply keeps_ret; [exact mono_control | exact I]]. }
      apply (runs_then G stores here h); [| |apply K, E].
      * apply keeps_repeat; [apply keeps_ret; [apply mono_anything | exact I] | exact B | apply keeps_ret; [exact mono_control | exact I]].
      * apply (runs_repeat G stores here h); [apply keeps_ret; [apply mono_anything | exact I] | exact B | apply keeps_ret; [exact mono_control | exact I]
          | apply runs_refl | | apply runs_refl].
        apply Hc; [exact E|]. intros i i' [|] Hi; [apply inner_runs; assumption | apply runs_refl].
  (* SFor *)
  - intros f c e s Hf [Hc _] [He _] Hs sc kind current env env' k k' n E Kk K. rewrite !exec_for.
    assert (C : forall i, env_ok i -> keeps_from n anything (r <- eval call sc i c ; truth call (casts T) r)).
    { intros i Hi. apply (keeps_chain _ _ n rv_under); [apply (proj1 (proj1 kept c)), Hi|]. intros n' r _ R. apply (keeps_truth call calls), R. }
    assert (St : forall i, env_ok i -> keeps_from n control_under (_ <- eval call sc i e ; ret CNext)).
    { intros i Hi. apply (keeps_chain _ _ n rv_under); [apply (proj1 (proj1 kept e)), Hi|]. intros n' r _ _.
      apply keeps_ret; [exact mono_control | exact I]. }
    assert (Bo : forall i, env_ok i -> keeps_from n control_under (exec_stmt call sc kind current i s (fun _ => ret CNext))).
    { intros i Hi. apply (proj1 (proj2 kept) s); [exact Hi | apply ret_next]. }
    assert (Loop : env_keeps n control_under (fun env => repeat (r <- eval call sc env c ; truth call (casts T) r)
        (exec_stmt call sc kind current env s (fun _ => ret CNext)) (_ <- eval call sc env e ; ret CNext)))
      by (intros i Hi; apply keeps_repeat; [apply C, Hi | apply Bo, Hi | apply St, Hi]).
    apply (runs_then G stores here h); [exact (statement_kept f sc kind current env env' _ n E Loop) | | apply K, E].
    apply Hf; [exact E | exact Loop|]. intros i i' Hi. pose proof (env_runs_ok _ _ Hi) as Oi.
    apply (runs_repeat G stores here h); [apply C, Oi | apply Bo, Oi | apply St, Oi | | apply inner_runs; assumption |].
    + apply (chained _ _ n rv_under); [exact (value_kept c sc i i' n Hi) | apply Hc, Hi|]. intros n' r _ R. apply runs_truth, R.
    + apply (chained _ _ n rv_under); [exact (value_kept e sc i i' n Hi) | apply He, Hi|]. intros n' r _ _. apply runs_refl.
  (* SForRange *)
  - exact range_runs.
  (* SSwitch *)
  - exact switch_runs.
  (* SBreak *)
  - intros sc kind current env env' k k' n E Kk K. apply runs_refl.
  (* SContinue *)
  - intros sc kind current env env' k k' n E Kk K. apply runs_refl.
  (* SThrow *)
  - intros o _ sc kind current env env' k k' n E Kk K. apply runs_refl.
  (* STry *)
  - exact try_runs.
  (* INone *)
  - split; [intros sc env env' t n E; apply runs_refl | exact I].
  (* IEq *)
  - intros e He. split; [|exact He]. intros sc env env' t n E.
    apply (chained _ _ n rv_under); [exact (value_kept e sc env env' n E) | apply (proj1 He), E|]. intros n' r _ _. apply runs_refl.
  (* IParen *)
  - intros es He. split; [|exact (all_expressions es He)]. intros sc env env' t n E.
    apply (runs_operands G stores here h value); [exact (initial_roles_alike es sc env env' (all_expressions _ He) E)|]. intros n' rs _ _. apply runs_refl.
  (* IBrace *)
  - intros es He. split; [|exact I]. intros sc env env' t n E.
    apply (runs_operands G stores here h value); [exact (initial_roles_alike es sc env env' (all_expressions _ He) E)|]. intros n' rs _ _. apply runs_refl.
  (* CExpr *)
  - intros e [He _]. split; [|exact He]. intros sc env env' k k' n E K.
    apply (chained _ _ n rv_under); [exact (value_kept e sc env env' n E) | apply He, E|]. intros n' r L R.
    apply (chained _ _ n' anything); [apply (keeps_truth call calls), R | apply runs_truth, R|]. intros n'' b L' _.
    apply (runs_weaken _ _ _ _ n); [lia | apply K, E].
  (* CDecl *)
  - intros t x e [He _]. split; [|exact I]. intros sc env env' k k' n E K. rewrite !test_declaration.
    apply (chained _ _ n rv_under); [exact (value_kept e sc env env' n E) | apply He, E|]. intros n' r L R.
    apply runs_declare; [exact R | exact E|]. intros i i' Hi. pose proof Hi as Hj.
    destruct Hj as [|[y b] [y' b'] i i' [Y B] Hj]; [apply runs_refl|]. cbn [fst snd] in Y, B. subst y'.
    destruct b, b'; cbn [binding_runs] in B; try discriminate B; try apply runs_refl; injection B as; subst;
      (apply (chained _ _ n' anything); [apply (keeps_truth call calls); exact I | apply runs_truth; exact I|];
       intros m z L' _; apply (runs_weaken _ _ _ _ n); [lia | apply K, Hi]).
Qed.

(* ------------------------------------------------------------------------ *)
(* Whole functions.                                                          *)

Lemma evaluation_runs : forall e sc env env' n, env_runs env env' -> runs_as G here h n (eval call sc env e) (eval call' sc env' e).
Proof. intros e. exact (proj1 (proj1 syntax_runs e)). Qed.
Lemma initialization_runs : forall i sc env env' t n, env_runs env env' ->
  runs_as G here h n (init_value call sc env t i) (init_value call' sc env' t i).
Proof. intros i. exact (proj1 (proj1 (proj2 (proj2 syntax_runs)) i)). Qed.
Lemma execution_runs : forall s sc kind env env' n, env_runs env env' ->
  runs_as G here h n (exec_stmt call sc kind None env s (fun _ => ret CNext)) (exec_stmt call' sc kind None env' s (fun _ => ret CNext)).
Proof. intros s sc kind env env' n E. apply inner_runs; [apply (proj1 (proj2 syntax_runs)) | exact E]. Qed.

Local Abbreviation complete := (complete N global layout refuse T).
Local Abbreviation init_members := (init_members N global layout refuse T).
Lemma runs_complete : forall A sc f args n (k k' : list rv -> exec A), rvs_under n args ->
  (forall n' rs, n <= n' -> rvs_under n' rs -> runs_as G here h n' (k rs) (k' rs)) ->
  runs_as G here h n (complete call sc f args k) (complete call' sc f args k').
Proof.
  intros A sc f args n k k'. unfold NativeCxxSemantics.complete.
  revert n args k k'. induction (fn_defaults f) as [|d ds IH]; intros n [|a args] k k' R K.
  - apply K; [lia | constructor].
  - apply runs_refl.
  - destruct d as [e|]; [|apply runs_refl].
    apply (chained _ _ n rv_under); [exact (value_kept e sc [] [] n (Forall2_nil _)) | apply evaluation_runs; constructor|]. intros n' r L Hr.
    cbv beta. apply (IH n' [] (fun rs => k (r :: rs)) (fun rs => k' (r :: rs))); [constructor|]. intros n'' rs L' Rs. apply K; [lia|].
    constructor; [eapply rv_mono; [|exact Hr]; lia | exact Rs].
  - apply Forall_cons_iff in R as [Ra R].
    destruct d; (apply (IH n args (fun rs => k (a :: rs)) (fun rs => k' (a :: rs))); [exact R|]; intros n'' rs L' Rs; apply K; [exact L'|];
      constructor; [eapply rv_mono; [exact L' | exact Ra] | exact Rs]).
Qed.
Lemma runs_init_members : forall sc env env' this inits fields n, env_runs env env' ->
  runs_as G here h n (init_members call sc env this inits fields) (init_members call' sc env' this inits fields).
Proof.
  intros sc env env' this inits fields n E. revert n. induction fields as [|f fields IH]; intros n;
    cbn [NativeCxxSemantics.init_members]; [apply runs_refl|].
  destruct (intern N (fld_name f)); [|apply runs_refl]. destruct (resolved N sc (fld_type f)) as [t|]; [|apply runs_refl].
  apply (chained _ _ n value_under).
  - destruct (assoc (fld_name f) inits) as [i|]; [|exact (object_kept (fld_init f) sc [] [] t n (Forall2_nil _))].
    destruct (is_reference (fld_type f)); [|exact (object_kept i sc env env' t n E)].
    destruct i as [| |es|]; try apply keeps_undefined. destruct es as [|e [|e' es]]; try apply keeps_undefined.
    apply (keeps_chain _ _ n rv_under); [exact (value_kept e sc env env' n E)|]. intros n' q _ _.
    destruct q; try apply keeps_undefined. apply keeps_ret; [exact mono_value | apply under_free; intros; reflexivity].
  - destruct (assoc (fld_name f) inits) as [i|]; [|apply initialization_runs; constructor].
    destruct (is_reference (fld_type f)); [|apply initialization_runs, E].
    destruct i as [| |es|]; try apply runs_refl. destruct es as [|e [|e' es]]; try apply runs_refl.
    apply (chained _ _ n rv_under); [exact (value_kept e sc env env' n E) | apply evaluation_runs, E|]. intros n' q _ _. apply runs_refl.
  - intros n' v _ V. apply (chained _ _ n' anything); [apply keeps_store, V | apply runs_refl|]. intros n'' _ _ _. apply IH.
Qed.

(* The runs of a function end alike, where one does not halt. *)
Theorem run_function_runs : forall f args n, rvs_under n args ->
  runs_as G here h n (run_function N global layout refuse T call f args) (run_function N global layout refuse T call' f args).
Proof.
  intros f args n R. unfold run_function. cbv zeta.
  assert (All : forall m m' : exec rv, runs_as G here h n m m' ->
    runs_as G here h n (if fn_noexcept f then quiet m else m) (if fn_noexcept f then quiet m' else m'))
    by (intros m m' M; destruct (fn_noexcept f); [apply (runs_quiet G here h), M | exact M]).
  destruct (fn_body f) as [body|]; [|apply runs_refl].
  destruct (kind_of N (scope_of f) (fn_return f)) as [kind|]; [|apply runs_refl].
  assert (This : forall p, env_runs [("this"%string, BRef RAny p)] [("this"%string, BRef RAny p)])
    by (intros p; apply env_plain; [exact I | constructor]).
  assert (Run : forall env env' n' args, env_runs env env' -> rvs_under n' args -> runs_as G here h n'
    (complete call (scope_of f) f args (fun args => bind_params N layout refuse (scope_of f) (fn_params f) args env (fun env =>
       c <- exec_stmt call (scope_of f) kind None env body (fun _ => ret CNext) ; returned kind c)))
    (complete call' (scope_of f) f args (fun args => bind_params N layout refuse (scope_of f) (fn_params f) args env' (fun env =>
       c <- exec_stmt call' (scope_of f) kind None env body (fun _ => ret CNext) ; returned kind c)))).
  { intros env env' n' bs E Bs. apply runs_complete; [exact Bs|]. intros n'' rs L Rs. apply runs_bind_params; [exact Rs | exact E|].
    intros e e' He. apply (chained _ _ n'' control_under); [exact (inner_kept body _ kind None e e' n'' He) | apply execution_runs, He|].
    intros m c _ _. apply runs_refl. }
  apply All. destruct (_ || _); [apply Run; [constructor | exact R]|]. destruct (String.eqb (fn_name f) _).
  - destruct (intern N (fn_class f)) as [c|]; [|apply runs_refl]. apply runs_complete; [exact R|].
    intros n' rs L Rs. apply (runs_cell G stores here h).
    + apply under_obj. apply Forall_map. apply Forall_forall. intros x _. apply under_free. intros. reflexivity.
    + intros this. apply runs_bind_params; [exact Rs | apply This|]. intros e e' He.
      apply (chained _ _ n' anything);
        [apply (keeps_init_members refuse N global layout T call calls free globals enumerators), (env_runs_ok _ _ He) | apply runs_init_members, He|].
      intros n1 _ _ _. apply (chained _ _ n1 control_under); [exact (inner_kept body _ _ None e e' n1 He) | apply execution_runs, He|].
      intros n2 ctl _ _. apply runs_refl.
  - destruct args as [|this args]; [apply runs_refl|]. apply Forall_cons_iff in R as [Rt R].
    apply (runs_located G stores here h); [exact Rt|]. intros p. apply Run; [apply This | exact R].
Qed.
End Program.

(* ------------------------------------------------------------------------ *)
(* The calls of a function, given that its tables hold no token and that the
   functions it calls keep the tokens below the counter.                      *)

Section Function.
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
Local Abbreviation run := (fun f args call => run_function N global layout refuse T call f args).

Lemma function_only_calls : forall G, kept_stores G -> forall f args n, rvs_under n args -> only_calls G n (run f args).
Proof. intros G Gk f args n R here h c c' K A. exact (run_function_runs refuse N global layout T c c' G Gk here h K A free globals enumerators f args n R). Qed.

(* The run of a function on a store whose tokens lie below its counter is the
   same with every other callee that answers as `call` does on such stores. *)
Theorem run_function_calls_below : forall call',
  (forall i args d s, rvs_under (next s) args -> state_under s -> call' i args d s = call i args d s) ->
  forall f args d s, rvs_under (next s) args -> state_under s ->
  run_function N global layout refuse T call' f args d s = run_function N global layout refuse T call f args d s.
Proof.
  intros call' Same f args d s R S.
  apply (runs_alike state_under rv (next s) (run f args) (function_only_calls _ under_stores f args _ R) call calls);
    [|apply le_n | exact S].
  intros i bs e t St Rt. exact (Same i bs e t Rt St).
Qed.

(* Each call a function makes, from the first to the last, is on a store of
   any set that holds the store it starts on and that no run leaves, with
   arguments whose tokens lie below the counter there; and where the call
   halts, the function does. *)
Theorem run_function_makes_call : forall G, kept_stores G -> forall f args d s, G s -> rvs_under (next s) args ->
  forall i bs e t, makes_call (fun call => run_function N global layout refuse T call f args d s) call i bs e t ->
  (G t /\ rvs_under (next t) bs) /\
  forall h, run_function N global layout refuse T (answering call i bs e t (halted h)) f args d s = halted h.
Proof.
  intros G Gk f args d s Gs R i bs e t M.
  exact (made_call G rv (next s) (run f args) (function_only_calls G Gk f args _ R) call calls i bs e t d s (le_n _) Gs M).
Qed.
End Function.
End ImportedTokens.

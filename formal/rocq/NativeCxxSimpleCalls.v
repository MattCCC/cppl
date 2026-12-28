(* Resolving a name or selecting a field leaves the store intact even
   when a reference member has to be read. An invalid lookup stays
   invalid in every evaluation order. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations.
From CppL Require NativeCxxUnits NativeCxxQuietOrder.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Fixpoint simple_argument e :=
  match e with
  | EInt _ _ | EBool _ | EChr _ | ENull | EThis => true
  | EMember a _ => names_object a && simple_argument a
  | EId x _ => negb (String.eqb x "std::is_same_v")
  | _ => false
  end.

Lemma inspect_field : forall ref f a d s,
  (exists r, field_access ref f a d s = Some (Returned s r)) \/
  field_access ref f a d s = Some Undefined.
Proof.
  intros ref f [v|p|p] d s; unfold field_access.
  - destruct v; try (right; reflexivity).
    match goal with |- context [field_get f ?fs] => destruct (field_get f fs) as [[]|] end; first [left; eexists; reflexivity|right; reflexivity].
  - destruct ref; [|left; eexists; reflexivity]. unfold chain, peek.
    destruct (fetch (memory s) (member p f)); [left; eexists; reflexivity|right; reflexivity].
  - destruct ref; [|left; eexists; reflexivity]. unfold chain, peek.
    destruct (fetch (memory s) (member p f)); [left; eexists; reflexivity|right; reflexivity].
Qed.

Lemma simple_role : forall e, simple_argument e = true ->
  role_of e <> Action /\ moved_names e = [].
Proof.
  fix IH 1. intros e Simple. destruct e; try discriminate; try (split; [discriminate|reflexivity]).
  apply Bool.andb_true_iff in Simple as [Named Tail]. split.
  - cbn [role_of names_object]. rewrite Named. discriminate.
  - exact (proj2 (IH _ Tail)).
Qed.

(* Check only tokens that can remain constant after initialization.
   The test is independent of the store, including malformed objects. *)
Definition literal_token (e : expr) (m : NativeCxxUnits.taking) : bool :=
  match e with
  | EInt z s => match literal_value z s with Some (VInt _ _) => true | _ => false end
  | EThis => false
  | ENull => match m with NativeCxxUnits.ByValue (RInt _) => false | _ => true end
  | _ => true
  end.
Fixpoint parameter_tokens (es : list expr) (ms : list NativeCxxUnits.taking) : bool :=
  match es with
  | [] => true
  | e :: es => literal_token e (hd NativeCxxUnits.ByReference ms) && parameter_tokens es (tl ms)
  end.

Section Calls.
Variable N : names.
Variable global : string -> option value.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable platform : NativeCxxPlatform.platform.
Variable T : tables.
Variable call : positive -> list rv -> exec rv.
Variables (sc : scope) (env : environment).

Definition argument_role e :=
  operand_of N global T sc env e (eval N global layout platform T call sc env e).
Definition call_roles es := roles_in (drops_self env) argument_role es.

Lemma token_defined : forall e m,
  literal_token e m = true ->
  let u := value_unit platform layout (argument_role e) m in
  kind u = Constant -> ~ NativeCxxQuietOrder.always_bad u.
Proof.
  intros e m Ready u K Bad. specialize (Bad 0 (State [] 0)).
  unfold u in K,Bad. rewrite unit_shape in K,Bad.
  change ((match m with
    | NativeCxxUnits.ByReference => role_of e
    | NativeCxxUnits.ByValue t => NativeCxxUnits.parameter_role (role_of e) (NativeCxxUnits.ByValue t)
    end) = Constant) in K.
  assert (Role : role_of e = Constant)
    by (destruct m as [|[]], (role_of e); first [reflexivity|discriminate]).
  pose proof (NativeCxxQuietOrder.constant_shape e Role) as Shape.
  rewrite Role in K. cbn [act argument_role operand_of] in Bad.
  destruct m as [|[]]; try discriminate K;
    destruct e as [z suffix|b| |c| | | | | | | | | | | | | | | | | | | ];
    try destruct Shape; try discriminate Ready; try discriminate Bad.
  all: cbn [literal_token] in Ready;
    destruct (literal_value z suffix) as [[]|] eqn:Lit; try discriminate Ready;
    cbn [eval] in Bad; rewrite Lit in Bad; discriminate.
Qed.

Lemma list_tokens : forall es ms,
  parameter_tokens (filter (fun e => negb (drops_self env e)) es) ms = true ->
  forall u, In u (prepared (value_unit platform layout) ms (call_roles es)) ->
  kind u = Constant -> ~ NativeCxxQuietOrder.always_bad u.
Proof.
  induction es as [|e es IH]; intros ms Tokens u Here Role Bad; [destruct ms;contradiction|].
  unfold call_roles in Here. cbn [filter] in Tokens. cbn [roles_in] in Here.
  destruct (drops_self env e); [exact (IH _ Tokens u Here Role Bad)|].
  cbn [negb filter parameter_tokens] in Tokens. apply andb_true_iff in Tokens as [One Rest].
  destruct ms as [|m ms]; destruct Here as [<-|Here].
  - apply (token_defined e NativeCxxUnits.ByReference One Role).
    intros d s. rewrite unit_shape. cbn [act]. unfold chain at 1. rewrite Bad. reflexivity.
  - exact (IH [] Rest u Here Role Bad).
  - exact (token_defined e m One Role Bad).
  - exact (IH ms Rest u Here Role Bad).
Qed.

Theorem quiet_parameters : forall A es ms,
  parameter_tokens (filter (fun e => negb (drops_self env e)) es) ms = true ->
  let us := call_roles es in
  let ws := prepared (value_unit platform layout) ms us in
  interfere ws = false -> forall order run, arranged A ws order run ->
  forall k d s, run k d s = argument_units platform layout (Some ms) us k d s.
Proof.
  intros A es ms Tokens us ws Quiet order run Plan k d s.
  destruct (NativeCxxQuietOrder.prepared_cases N global layout platform T call
    A sc env es ms Quiet order run Plan k d s) as [Exact|(_ & u & Here & Role & Bad)].
  - exact Exact.
  - exact (False_rect _ (list_tokens es ms Tokens u Here Role Bad)).
Qed.

Lemma simple_read : forall e, simple_argument e = true ->
  forall d s, inspection d s (argument_role e).
Proof.
  fix IH 1. intros e H d s. destruct e; try discriminate H; unfold inspection, argument_role;
    cbn [operand_of act]; try (left; eexists; reflexivity).
  - cbn [eval]. destruct (literal_value z l); [left; eexists; reflexivity|right; reflexivity].
  - cbn [eval]. destruct (this_place env); [left; eexists; reflexivity|right; reflexivity].
  - cbn [simple_argument] in H. apply Bool.negb_true_iff in H. rewrite eval_name, H.
    unfold variable_named.
    destruct (assoc s0 env) as [[| | | |]|]; try (left; eexists; reflexivity); try (right; reflexivity).
    destruct (existsb _ _).
    + destruct (this_place env), (intern N s0); try (right; reflexivity). apply inspect_field.
    + destruct (enumerator N sc s0); [left; eexists; reflexivity|].
      destruct (scoped_lookup global sc s0); [left; eexists; reflexivity|right; reflexivity].
  - apply Bool.andb_true_iff in H as [_ Tail].
    specialize (IH e Tail d s). unfold inspection, argument_role in IH. cbn [operand_of act] in IH.
    rewrite eval_member. unfold chain at 1 2.
    destruct IH as [[a Read]|Bad]; [rewrite Read|right; now rewrite Bad].
    destruct (intern N s0); [apply inspect_field|right; reflexivity].
Qed.

Lemma simple_arguments : forall es, forallb simple_argument es = true ->
  changing (call_roles es) = false /\ forall d s, Forall (inspection d s) (call_roles es).
Proof.
  intros es Simple. unfold call_roles.
  induction es as [|e es IH]; [split; [reflexivity|intros; constructor]|].
  apply Bool.andb_true_iff in Simple as [One Rest]. destruct (IH Rest) as [Stable Each].
  cbn [roles_in]. destruct (drops_self env e); [auto|]. split.
  - destruct (simple_role _ One) as [Kind Names]. cbn [changing argument_role operand_of kind spent].
    rewrite Names. destruct (role_of e); [exact Stable|exact Stable|contradiction].
  - intros d s. constructor; [now apply simple_read|apply Each].
Qed.

Definition call_with_modes (modes : option (list NativeCxxUnits.taking)) (i : positive) (es : list expr) :=
  argument_units platform layout modes (call_roles es) (call i).

Lemma direct_with_modes : forall i es,
  eval N global layout platform T call sc env (ECall (EFunction i) es) =
    call_with_modes (modes_for (param_kinds T) i (filter (fun e => negb (drops_self env e)) es)) i es.
Proof. reflexivity. Qed.

(* At the raw operand interface the continuation receives the original locations
   and values. By-value parameters can copy, move or convert before dispatch. *)
Theorem simple_call_order : forall i es, forallb simple_argument es = true ->
  forall order, Permutation order (call_roles es) ->
    (exists run, arranged rv (call_roles es) order run) /\
    forall run, arranged rv (call_roles es) order run -> forall d s,
    run (call i) d s = call_with_modes None i es d s.
Proof.
  intros i es Simple order Perm. split; [now apply every_order|].
  intros run Plan d s. destruct (simple_arguments _ Simple) as [Stable Each].
  rewrite (inspect_order _ _ _ _ Plan _ _ (Each d s)).
  change (in_turn false (call_roles es) (call i) d s =
    operands platform false (call_roles es) (call i) d s).
  unfold operands, interfere. rewrite Stable. destruct (concerned (call_roles es)) as [|[|]]; reflexivity.
Qed.

Theorem unprepared_call_order : forall i es, modes_for (param_kinds T) i (filter (fun e => negb (drops_self env e)) es) = None ->
  forallb simple_argument es = true ->
  forall order, Permutation order (call_roles es) ->
    (exists run, arranged rv (call_roles es) order run) /\
    forall run, arranged rv (call_roles es) order run -> forall d s,
    run (call i) d s = eval N global layout platform T call sc env (ECall (EFunction i) es) d s.
Proof.
  intros i es Modes Simple order Perm.
  rewrite direct_with_modes, Modes. exact (simple_call_order i es Simple order Perm).
Qed.
End Calls.

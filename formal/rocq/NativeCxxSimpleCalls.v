(* Resolving a name or selecting a field leaves the store intact even
   when a reference member has to be read. An invalid lookup stays
   invalid in every evaluation order. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations.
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

Theorem simple_call_order : forall i es, forallb simple_argument es = true ->
  forall order, Permutation order (call_roles es) ->
    (exists run, arranged rv (call_roles es) order run) /\
    forall run, arranged rv (call_roles es) order run -> forall d s,
    run (call i) d s = eval N global layout platform T call sc env (ECall (EFunction i) es) d s.
Proof.
  intros i es Simple order Perm. split; [now apply every_order|].
  intros run Plan d s. destruct (simple_arguments _ Simple) as [Stable Each].
  rewrite (inspect_order _ _ _ _ Plan _ _ (Each d s)), eval_function.
  change (in_turn false (call_roles es) (call i) d s =
    operands platform false (call_roles es) (call i) d s).
  unfold operands, interfere. rewrite Stable. destruct (concerned (call_roles es)) as [|[|]]; reflexivity.
Qed.
End Calls.

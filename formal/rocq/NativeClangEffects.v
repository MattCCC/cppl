(* Statement-position effects over the same typed expression environment.
   Assignments are allowed only to existing scalar value-parameter slots;
   nested side effects and aliased lvalues cannot enter the pure evaluator. *)
From Stdlib Require Import List Bool Arith ZArith.
From CppL Require Import NativeExecution NativeArithmeticExecution NativeClangExpressions
  NativeClangFragment NativeExpressionObligations.
Import ListNotations ArithmeticExecution ClangFragmentRefinement ClangExpressionLowering.
Module ClangEffects.
Inductive lowered_action := Discard : expression -> lowered_action
  | Assign : integer_type -> nat -> expression -> lowered_action.
Definition lower_action nodes ann id : option lowered_action :=
  match get_node nodes id, annotation_at ann id with
  | Some (mk_node CExpression [lhs;rhs]), Some (AAssign t) =>
      match get_node nodes lhs, annotation_at ann lhs, candidate nodes ann rhs with
      | Some (mk_node CExpression []), Some (ALocal u slot), Some e =>
          if supported_type t && same_type t u && same_result t e
          then Some (Assign t slot e) else None
      | _, _, _ => None end
  | _, _ => option_map Discard (candidate nodes ann id) end.
Definition action_covered nodes ann id :=
  match lower_action nodes ann id with Some _ => true | None => false end.
Theorem action_coverage_exact : forall nodes ann id,
  action_covered nodes ann id = true <-> exists a, lower_action nodes ann id = Some a.
Proof.
  intros. unfold action_covered. destruct (lower_action nodes ann id) as [a|]; split; intro H.
  - exists a; reflexivity.
  - reflexivity.
  - discriminate.
  - destruct H as [a H]. discriminate.
Qed.
Theorem assignment_not_pure : forall fuel nodes ann id t,
  annotation_at ann id = Some (AAssign t) -> lower_expression fuel nodes ann id = None.
Proof.
  intros [|fuel] nodes ann id t E; [reflexivity|]. cbn [lower_expression]. rewrite E.
  destruct (get_node nodes id) as [[tag cs]|]; [destruct tag|]; try reflexivity.
  all: destruct cs as [|x [|y [|z cs]]]; reflexivity.
Qed.
Definition set_slot (env : environment) slot v : environment :=
  fun id => if Nat.eqb id slot then Some v else env id.
Lemma set_slot_same : forall env slot v, set_slot env slot v slot = Some v.
Proof. intros. unfold set_slot. now rewrite Nat.eqb_refl. Qed.
Lemma set_slot_other : forall env slot v id,
  id <> slot -> set_slot env slot v id = env id.
Proof. intros. unfold set_slot. apply Nat.eqb_neq in H. now rewrite H. Qed.
Definition assign (t : integer_type) slot (rhs : expression) : computation environment unit := fun env =>
  match read_local env t slot, evaluate env rhs with
  | Some _, Some v => match select_type t v with
      | Some w => Returned (set_slot env slot w) tt
      | None => Undefined end
  | _, _ => Undefined end.
Definition execute_action a : computation environment unit :=
  match a with Discard e => discard (fun env : environment => env) e
  | Assign t slot e => assign t slot e end.
Definition effect_action_leaf nodes ann id : computation environment unit :=
  match lower_action nodes ann id with Some a => execute_action a | None => fun _ => Undefined end.
Theorem assignment_exact : forall t slot e env out,
  assign t slot e env = Returned out tt <->
  exists old v z, read_local env t slot = Some old /\ evaluate env e = Some v /\
    as_type t v = Some z /\ out = set_slot env slot v.
Proof.
  intros t slot e env out. unfold assign, select_type.
  destruct (read_local env t slot) as [old|] eqn:Old;
    destruct (evaluate env e) as [v|] eqn:V; try (split; [discriminate|intros [o [w [z [H [J _]]]]]; discriminate]).
  destruct (as_type t v) as [z|] eqn:Z0.
  - split.
    + intro H. inversion H; subst. exists old,v,z. repeat split; try reflexivity; exact Z0.
    + intros [o [w [k [E [F [G ->]]]]]]. inversion F; subst w. reflexivity.
  - split; [discriminate|]. intros [o [w [k [_ [E [F _]]]]]]. inversion E; subst w. congruence.
Qed.
Theorem assignment_missing_slot_undefined : forall t slot e env,
  env slot = None -> assign t slot e env = Undefined.
Proof. intros. unfold assign, read_local. now rewrite H. Qed.
Theorem assignment_target_type : forall t slot e env out,
  assign t slot e env = Returned out tt ->
  exists v, out slot = Some v /\ value_type v = t /\ fits t (integer v) = true.
Proof.
  intros t slot e env out H. apply assignment_exact in H as [old [v [z [_ [_ [Z0 ->]]]]]].
  apply typed_operand_exact in Z0 as [Ty [Int Fit]]. exists v. split; [apply set_slot_same|].
  split; [exact Ty|now rewrite Int].
Qed.
Theorem assignment_frame : forall t slot e env out id,
  assign t slot e env = Returned out tt -> id <> slot -> out id = env id.
Proof.
  intros t slot e env out id H N. apply assignment_exact in H as [old [v [z [_ [_ [_ ->]]]]]].
  now apply set_slot_other.
Qed.
Theorem assignment_wp : forall t slot e env (Q : environment -> Prop),
  (exists out, assign t slot e env = Returned out tt /\ Q out) <->
  (exists old, read_local env t slot = Some old) /\
  ExpressionObligations.wp env e (fun v => exists z, as_type t v = Some z /\ Q (set_slot env slot v)).
Proof.
  intros t slot e env Q. rewrite ExpressionObligations.wp_exact, ExpressionObligations.accepts_exact. split.
  - intros [out [E Post]]. apply assignment_exact in E as [old [v [z [Read [Eval [Ty ->]]]]]].
    split; [exists old; exact Read|]. exists v. split; [exact Eval|]. exists z. auto.
  - intros [[old Read] [v [Eval [z [Ty Post]]]]]. exists (set_slot env slot v). split; [|exact Post].
    apply assignment_exact. exists old,v,z. auto.
Qed.
Theorem effect_leaf_refused : forall nodes ann id env,
  lower_action nodes ann id = None -> effect_action_leaf nodes ann id env = Undefined.
Proof. intros. unfold effect_action_leaf. now rewrite H. Qed.
Theorem effect_leaf_exact : forall nodes ann id env out,
  effect_action_leaf nodes ann id env = Returned out tt ->
  exists a, lower_action nodes ann id = Some a /\ execute_action a env = Returned out tt.
Proof.
  intros nodes ann id env out H. unfold effect_action_leaf in H.
  destruct (lower_action nodes ann id) as [a|] eqn:A0; [|discriminate]. exists a. auto.
Qed.
End ClangEffects.

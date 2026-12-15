(* Typed expression annotations are separate from the structural cursor tree.
   Lowering checks the node role, child arity, exact operand types and safe
   widening before constructing an expression in NativeArithmeticExecution. *)
From Stdlib Require Import List Bool Arith ZArith.
From CppL Require Import NativeClangFragment NativeClangInventory NativeArithmeticExecution
  NativeExecution NativeStatementExecution NativeStatementSimulation NativeLeafCoverage
  CoreMachineOperations.
Import ListNotations ClangFragmentRefinement ArithmeticExecution.

Module ClangExpressionLowering.
Inductive annotation :=
| ALiteral : integer_type -> Z -> annotation
| ALocal : integer_type -> nat -> annotation
| ATransparent : integer_type -> annotation
| AWiden : integer_type -> annotation
| ABinary : integer_type -> CoreMachineOperations.operation -> annotation
| ACompare : comparison -> annotation
| ANot | AAnd | AOr | AToBool
| AAssign : integer_type -> annotation
| ASelect : integer_type -> annotation.
Definition annotations := list (option annotation).
Definition annotation_at (ann : annotations) i :=
  match nth_error ann i with Some x => x | None => None end.
Definition expression_type (e : expression) : integer_type :=
  match e with
  | Literal t _ | Local t _ | ConvertExact t _ | Binary t _ _ _ | Select t _ _ _ => t
  | Compare _ _ _ _ | Not _ | And _ _ | Or _ _ => boolean_type end.
Definition supported_type (t : integer_type) :=
  (0 <? bits t)%nat && (bits t <=? 64)%nat.
Definition same_result t e := same_type t (expression_type e).
Definition widen_type (source destination : integer_type) : bool :=
  supported_type source && supported_type destination &&
  (if signed destination then
     if signed source then (bits source <=? bits destination)%nat
     else (bits source <? bits destination)%nat
   else if signed source then false else (bits source <=? bits destination)%nat).
Definition binary_candidate t op a b :=
  if supported_type t && same_result t a && same_result t b then Some (Binary t op a b) else None.
Definition compare_candidate c a b :=
  let t := expression_type a in
  if supported_type t && same_result t b then Some (Compare t c a b) else None.
Definition select_candidate t c a b :=
  if supported_type t && same_result t a && same_result t b then Some (Select t c a b) else None.

Fixpoint lower_expression (fuel : nat) (nodes : snapshot) (ann : annotations) id : option expression :=
  match fuel with
  | O => None
  | S k =>
    match get_node nodes id, annotation_at ann id with
    | Some (mk_node CExpression cs), Some a =>
      match a, cs with
      | ALiteral t z, [] => if supported_type t && fits t z then Some (Literal t z) else None
      | ALocal t slot, [] =>
          (* A slot is a declaration identity, not a cursor spelling. *)
          if supported_type t && (slot <? length nodes)%nat then Some (Local t slot) else None
      | ATransparent t, [child] =>
          match lower_expression k nodes ann child with
          | Some e => if same_result t e then Some e else None | None => None end
      | AWiden t, [child] =>
          match lower_expression k nodes ann child with
          | Some e => if widen_type (expression_type e) t then Some (ConvertExact t e) else None
          | None => None end
      | ABinary t op, [lhs; rhs] =>
          match lower_expression k nodes ann lhs, lower_expression k nodes ann rhs with
          | Some x, Some y => binary_candidate t op x y | _, _ => None end
      | ACompare c, [lhs; rhs] =>
          match lower_expression k nodes ann lhs, lower_expression k nodes ann rhs with
          | Some x, Some y => compare_candidate c x y | _, _ => None end
      | ANot, [child] => option_map Not (lower_expression k nodes ann child)
      | AToBool, [child] => option_map (fun e => Not (Not e)) (lower_expression k nodes ann child)
      | AAnd, [lhs; rhs] =>
          match lower_expression k nodes ann lhs, lower_expression k nodes ann rhs with
          | Some x, Some y => Some (And x y) | _, _ => None end
      | AOr, [lhs; rhs] =>
          match lower_expression k nodes ann lhs, lower_expression k nodes ann rhs with
          | Some x, Some y => Some (Or x y) | _, _ => None end
      | ASelect t, [cond; yes; no] =>
          match lower_expression k nodes ann cond, lower_expression k nodes ann yes,
                lower_expression k nodes ann no with
          | Some c, Some x, Some y => select_candidate t c x y | _, _, _ => None end
      | _, _ => None end
    | _, _ => None end
  end.
Definition candidate nodes ann id := lower_expression (S (length nodes)) nodes ann id.
Definition expression_covered nodes ann id :=
  match candidate nodes ann id with Some _ => true | None => false end.
Lemma expression_coverage_exact : forall nodes ann id,
  expression_covered nodes ann id = true <-> exists e, candidate nodes ann id = Some e.
Proof.
  intros nodes ann id. unfold expression_covered.
  destruct (candidate nodes ann id) as [e|]; split; intro H; try discriminate; try reflexivity.
  - exists e. reflexivity.
  - destruct H as [e H]. discriminate.
Qed.
Theorem wrong_role_refused : forall nodes ann id,
  expression_at nodes id = false -> candidate nodes ann id = None.
Proof.
  intros nodes ann id H. unfold expression_at in H. unfold candidate. cbn [lower_expression].
  destruct (get_node nodes id) as [[tag children]|]; [destruct tag|]; try reflexivity; discriminate.
Qed.
Theorem missing_annotation_refused : forall nodes ann id,
  annotation_at ann id = None -> candidate nodes ann id = None.
Proof.
  intros nodes ann id H. unfold candidate. cbn [lower_expression]. rewrite H.
  destruct (get_node nodes id) as [[tag children]|]; [destruct tag|]; reflexivity.
Qed.
Theorem binary_candidate_typed : forall t op a b e,
  binary_candidate t op a b = Some e ->
  e = Binary t op a b /\ expression_type a = t /\ expression_type b = t.
Proof.
  intros t op a b e H. unfold binary_candidate in H.
  destruct (supported_type t && same_result t a && same_result t b) eqn:B; [|discriminate].
  apply andb_true_iff in B as [P Q]. apply andb_true_iff in P as [_ P].
  unfold same_result in *. apply same_type_exact in P, Q. inversion H; subst. auto.
Qed.

Definition covered_program nodes ann (p : fragment) :=
  LeafCoverageRefinement.covered (expression_covered nodes ann)
    (expression_covered nodes ann) (expression_covered nodes ann) p.
Definition translate_pure_body nodes ann root : option fragment :=
  if ClangInventoryRefinement.tree_inventory nodes && Nat.eqb (length nodes) (length ann) then
    match translate_root nodes root with
    | Some p => if covered_program nodes ann p then Some p else None
    | None => None end
  else None.
Theorem translated_body_has_all_leaves : forall nodes ann root p,
  translate_pure_body nodes ann root = Some p ->
  translate_root nodes root = Some p /\ covered_program nodes ann p = true.
Proof.
  intros nodes ann root p H. unfold translate_pure_body in H.
  destruct (ClangInventoryRefinement.tree_inventory nodes && Nat.eqb (length nodes) (length ann)); [|discriminate].
  destruct (translate_root nodes root) as [q|] eqn:Q; [|discriminate].
  destruct (covered_program nodes ann q) eqn:C; [|discriminate]. inversion H; subst. auto.
Qed.

Section Execution.
Context {S : Type}.
Variable locals : S -> environment.
Variable nodes : snapshot.
Variable ann : annotations.
Definition expression_leaf id : computation S value :=
  match candidate nodes ann id with Some e => execute locals e | None => fun _ => Undefined end.
Definition condition_leaf id : computation S bool := bind (expression_leaf id) (fun v => pure (truth v)).
Definition action_leaf id : computation S unit := bind (expression_leaf id) (fun _ => pure tt).
Definition step := machine_step action_leaf condition_leaf expression_leaf.
Theorem expression_leaf_exact : forall id s t v,
  expression_leaf id s = Returned t v <->
  exists e, candidate nodes ann id = Some e /\ t = s /\ evaluates (locals s) e v.
Proof.
  intros id s t v. unfold expression_leaf.
  destruct (candidate nodes ann id) as [e|] eqn:E.
  - rewrite execute_exact. split.
    + intros [T V]. exists e. auto.
    + intros [q [Q H]]. inversion Q; subst. exact H.
  - split; [discriminate|intros [e [H _]]; discriminate].
Qed.
Theorem unsupported_leaf_never_returns : forall id s,
  candidate nodes ann id = None -> expression_leaf id s = Undefined.
Proof. intros. unfold expression_leaf. now rewrite H. Qed.
End Execution.
End ClangExpressionLowering.

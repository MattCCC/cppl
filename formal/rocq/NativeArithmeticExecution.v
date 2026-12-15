(* Typed, side-effect-free integral expression execution. Arithmetic operations
   use the checked machine semantics; unsupported conversions are refused.
   Side-effecting operands and unspecified evaluation orders require another
   semantic rule, not an arbitrary ordering imposed by this evaluator. *)
From Stdlib Require Import List Bool Arith ZArith.
From CppL Require Import MachineDefined CoreMachineOperations NativeExecution.
Import ListNotations.
Local Open Scope Z_scope.

Module ArithmeticExecution.
Record integer_type := IntType { bits : nat; signed : bool }.
Record value := IntValue { value_type : integer_type; integer : Z }.
Definition boolean_type := IntType 1 false.
Definition bool_value (b : bool) := IntValue boolean_type (if b then 1 else 0).
Definition same_type (a b : integer_type) :=
  Nat.eqb (bits a) (bits b) && Bool.eqb (signed a) (signed b).
Lemma same_type_exact : forall a b, same_type a b = true <-> a = b.
Proof.
  intros [w s] [v t]. unfold same_type; simpl.
  rewrite andb_true_iff, Nat.eqb_eq, Bool.eqb_true_iff.
  split; [intros [-> ->]; reflexivity|intro E; inversion E; auto].
Qed.
Definition fits (t : integer_type) (z : Z) :=
  if signed t then signed_fits (bits t) z else unsigned_fits (bits t) z.
Definition make_value (t : integer_type) (z : Z) : option value :=
  if fits t z then Some (IntValue t z) else None.
Definition as_type (t : integer_type) (v : value) : option Z :=
  if same_type t (value_type v) && fits t (integer v) then Some (integer v) else None.
Definition truth (v : value) : bool := negb (Z.eqb (integer v) 0).
Definition checked_operation (t : integer_type) (op : CoreMachineOperations.operation) a b :=
  if signed t then checked_signed_op (bits t) op a b
  else checked_unsigned_op (bits t) op a b.
Definition apply_operation t op (a b : value) : option value :=
  match as_type t a, as_type t b with
  | Some x, Some y =>
      match checked_operation t op x y with
      | Some z => make_value t z | None => None end
  | _, _ => None end.
Inductive comparison := Equal | NotEqual | Less | LessEqual | Greater | GreaterEqual.
Definition compare c x y := match c with
  | Equal => Z.eqb x y | NotEqual => negb (Z.eqb x y)
  | Less => Z.ltb x y | LessEqual => Z.leb x y
  | Greater => Z.ltb y x | GreaterEqual => Z.leb y x end.
Definition apply_comparison t c a b :=
  match as_type t a, as_type t b with
  | Some x, Some y => Some (bool_value (compare c x y))
  | _, _ => None end.

Inductive expression :=
| Literal : integer_type -> Z -> expression
| Local : integer_type -> nat -> expression
| ConvertExact : integer_type -> expression -> expression
| Binary : integer_type -> CoreMachineOperations.operation -> expression -> expression -> expression
| Compare : integer_type -> comparison -> expression -> expression -> expression
| Not : expression -> expression
| And : expression -> expression -> expression
| Or : expression -> expression -> expression
| Select : integer_type -> expression -> expression -> expression -> expression.
Definition environment := nat -> option value.
Definition read_local (env : environment) t slot :=
  match env slot with
  | Some v => match as_type t v with Some _ => Some v | None => None end
  | None => None end.
Definition convert t v := make_value t (integer v).
Definition select_type t v := match as_type t v with Some _ => Some v | None => None end.
Fixpoint evaluate (env : environment) (e : expression) : option value :=
  match e with
  | Literal t z => make_value t z
  | Local t n => read_local env t n
  | ConvertExact t a => match evaluate env a with Some v => convert t v | None => None end
  | Binary t op a b => match evaluate env a, evaluate env b with
      | Some x, Some y => apply_operation t op x y | _, _ => None end
  | Compare t c a b => match evaluate env a, evaluate env b with
      | Some x, Some y => apply_comparison t c x y | _, _ => None end
  | Not a => option_map (fun v => bool_value (negb (truth v))) (evaluate env a)
  | And a b => match evaluate env a with
      | Some v => if truth v then option_map (fun w => bool_value (truth w)) (evaluate env b)
                  else Some (bool_value false)
      | None => None end
  | Or a b => match evaluate env a with
      | Some v => if truth v then Some (bool_value true)
                  else option_map (fun w => bool_value (truth w)) (evaluate env b)
      | None => None end
  | Select t c a b => match evaluate env c with
      | Some v => match (if truth v then evaluate env a else evaluate env b) with
          | Some w => select_type t w | None => None end
      | None => None end
  end.

(* The big-step judgment exposes exactly the operands actually evaluated.
   In particular there is no premise for a short-circuited branch. *)
Inductive evaluates (env : environment) : expression -> value -> Prop :=
| EvalLiteral : forall t z v, make_value t z = Some v -> evaluates env (Literal t z) v
| EvalLocal : forall t n v, read_local env t n = Some v -> evaluates env (Local t n) v
| EvalConvert : forall t a x v, evaluates env a x -> convert t x = Some v -> evaluates env (ConvertExact t a) v
| EvalBinary : forall t op a b x y v, evaluates env a x -> evaluates env b y ->
    apply_operation t op x y = Some v -> evaluates env (Binary t op a b) v
| EvalCompare : forall t c a b x y v, evaluates env a x -> evaluates env b y ->
    apply_comparison t c x y = Some v -> evaluates env (Compare t c a b) v
| EvalNot : forall a x, evaluates env a x -> evaluates env (Not a) (bool_value (negb (truth x)))
| EvalAndFalse : forall a b x, evaluates env a x -> truth x = false -> evaluates env (And a b) (bool_value false)
| EvalAndTrue : forall a b x y, evaluates env a x -> truth x = true -> evaluates env b y ->
    evaluates env (And a b) (bool_value (truth y))
| EvalOrTrue : forall a b x, evaluates env a x -> truth x = true -> evaluates env (Or a b) (bool_value true)
| EvalOrFalse : forall a b x y, evaluates env a x -> truth x = false -> evaluates env b y ->
    evaluates env (Or a b) (bool_value (truth y))
| EvalSelectTrue : forall t c a b x y v, evaluates env c x -> truth x = true -> evaluates env a y ->
    select_type t y = Some v -> evaluates env (Select t c a b) v
| EvalSelectFalse : forall t c a b x y v, evaluates env c x -> truth x = false -> evaluates env b y ->
    select_type t y = Some v -> evaluates env (Select t c a b) v.

Theorem evaluation_complete : forall env e v, evaluates env e v -> evaluate env e = Some v.
Proof.
  intros env e v H. induction H; cbn [evaluate];
    repeat match goal with H : evaluate _ _ = Some _ |- context[evaluate _ _] => rewrite H end;
    try match goal with H : truth _ = _ |- _ => rewrite H end;
    cbn [option_map]; try reflexivity; assumption.
Qed.
Theorem evaluation_sound : forall env e v, evaluate env e = Some v -> evaluates env e v.
Proof.
  intros env e. induction e as [t z|t n|t a IH|t op a IH1 b IH2|t c a IH1 b IH2|
    a IH|a IH1 b IH2|a IH1 b IH2|t c IHc a IHa b IHb]; intros v E; cbn [evaluate] in E.
  - now constructor.
  - now constructor.
  - destruct (evaluate env a) as [x|] eqn:A; [|discriminate]. econstructor; eauto.
  - destruct (evaluate env a) as [x|] eqn:A; [|discriminate].
    destruct (evaluate env b) as [y|] eqn:B; [|discriminate]. econstructor; eauto.
  - destruct (evaluate env a) as [x|] eqn:A; [|discriminate].
    destruct (evaluate env b) as [y|] eqn:B; [|discriminate]. econstructor; eauto.
  - destruct (evaluate env a) as [x|] eqn:A; [|discriminate]. inversion E; subst. constructor; eauto.
  - destruct (evaluate env a) as [x|] eqn:A; [|discriminate]. destruct (truth x) eqn:T.
    + destruct (evaluate env b) as [y|] eqn:B; [|discriminate]. inversion E; subst. eapply EvalAndTrue; eauto.
    + inversion E; subst. eapply EvalAndFalse; eauto.
  - destruct (evaluate env a) as [x|] eqn:A; [|discriminate]. destruct (truth x) eqn:T.
    + inversion E; subst. eapply EvalOrTrue; eauto.
    + destruct (evaluate env b) as [y|] eqn:B; [|discriminate]. inversion E; subst. eapply EvalOrFalse; eauto.
  - destruct (evaluate env c) as [x|] eqn:C; [|discriminate]. destruct (truth x) eqn:T.
    + destruct (evaluate env a) as [y|] eqn:A; [|discriminate]. eapply EvalSelectTrue; eauto.
    + destruct (evaluate env b) as [y|] eqn:B; [|discriminate]. eapply EvalSelectFalse; eauto.
Qed.
Theorem evaluation_exact : forall env e v, evaluate env e = Some v <-> evaluates env e v.
Proof. split; [apply evaluation_sound|apply evaluation_complete]. Qed.
Lemma constructed_value_fits : forall t z v, make_value t z = Some v ->
  value_type v = t /\ integer v = z /\ fits t z = true.
Proof.
  intros t z v E. unfold make_value in E. destruct (fits t z) eqn:F; [|discriminate].
  inversion E; subst. auto.
Qed.
Lemma typed_operand_exact : forall t v z, as_type t v = Some z ->
  value_type v = t /\ integer v = z /\ fits t z = true.
Proof.
  intros t v z E. unfold as_type in E.
  destruct (same_type t (value_type v) && fits t (integer v)) eqn:B; [|discriminate].
  apply andb_true_iff in B as [T F]. apply same_type_exact in T. inversion E; subst. auto.
Qed.
Theorem successful_signed_operation : forall t op a b v,
  signed t = true -> apply_operation t op a b = Some v ->
  integer v = binary_value op (integer a) (integer b) /\ fits t (integer v) = true.
Proof.
  intros t op a b v S E. unfold apply_operation in E.
  destruct (as_type t a) as [x|] eqn:X; [|discriminate].
  destruct (as_type t b) as [y|] eqn:Y; [|discriminate].
  unfold checked_operation in E. rewrite S in E.
  destruct (checked_signed_op (bits t) op x y) as [z|] eqn:Z0; [|discriminate].
  apply constructed_value_fits in E as [_ [V Fit]].
  apply typed_operand_exact in X as [_ [X _]]. apply typed_operand_exact in Y as [_ [Y _]].
  apply signed_op_exact in Z0. split.
  - now rewrite V, X, Y, Z0.
  - now rewrite V.
Qed.
Theorem division_no_zero : forall t a b v,
  apply_operation t Divide a b = Some v -> integer b <> 0.
Proof.
  intros t a b v E. unfold apply_operation in E.
  destruct (as_type t a) as [x|] eqn:X; [|discriminate].
  destruct (as_type t b) as [y|] eqn:Y; [|discriminate].
  apply typed_operand_exact in Y as [_ [Y _]]. rewrite Y.
  unfold checked_operation in E. destruct (signed t).
  - destruct (checked_signed_op (bits t) Divide x y) eqn:D; [|discriminate].
    apply signed_division_is_defined in D. tauto.
  - destruct (checked_unsigned_op (bits t) Divide x y) eqn:D; [|discriminate].
    eapply unsigned_division_is_defined; eauto.
Qed.
Theorem and_short_circuit : forall env a b x,
  evaluate env a = Some x -> truth x = false -> evaluate env (And a b) = Some (bool_value false).
Proof. intros. cbn [evaluate]. now rewrite H, H0. Qed.
Theorem or_short_circuit : forall env a b x,
  evaluate env a = Some x -> truth x = true -> evaluate env (Or a b) = Some (bool_value true).
Proof. intros. cbn [evaluate]. now rewrite H, H0. Qed.

(* Lift only the pure expression fragment into the existing native outcome
   algebra. An unavailable model result is not a successful return. *)
Definition execute {S} (locals : S -> environment) e : computation S value := fun s =>
  match evaluate (locals s) e with Some v => Returned s v | None => Undefined end.
Definition test {S} (locals : S -> environment) e : computation S bool :=
  bind (execute locals e) (fun v => pure (truth v)).
Definition discard {S} (locals : S -> environment) e : computation S unit :=
  bind (execute locals e) (fun _ => pure tt).
Theorem execute_exact : forall S (locals : S -> environment) e s t v,
  execute locals e s = Returned t v <-> t = s /\ evaluates (locals s) e v.
Proof.
  intros S locals e s t v. unfold execute. rewrite <- evaluation_exact.
  destruct (evaluate (locals s) e) as [w|]; split; intro H; try discriminate.
  - inversion H; subst. auto.
  - destruct H as [-> E]. now inversion E.
  - destruct H as [_ E]. discriminate.
Qed.
Theorem execute_state_unchanged : forall S (locals : S -> environment) e s t v,
  execute locals e s = Returned t v -> t = s.
Proof. intros. apply execute_exact in H. tauto. Qed.
End ArithmeticExecution.

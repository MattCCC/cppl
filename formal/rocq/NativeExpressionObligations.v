(* Compositional weakest preconditions for the existing typed, pure expression
   language. These conditions expose each operation and the precise branch
   that is evaluated; a proof of a skipped operand is never required.
   No new machine arithmetic or proof-checking authority is introduced. *)
From Stdlib Require Import List Bool Arith ZArith.
From CppL Require Import NativeArithmeticExecution NativeExecution.
Import ArithmeticExecution.
Module ExpressionObligations.
Definition accepts {A : Type} (r : option A) (Q : A -> Prop) : Prop :=
  match r with Some v => Q v | None => False end.
Lemma accepts_exact : forall A (r : option A) Q,
  accepts r Q <-> exists v, r = Some v /\ Q v.
Proof.
  intros A [v|] Q; simpl; split; intros H.
  - exists v; auto.
  - destruct H as [w [E W]]. inversion E; subst. exact W.
  - contradiction.
  - destruct H as [w [E _]]. discriminate.
Qed.
Fixpoint wp (env : environment) (e : expression) (Q : value -> Prop) {struct e} : Prop :=
  match e with
  | Literal t z => accepts (make_value t z) Q
  | Local t n => accepts (read_local env t n) Q
  | ConvertExact t a => wp env a (fun x => accepts (convert t x) Q)
  | Binary t op a b => wp env a (fun x => wp env b (fun y => accepts (apply_operation t op x y) Q))
  | Compare t c a b => wp env a (fun x => wp env b (fun y => accepts (apply_comparison t c x y) Q))
  | Not a => wp env a (fun x => Q (bool_value (negb (truth x))))
  | And a b => wp env a (fun x => if truth x then wp env b (fun y => Q (bool_value (truth y)))
                                  else Q (bool_value false))
  | Or a b => wp env a (fun x => if truth x then Q (bool_value true)
                                 else wp env b (fun y => Q (bool_value (truth y))))
  | Select t c a b => wp env c (fun x => if truth x
      then wp env a (fun y => accepts (select_type t y) Q)
      else wp env b (fun y => accepts (select_type t y) Q))
  end.
Theorem wp_exact : forall env e Q, wp env e Q <-> accepts (evaluate env e) Q.
Proof.
  intros env e. induction e as [t z|t n|t a IH|t op a IHa b IHb|t c a IHa b IHb|
    a IH|a IHa b IHb|a IHa b IHb|t c IHc a IHa b IHb]; intro Q; cbn [wp evaluate].
  - reflexivity.
  - reflexivity.
  - rewrite IH. destruct (evaluate env a); reflexivity.
  - rewrite IHa. destruct (evaluate env a) as [x|]; cbn [accepts]; [|reflexivity].
    rewrite IHb. destruct (evaluate env b); reflexivity.
  - rewrite IHa. destruct (evaluate env a) as [x|]; cbn [accepts]; [|reflexivity].
    rewrite IHb. destruct (evaluate env b); reflexivity.
  - rewrite IH. destruct (evaluate env a); reflexivity.
  - rewrite IHa. destruct (evaluate env a) as [x|]; cbn [accepts]; [|reflexivity].
    destruct (truth x); [|reflexivity]. rewrite IHb. destruct (evaluate env b); reflexivity.
  - rewrite IHa. destruct (evaluate env a) as [x|]; cbn [accepts]; [|reflexivity].
    destruct (truth x); [reflexivity|]. rewrite IHb. destruct (evaluate env b); reflexivity.
  - rewrite IHc. destruct (evaluate env c) as [x|]; cbn [accepts]; [|reflexivity].
    destruct (truth x).
    + rewrite IHa. destruct (evaluate env a); reflexivity.
    + rewrite IHb. destruct (evaluate env b); reflexivity.
Qed.
Theorem wp_evaluates : forall env e Q,
  wp env e Q <-> exists v, evaluates env e v /\ Q v.
Proof.
  intros. rewrite wp_exact, accepts_exact. split; intros [v [E P]];
    exists v; split; try exact P; [now apply evaluation_sound|now apply evaluation_complete].
Qed.
Theorem wp_consequence : forall env e P Q,
  (forall v, P v -> Q v) -> wp env e P -> wp env e Q.
Proof.
  intros env e P Q H W. apply wp_evaluates in W as [v [E V]].
  apply wp_evaluates. exists v. auto.
Qed.
Theorem wp_conjunction : forall env e P Q,
  wp env e (fun v => P v /\ Q v) <-> wp env e P /\ wp env e Q.
Proof.
  intros. rewrite !wp_exact. destruct (evaluate env e); simpl; tauto.
Qed.
Definition defined env e := wp env e (fun _ => True).
Theorem defined_exact : forall env e, defined env e <-> exists v, evaluate env e = Some v.
Proof.
  intros. unfold defined. rewrite wp_exact, accepts_exact.
  split; intros [v H]; exists v; tauto.
Qed.
Theorem execute_wp : forall S (locals : S -> environment) e s (Q : value -> Prop),
  wp (locals s) e Q <-> exists v, execute locals e s = Returned s v /\ Q v.
Proof.
  intros. rewrite wp_evaluates. split; intros [v [E P]]; exists v; split; try exact P.
  - apply execute_exact. auto.
  - apply execute_exact in E. tauto.
Qed.
Theorem wp_no_undefined : forall S (locals : S -> environment) e s Q,
  wp (locals s) e Q -> execute locals e s <> Undefined.
Proof.
  intros S locals e s Q W U. apply execute_wp with (S:=S) (locals:=locals) (s:=s) in W.
  destruct W as [v [E _]]. congruence.
Qed.
Theorem wp_and_skipped : forall env a b x Q,
  evaluate env a = Some x -> truth x = false ->
  (wp env (And a b) Q <-> Q (bool_value false)).
Proof. intros. rewrite wp_exact, (and_short_circuit env a b x H H0). reflexivity. Qed.
Theorem wp_or_skipped : forall env a b x Q,
  evaluate env a = Some x -> truth x = true ->
  (wp env (Or a b) Q <-> Q (bool_value true)).
Proof. intros. rewrite wp_exact, (or_short_circuit env a b x H H0). reflexivity. Qed.
Theorem wp_select_true : forall env t c a b x Q,
  evaluate env c = Some x -> truth x = true ->
  (wp env (Select t c a b) Q <-> wp env a (fun v => accepts (select_type t v) Q)).
Proof. intros. cbn [wp]. rewrite wp_exact, H. cbn [accepts]. now rewrite H0. Qed.
Theorem wp_select_false : forall env t c a b x Q,
  evaluate env c = Some x -> truth x = false ->
  (wp env (Select t c a b) Q <-> wp env b (fun v => accepts (select_type t v) Q)).
Proof. intros. cbn [wp]. rewrite wp_exact, H. cbn [accepts]. now rewrite H0. Qed.
End ExpressionObligations.

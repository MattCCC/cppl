(* A local's initialization and a call of a verified function, stated in the
   pure scalar expression language. An initializer is evaluated where it is
   written, used or not: the sequence is undefined where its value is. A call
   evaluates each argument once, is undefined where the callee's precondition
   does not hold, and otherwise has the value of the callee's own body at the
   argument values. Nothing here is a premise about an execution: every
   theorem is about the evaluator the symbolic conditions are proven of. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import CoreMachineOperations NativeArithmeticExecution NativeClangExpressions.
Import ListNotations ArithmeticExecution ClangExpressionLowering.
Local Open Scope Z_scope.
Module CompilationScalarCalls.
Definition environment_of (values : list value) : environment := nth_error values.
Lemma as_type_typed : forall t v, value_type v = t -> fits t (integer v) = true -> as_type t v = Some (integer v).
Proof. intros t v T F. unfold as_type. rewrite T,F,(proj2 (same_type_exact t t) eq_refl). reflexivity. Qed.
Lemma boolean_typed : forall b, value_type (bool_value b) = boolean_type /\ fits boolean_type (integer (bool_value b)) = true.
Proof. destruct b; split; reflexivity. Qed.
Lemma constructed_typed : forall t z v, make_value t z = Some v -> value_type v = t /\ fits t (integer v) = true.
Proof.
  intros t z v E. apply constructed_value_fits in E as [T [Z F]]. split; [exact T|now rewrite Z].
Qed.
Lemma selected_exact : forall t v w, select_type t v = Some w -> v = w /\ value_type w = t /\ fits t (integer w) = true.
Proof.
  intros t v w E. unfold select_type in E. destruct (as_type t v) as [z|] eqn:T; [|discriminate].
  inversion E; subst w. apply typed_operand_exact in T as [T [Z F]]. subst z. auto.
Qed.
Lemma local_typed : forall env t n v, read_local env t n = Some v -> value_type v = t /\ fits t (integer v) = true.
Proof.
  intros env t n v E. unfold read_local in E. destruct (env n) as [w|]; [|discriminate].
  destruct (as_type t w) as [z|] eqn:T; [|discriminate]. inversion E; subst w.
  apply typed_operand_exact in T as [T [Z F]]. subst z. auto.
Qed.
Lemma operation_typed : forall t op a b v, apply_operation t op a b = Some v -> value_type v = t /\ fits t (integer v) = true.
Proof.
  intros t op a b v E. unfold apply_operation in E.
  destruct (as_type t a); [|discriminate]. destruct (as_type t b); [|discriminate].
  destruct (checked_operation t op _ _); [|discriminate]. now apply constructed_typed in E.
Qed.
Lemma comparison_typed : forall t c a b v, apply_comparison t c a b = Some v ->
  value_type v = boolean_type /\ fits boolean_type (integer v) = true.
Proof.
  intros t c a b v E. unfold apply_comparison in E.
  destruct (as_type t a); [|discriminate]. destruct (as_type t b); [|discriminate].
  inversion E; subst v. apply boolean_typed.
Qed.
Theorem evaluation_typed : forall env e v, evaluate env e = Some v ->
  value_type v = expression_type e /\ fits (expression_type e) (integer v) = true.
Proof.
  intros env e v E. apply evaluation_sound in E.
  induction E; cbn [expression_type]; try apply boolean_typed.
  - eapply constructed_typed; eassumption.
  - eapply local_typed; eassumption.
  - match goal with H : convert _ _ = Some _ |- _ => unfold convert in H; exact (constructed_typed _ _ _ H) end.
  - eapply operation_typed; eassumption.
  - eapply comparison_typed; eassumption.
  - match goal with H : select_type _ _ = Some _ |- _ => exact (proj2 (selected_exact _ _ _ H)) end.
  - match goal with H : select_type _ _ = Some _ |- _ => exact (proj2 (selected_exact _ _ _ H)) end.
Qed.
Lemma selected_self : forall env e v, evaluate env e = Some v -> select_type (expression_type e) v = Some v.
Proof.
  intros env e v E. apply evaluation_typed in E as [T F]. unfold select_type. now rewrite (as_type_typed _ _ T F).
Qed.

(* The value of an initializer, kept only for whether it is defined. *)
Definition defined_value x := Compare (expression_type x) Equal x x.
Definition sequence t x body := Select t (defined_value x) body (Literal t 0).
Lemma defined_value_evaluates : forall env x,
  evaluate env (defined_value x) = option_map (fun _ => bool_value true) (evaluate env x).
Proof.
  intros env x. unfold defined_value. cbn [evaluate]. destruct (evaluate env x) as [v|] eqn:E; [|reflexivity].
  apply evaluation_typed in E as [T F]. unfold apply_comparison. rewrite (as_type_typed _ _ T F).
  cbn [compare option_map]. now rewrite Z.eqb_refl.
Qed.
Theorem sequence_evaluates : forall env t x body,
  evaluate env (sequence t x body) =
  match evaluate env x with
  | Some _ => match evaluate env body with Some w => select_type t w | None => None end
  | None => None end.
Proof.
  intros env t x body. unfold sequence. cbn [evaluate]. rewrite defined_value_evaluates.
  destruct (evaluate env x); reflexivity.
Qed.
Lemma sequence_inverse : forall env t x body v,
  evaluate env (sequence t x body) = Some v -> exists w, evaluate env x = Some w /\ evaluate env body = Some v.
Proof.
  intros env t x body v E. rewrite sequence_evaluates in E.
  destruct (evaluate env x) as [w|]; [|discriminate]. destruct (evaluate env body) as [r|]; [|discriminate].
  apply selected_exact in E as [E _]. subst r. exists w. auto.
Qed.
Lemma sequence_intro : forall env t x body w v,
  evaluate env x = Some w -> evaluate env body = Some v -> expression_type body = t ->
  evaluate env (sequence t x body) = Some v.
Proof.
  intros env t x body w v X B T. rewrite sequence_evaluates,X,B. apply selected_self in B. now rewrite T in B.
Qed.
Theorem sequence_exact : forall env t x body v, expression_type body = t ->
  (evaluate env (sequence t x body) = Some v <->
   (exists w, evaluate env x = Some w) /\ evaluate env body = Some v).
Proof.
  intros env t x body v T. split.
  - intro E. apply sequence_inverse in E as [w [X B]]. eauto.
  - intros [[w X] B]. eapply sequence_intro; eauto.
Qed.
Fixpoint sequence_all t xs body := match xs with [] => body | x::rest => sequence t x (sequence_all t rest body) end.
Lemma sequence_all_type : forall t xs body, expression_type body = t -> expression_type (sequence_all t xs body) = t.
Proof. intros t [|x xs] body T; [exact T|reflexivity]. Qed.
Theorem sequence_all_exact : forall env t xs body v, expression_type body = t ->
  (evaluate env (sequence_all t xs body) = Some v <->
   (exists ws, Forall2 (fun x w => evaluate env x = Some w) xs ws) /\ evaluate env body = Some v).
Proof.
  intros env t xs body v T. induction xs as [|x xs IH]; cbn [sequence_all].
  - split; [intro E; split; [exists []; constructor|exact E]|intros [_ E]; exact E].
  - rewrite (sequence_exact env t x (sequence_all t xs body) v (sequence_all_type t xs body T)). split.
    + intros [[w X] E]. apply IH in E as [[ws W] B]. split; [exists (w::ws); constructor; assumption|exact B].
    + intros [[ws W] B]. inversion W as [|a w xs' ws' X Rest]; subst.
      split; [exists w; exact X|]. apply IH. split; [exists ws'; exact Rest|exact B].
Qed.

(* No value of any type: what a call whose precondition does not hold is. *)
Definition undefined t := Binary t Divide (Literal t 0) (Literal t 0).
Lemma undefined_refuses : forall env t, evaluate env (undefined t) = None.
Proof.
  intros env t. unfold undefined. cbn [evaluate]. unfold make_value.
  destruct (fits t 0); [|reflexivity].
  destruct (apply_operation t Divide (IntValue t 0) (IntValue t 0)) as [v|] eqn:D; [|reflexivity].
  apply division_no_zero in D. exfalso. apply D. reflexivity.
Qed.

(* A callee's locals are its parameters, each read at its declared type. *)
Fixpoint substitute (arguments : list expression) e : option expression :=
  match e with
  | Literal t z => Some (Literal t z)
  | Local t n => match nth_error arguments n with
      | Some a => if same_result t a then Some a else None
      | None => None end
  | ConvertExact t a => option_map (ConvertExact t) (substitute arguments a)
  | Binary t op a b => match substitute arguments a,substitute arguments b with
      | Some x,Some y => Some (Binary t op x y) | _,_ => None end
  | Compare t c a b => match substitute arguments a,substitute arguments b with
      | Some x,Some y => Some (Compare t c x y) | _,_ => None end
  | Not a => option_map Not (substitute arguments a)
  | And a b => match substitute arguments a,substitute arguments b with
      | Some x,Some y => Some (And x y) | _,_ => None end
  | Or a b => match substitute arguments a,substitute arguments b with
      | Some x,Some y => Some (Or x y) | _,_ => None end
  | Select t c a b => match substitute arguments c,substitute arguments a,substitute arguments b with
      | Some x,Some y,Some z => Some (Select t x y z) | _,_,_ => None end
  end.
Lemma related_at : forall A B (P : A -> B -> Prop) xs ys n x,
  Forall2 P xs ys -> nth_error xs n = Some x -> exists y, nth_error ys n = Some y /\ P x y.
Proof.
  intros A B P xs ys n x F. revert n. induction F as [|a b xs ys H T IH]; intros [|n] E; simpl in *; try discriminate.
  - inversion E; subst. exists b. auto.
  - now apply IH.
Qed.
Lemma substitute_type : forall arguments e r, substitute arguments e = Some r -> expression_type r = expression_type e.
Proof.
  intros arguments e r E. destruct e; cbn [substitute] in E.
  - inversion E; reflexivity.
  - destruct (nth_error arguments n) as [a|]; [|discriminate]. destruct (same_result i a) eqn:T; [|discriminate].
    inversion E; subst. unfold same_result in T. apply same_type_exact in T. now symmetry.
  - destruct (substitute arguments e); [|discriminate]. inversion E; reflexivity.
  - destruct (substitute arguments e1); [|discriminate]. destruct (substitute arguments e2); [|discriminate]. inversion E; reflexivity.
  - destruct (substitute arguments e1); [|discriminate]. destruct (substitute arguments e2); [|discriminate]. inversion E; reflexivity.
  - destruct (substitute arguments e); [|discriminate]. inversion E; reflexivity.
  - destruct (substitute arguments e1); [|discriminate]. destruct (substitute arguments e2); [|discriminate]. inversion E; reflexivity.
  - destruct (substitute arguments e1); [|discriminate]. destruct (substitute arguments e2); [|discriminate]. inversion E; reflexivity.
  - destruct (substitute arguments e1); [|discriminate]. destruct (substitute arguments e2); [|discriminate].
    destruct (substitute arguments e3); [|discriminate]. inversion E; reflexivity.
Qed.
Inductive substituted arguments : expression -> expression -> Prop :=
| SubLiteral : forall t z, substituted arguments (Literal t z) (Literal t z)
| SubLocal : forall t n a, nth_error arguments n = Some a -> expression_type a = t -> substituted arguments (Local t n) a
| SubConvert : forall t a x, substituted arguments a x -> substituted arguments (ConvertExact t a) (ConvertExact t x)
| SubBinary : forall t op a b x y, substituted arguments a x -> substituted arguments b y ->
    substituted arguments (Binary t op a b) (Binary t op x y)
| SubCompare : forall t c a b x y, substituted arguments a x -> substituted arguments b y ->
    substituted arguments (Compare t c a b) (Compare t c x y)
| SubNot : forall a x, substituted arguments a x -> substituted arguments (Not a) (Not x)
| SubAnd : forall a b x y, substituted arguments a x -> substituted arguments b y -> substituted arguments (And a b) (And x y)
| SubOr : forall a b x y, substituted arguments a x -> substituted arguments b y -> substituted arguments (Or a b) (Or x y)
| SubSelect : forall t c a b x y z, substituted arguments c x -> substituted arguments a y -> substituted arguments b z ->
    substituted arguments (Select t c a b) (Select t x y z).
Theorem substitute_sound : forall arguments e r, substitute arguments e = Some r -> substituted arguments e r.
Proof.
  intros arguments e. induction e as [t z|t n|t a IH|t op a IHa b IHb|t c a IHa b IHb|
    a IH|a IHa b IHb|a IHa b IHb|t c IHc a IHa b IHb]; intros r E; cbn [substitute] in E.
  - inversion E; constructor.
  - destruct (nth_error arguments n) as [a|] eqn:N; [|discriminate]. destruct (same_result t a) eqn:T; [|discriminate].
    inversion E; subst r. unfold same_result in T. apply same_type_exact in T. constructor; [exact N|now symmetry].
  - destruct (substitute arguments a) as [x|]; [|discriminate]. inversion E; subst. constructor. now apply IH.
  - destruct (substitute arguments a) as [x|]; [|discriminate]. destruct (substitute arguments b) as [y|]; [|discriminate].
    inversion E; subst. constructor; [now apply IHa|now apply IHb].
  - destruct (substitute arguments a) as [x|]; [|discriminate]. destruct (substitute arguments b) as [y|]; [|discriminate].
    inversion E; subst. constructor; [now apply IHa|now apply IHb].
  - destruct (substitute arguments a) as [x|]; [|discriminate]. inversion E; subst. constructor. now apply IH.
  - destruct (substitute arguments a) as [x|]; [|discriminate]. destruct (substitute arguments b) as [y|]; [|discriminate].
    inversion E; subst. constructor; [now apply IHa|now apply IHb].
  - destruct (substitute arguments a) as [x|]; [|discriminate]. destruct (substitute arguments b) as [y|]; [|discriminate].
    inversion E; subst. constructor; [now apply IHa|now apply IHb].
  - destruct (substitute arguments c) as [x|]; [|discriminate]. destruct (substitute arguments a) as [y|]; [|discriminate].
    destruct (substitute arguments b) as [z|]; [|discriminate].
    inversion E; subst. constructor; [now apply IHc|now apply IHa|now apply IHb].
Qed.
Theorem substituted_evaluates : forall env arguments values e r,
  Forall2 (fun a v => evaluate env a = Some v) arguments values ->
  substituted arguments e r -> evaluate env r = evaluate (environment_of values) e.
Proof.
  intros env arguments values e r A S.
  induction S as [t z|t n a N T|t a x S IH|t op a b x y S1 IH1 S2 IH2|t c a b x y S1 IH1 S2 IH2|
    a x S IH|a b x y S1 IH1 S2 IH2|a b x y S1 IH1 S2 IH2|t c a b x y z S1 IH1 S2 IH2 S3 IH3]; cbn [evaluate].
  - reflexivity.
  - destruct (related_at _ _ _ _ _ n a A N) as [v [V R]]. cbv beta in R. rewrite R.
    unfold read_local,environment_of. rewrite V. apply evaluation_typed in R as [Ty F]. rewrite T in Ty,F.
    now rewrite (as_type_typed _ _ Ty F).
  - now rewrite IH.
  - now rewrite IH1,IH2.
  - now rewrite IH1,IH2.
  - now rewrite IH.
  - now rewrite IH1,IH2.
  - now rewrite IH1,IH2.
  - now rewrite IH1,IH2,IH3.
Qed.
Definition instantiate_call t arguments precondition body : option expression :=
  match substitute arguments precondition,substitute arguments body with
  | Some p,Some b => Some (sequence_all t arguments (Select t p b (undefined t)))
  | _,_ => None end.
Theorem instantiated_type : forall t arguments precondition body e,
  instantiate_call t arguments precondition body = Some e -> expression_type e = t.
Proof.
  intros t arguments precondition body e E. unfold instantiate_call in E.
  destruct (substitute arguments precondition); [|discriminate]. destruct (substitute arguments body); [|discriminate].
  inversion E; subst. now apply sequence_all_type.
Qed.
Theorem call_exact : forall env t arguments precondition body e v,
  instantiate_call t arguments precondition body = Some e ->
  (evaluate env e = Some v <-> exists values,
    Forall2 (fun a w => evaluate env a = Some w) arguments values /\
    (exists p, evaluate (environment_of values) precondition = Some p /\ truth p = true) /\
    exists r, evaluate (environment_of values) body = Some r /\ select_type t r = Some v).
Proof.
  intros env t arguments precondition body e v E. unfold instantiate_call in E.
  destruct (substitute arguments precondition) as [p|] eqn:P; [|discriminate].
  destruct (substitute arguments body) as [b|] eqn:B; [|discriminate]. inversion E; subst e. clear E.
  apply substitute_sound in P,B.
  rewrite (sequence_all_exact env t arguments (Select t p b (undefined t)) v eq_refl). split.
  - intros [[values A] S]. exists values. split; [exact A|]. cbn [evaluate] in S.
    rewrite (substituted_evaluates env arguments values _ _ A P),(substituted_evaluates env arguments values _ _ A B),
      undefined_refuses in S.
    destruct (evaluate (environment_of values) precondition) as [q|]; [|discriminate].
    destruct (truth q) eqn:T; [|discriminate].
    destruct (evaluate (environment_of values) body) as [r|]; [|discriminate].
    split; [exists q; auto|exists r; auto].
  - intros [values [A [[q [Q T]] [r [R S]]]]]. split; [exists values; exact A|]. cbn [evaluate].
    rewrite (substituted_evaluates env arguments values _ _ A P),Q,T,(substituted_evaluates env arguments values _ _ A B),R.
    exact S.
Qed.
Corollary unmet_precondition_undefined : forall env t arguments precondition body e values q,
  instantiate_call t arguments precondition body = Some e ->
  Forall2 (fun a w => evaluate env a = Some w) arguments values ->
  evaluate (environment_of values) precondition = Some q -> truth q = false -> evaluate env e = None.
Proof.
  intros env t arguments precondition body e values q E A Q T.
  destruct (evaluate env e) as [v|] eqn:V; [|reflexivity].
  apply (call_exact _ _ _ _ _ _ _ E) in V as [other [B [[p [P Tp]] _]]].
  assert (Same : values = other).
  { clear -A B. revert other B. induction A as [|a v xs vs H R IH]; intros other B; inversion B; subst; [reflexivity|].
    f_equal; [congruence|now apply IH]. }
  subst other. rewrite Q in P. inversion P; subst. congruence.
Qed.
End CompilationScalarCalls.

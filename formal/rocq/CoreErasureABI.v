(* C++L 1.2.0: semantics of proof-irrelevant parameter erasure.
   A formal refinement behaves as its underlying value for the ABI; this
   result only covers the abstract representation, not an actual Clang ABI. *)
From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.

Section ProofParameters.
Context {Input Output : Type}.
Variable P : Input -> Prop.
Variable runtime : Input -> Output.
Definition verified_call (x : Input) (proof : P x) : Output := runtime x.
Definition erased_call (x : Input) : Output := runtime x.
Theorem proof_parameter_erasure : forall x proof,
    verified_call x proof = erased_call x.
Proof. reflexivity. Qed.
Theorem any_two_proofs_same_runtime : forall x proof_a proof_b,
    verified_call x proof_a = verified_call x proof_b.
Proof. reflexivity. Qed.
End ProofParameters.

Section DependentParameters.
Context {Index Input Output : Type}.
Variable Family : Index -> Input -> Prop.
Variable runtime : Index -> Input -> Output.
Definition verified_apply (index : Index) (x : Input)
           (evidence : Family index x) : Output := runtime index x.
Theorem dependent_proof_erasure : forall index x proof,
    verified_apply index x proof = runtime index x.
Proof. reflexivity. Qed.
End DependentParameters.

Section RuntimeTraces.
Context {State Event : Type}.
Variable run : State -> Event -> State.
Variable erase_event : Event -> Event.
Variable invariant : State -> Prop.
Hypothesis erase_step : forall state event,
    invariant state -> run state (erase_event event) = run state event.
Hypothesis preserves_invariant : forall state event,
    invariant state -> invariant (run state event).

Fixpoint execute (state : State) (trace : list Event) : State :=
  match trace with
  | [] => state
  | event :: rest => execute (run state event) rest
  end.

Theorem trace_erasure : forall trace state,
    invariant state ->
    execute state (map erase_event trace) = execute state trace.
Proof.
  induction trace as [|event rest IH]; intros state Inv; simpl; auto.
  rewrite (erase_step state event Inv).
  apply IH. now apply preserves_invariant.
Qed.
End RuntimeTraces.

(* ABI signature erasure must preserve the order and types of runtime
   parameters. Encoding the native ABI requires a target-specific ABI model. *)
Inductive parameter (RuntimeType : Type) : Type :=
| RuntimeParameter : RuntimeType -> parameter RuntimeType
| ProofParameter : nat -> parameter RuntimeType.
Arguments RuntimeParameter {RuntimeType} _.
Arguments ProofParameter {RuntimeType} _.
Fixpoint erasure_signature {RuntimeType} (parameters : list (parameter RuntimeType))
  : list RuntimeType :=
  match parameters with
  | [] => []
  | RuntimeParameter t :: rest => t :: erasure_signature rest
  | ProofParameter _ :: rest => erasure_signature rest
  end.

Theorem signature_erasure_append : forall RuntimeType
    (left right : list (parameter RuntimeType)),
    erasure_signature (left ++ right) =
    erasure_signature left ++ erasure_signature right.
Proof.
  intros RuntimeType left right. induction left as [|p rest IH]; simpl; auto.
  destruct p; simpl; now rewrite IH.
Qed.
Theorem proof_parameter_does_not_change_signature : forall RuntimeType
    (before after : list (parameter RuntimeType)) proof_id,
    erasure_signature (before ++ ProofParameter proof_id :: after) =
    erasure_signature (before ++ after).
Proof.
  intros. repeat rewrite signature_erasure_append. simpl. reflexivity.
Qed.
Theorem runtime_parameter_keeps_signature : forall RuntimeType
    (t : RuntimeType) rest,
    erasure_signature (RuntimeParameter t :: rest) =
    t :: erasure_signature rest.
Proof. reflexivity. Qed.
Section ArgumentProjection.
Context {T Value : Type}.
Variable has_type : Value -> T -> Prop.
Inductive argument : Type :=
| RuntimeArgument : Value -> argument
| ProofArgument : nat -> argument.
Fixpoint erase_arguments (xs : list argument) : list Value :=
  match xs with
  | [] => []
  | RuntimeArgument x :: rest => x :: erase_arguments rest
  | ProofArgument _ :: rest => erase_arguments rest
  end.
Inductive well_typed_arguments : list (parameter T) -> list argument -> Prop :=
| TypedEmpty : well_typed_arguments [] []
| TypedRuntime : forall t x ts xs,
    has_type x t -> well_typed_arguments ts xs ->
    well_typed_arguments (RuntimeParameter t :: ts) (RuntimeArgument x :: xs)
| TypedProof : forall p q ts xs,
    well_typed_arguments ts xs ->
    well_typed_arguments (ProofParameter p :: ts) (ProofArgument q :: xs).
Theorem erased_arguments_typed : forall ts xs,
  well_typed_arguments ts xs ->
  Forall2 has_type (erase_arguments xs) (erasure_signature ts).
Proof.
  intros ts xs H. induction H; simpl.
  - constructor.
  - constructor; assumption.
  - assumption.
Qed.
Theorem erased_arguments_arity : forall ts xs,
  well_typed_arguments ts xs -> length (erase_arguments xs) = length (erasure_signature ts).
Proof. intros ts xs H. induction H; simpl; congruence. Qed.
Theorem erased_arguments_append : forall xs ys,
  erase_arguments (xs ++ ys) = erase_arguments xs ++ erase_arguments ys.
Proof. induction xs as [|x xs IH]; intros ys; simpl; auto. destruct x; simpl; now rewrite IH. Qed.
Theorem proof_argument_not_runtime : forall before after proof,
  erase_arguments (before ++ ProofArgument proof :: after) = erase_arguments (before ++ after).
Proof. intros. repeat rewrite erased_arguments_append. reflexivity. Qed.
End ArgumentProjection.
(* The native erasure gate compares ordered observations of each exported
   definition, plus target and exact runtime bytes. This theorem captures the
   correspondence guard; it does not assert that the observation list is a
   complete classifier for a C++ ABI. *)
From Stdlib Require Import String List Bool.
Section AbiObservationGate.
Definition abi_observation := (string * list string)%type.
Definition abi_observation_eq_dec : forall x y : abi_observation, {x=y}+{x<>y}.
Proof. decide equality; [apply list_eq_dec, string_dec|apply string_dec]. Defined.
Definition abi_exports_eq_dec := list_eq_dec abi_observation_eq_dec.
Definition abi_gate (analysis_target runtime_target : string) (expected actual : list abi_observation) : bool :=
  if string_dec analysis_target runtime_target then
    if abi_exports_eq_dec expected actual then true else false
  else false.
Theorem abi_gate_exact : forall a r expected actual,
  abi_gate a r expected actual = true <-> a = r /\ expected = actual.
Proof.
  intros. unfold abi_gate. destruct (string_dec a r); destruct (abi_exports_eq_dec expected actual);
    split; intros; try discriminate; try congruence; intuition.
Qed.
Theorem abi_gate_export_exact : forall a r expected actual i entry,
  abi_gate a r expected actual = true -> nth_error expected i = Some entry ->
  nth_error actual i = Some entry.
Proof. intros a r expected actual i entry Gate N. apply abi_gate_exact in Gate as [_ E]. now subst actual. Qed.
End AbiObservationGate.

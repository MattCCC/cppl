(* Constness of a reference is not a proof of semantic copy purity in C++:
   a copy constructor may modify a mutable source member or external state
   and then throw. The FrameBuffer native model guarantees storage rollback
   without assuming that arbitrary T's copy constructor preserves payload
   observations on failure. Sound higher-level payload refinement requires
   an additional audited type-specific copy contract. *)
From Stdlib Require Import List Arith Lia.
From CppL Require Import NativeExecution NativeContainers.
Import ListNotations.
Local Open Scope nat_scope.

Fixpoint replace_payload {A} (index : nat) (changed : A)
    (entries : list (nat * A)) : option (list (nat * A)) :=
  match index, entries with
  | O, (stamp, _) :: rest => Some ((stamp, changed) :: rest)
  | S k, entry :: rest =>
      match replace_payload k changed rest with
      | Some next => Some (entry :: next)
      | None => None end
  | _, _ => None end.

Theorem replace_payload_stamps : forall A i (changed : A) entries next,
  replace_payload i changed entries = Some next ->
  map fst next = map fst entries.
Proof.
  intros A i. induction i as [|i IH]; intros changed entries next E;
    destruct entries as [|[stamp value] rest]; simpl in E; try discriminate.
  - inversion E; reflexivity.
  - destruct (replace_payload i changed rest) as [tail|] eqn:Step;
      try discriminate. inversion E; subst. simpl. f_equal.
    eapply IH; eauto.
Qed.

Theorem replace_payload_same : forall A i (entries : list (nat * A)) stamp original,
  nth_error entries i = Some (stamp, original) ->
  replace_payload i original entries = Some entries.
Proof.
  intros A i. induction i as [|i IH]; intros entries stamp original Read;
    destruct entries as [|[tag value] rest]; simpl in *; try discriminate.
  - inversion Read; subst; reflexivity.
  - now rewrite (IH rest stamp original Read).
Qed.

Definition copy_exception_state {A} index (changed : A) ex
    : computation (vector_state A) unit := fun v =>
  match replace_payload index changed (vector_entries v) with
  | Some entries => Raised (vector_with_entries v entries) ex
  | None => Undefined end.

(* Even a throwing copy that changes the source cannot manufacture a new
   slot or allocation generation. That is a structural, not deep-value,
   exception guarantee. The source's stamps and capacity are unchanged. *)
Theorem copy_exception_metadata : forall A (v w : vector_state A) index changed ex,
  copy_exception_state index changed ex v = Raised w ex ->
  vector_identity w = vector_identity v /\
  vector_capacity w = vector_capacity v /\
  vector_epoch w = vector_epoch v /\
  vector_size w = vector_size v /\
  map fst (vector_entries w) = map fst (vector_entries v).
Proof.
  intros A v w index changed ex E.
  unfold copy_exception_state in E.
  destruct (replace_payload index changed (vector_entries v)) as [next|] eqn:Change;
    [|discriminate]. inversion E; subst w.
  cbn [vector_identity vector_capacity vector_epoch vector_size vector_with_entries vector_entries].
  pose proof (replace_payload_stamps A index changed (vector_entries v) next Change) as Stamps.
  repeat split; try reflexivity.
  - pose proof (f_equal (@length nat) Stamps) as Lengths.
    now rewrite !length_map in Lengths.
  - exact Stamps.
Qed.

(* A pure source copy satisfies a strictly stronger contract, which is not
   available for every T merely because its parameter has type const T&. *)
Theorem pure_copy_failure_atomic : forall A (v : vector_state A) index stamp original ex,
  nth_error (vector_entries v) index = Some (stamp, original) ->
  copy_exception_state index original ex v = Raised v ex.
Proof.
  intros A v index stamp original ex Read.
  unfold copy_exception_state.
  rewrite (replace_payload_same A index (vector_entries v) stamp original Read). destruct v. reflexivity.
Qed.

Definition counterexample_vector : vector_state nat :=
  {| vector_identity := 9; vector_epoch := 2; vector_capacity := 1;
     vector_next_stamp := 1; vector_entries := [(0, 7)] |}.
Example mutable_copy_invalidates_deep_atomicity :
  copy_exception_state 0 8 OtherException counterexample_vector <>
    Raised counterexample_vector OtherException.
Proof. cbn. discriminate. Qed.

(* Operational building blocks for the C++ subset used by the kernel.
   These distinguish a normal result, an exception with its post-state, and
   undefined behavior. Undefined behavior is NOT a normal refusal, and must
   separately be proved unreachable along the admitted source executions.
   This is a source-fragment semantics, not an ISO C++ frontend. *)
From Stdlib Require Import List Bool ZArith Arith Lia.
Import ListNotations.

(* Two kinds are std::bad_alloc: the allocator refused a request
   (AllocationFailure), or a request was for more bytes than any object can have
   (StorageFailure), which no allocator gives; this one keeps the bytes asked for
   and the most there can be. A container was asked to be longer than any can be
   (std::length_error), and an array was asked for whose size is no std::size_t,
   or whose length the kernel's own buffer refuses (std::bad_array_new_length).
   These two keep what was asked for and the limit it was over, where a library
   made the check and not the program. *)
Inductive exception_kind : Type := AllocationFailure | CopyFailure
  | SubstitutionFailure | BadVariantAccess | OtherException | InvalidBoxFailure
  | LengthFailure (cause : option (Z * Z)) | ArrayLengthFailure (cause : option (Z * Z))
  | StorageFailure (cause : Z * Z).
Inductive outcome (S A : Type) : Type :=
| Returned : S -> A -> outcome S A
| Raised : S -> exception_kind -> outcome S A
| Undefined : outcome S A
| Terminated : outcome S A.
Arguments Returned {S A} _ _.
Arguments Raised {S A} _ _.
Arguments Undefined {S A}.
Arguments Terminated {S A}.

Definition computation S A := S -> outcome S A.
Definition pure {S A} (a : A) : computation S A := fun s => Returned s a.
Definition bind {S A B} (f : computation S A) (g : A -> computation S B)
    : computation S B := fun s =>
  match f s with
  | Returned t a => g a t
  | Raised t e => Raised t e
  | Undefined => Undefined
  | Terminated => Terminated
  end.
Definition handle {S A} (f : computation S A)
    (h : exception_kind -> computation S A) : computation S A := fun s =>
  match f s with Raised t e => h e t | r => r end.
Definition no_throw {S A} (f : computation S A) : computation S A := fun s =>
  match f s with Raised _ _ => Terminated | r => r end.

(* Scope exit: run the destructor after normal exit or during unwinding. A
   second exception during unwinding terminates. UB/termination do not
   magically become a well-defined return. Destructors of kernel value
   objects are intended to be noexcept; their proof obligation is explicit. *)
Definition scoped {S A} (f : computation S A) (destroy : computation S unit)
    : computation S A := fun s =>
  match f s with
  | Returned t a =>
      match destroy t with
      | Returned u _ => Returned u a
      | Raised u e => Raised u e
      | Undefined => Undefined
      | Terminated => Terminated
      end
  | Raised t e =>
      match destroy t with
      | Returned u _ => Raised u e
      | Raised _ _ => Terminated
      | Undefined => Undefined
      | Terminated => Terminated
      end
  | Undefined => Undefined
  | Terminated => Terminated
  end.

(* A finite successful loop execution, with explicit fuel only in the
   evaluator. OutOfFuel is separate from all C++ outcomes; it cannot be
   interpreted as refusal or UB. The inductive relation has no fuel. *)
Inductive loop_result (S : Type) :=
| Finished : outcome S unit -> loop_result S
| OutOfFuel : loop_result S.
Arguments Finished {S} _.
Arguments OutOfFuel {S}.
Fixpoint run_while {S} (fuel : nat) (condition : computation S bool)
    (body : computation S unit) (s : S) : loop_result S :=
  match fuel with
  | O => OutOfFuel
  | Datatypes.S k =>
      match condition s with
      | Returned t false => Finished (Returned t tt)
      | Returned t true =>
          match body t with
          | Returned u _ => run_while k condition body u
          | Raised u e => Finished (Raised u e)
          | Undefined => Finished Undefined
          | Terminated => Finished Terminated
          end
      | Raised t e => Finished (Raised t e)
      | Undefined => Finished Undefined
      | Terminated => Finished Terminated
      end
  end.
Inductive while_returns {S} (condition : computation S bool)
    (body : computation S unit) : S -> S -> Prop :=
| WhileStop : forall s t, condition s = Returned t false -> while_returns condition body s t
| WhileStep : forall s t u v, condition s = Returned t true ->
    body t = Returned u tt -> while_returns condition body u v ->
    while_returns condition body s v.

Lemma bind_returned : forall S A B (f : computation S A) (g : A -> computation S B) s u b,
  bind f g s = Returned u b -> exists t a, f s = Returned t a /\ g a t = Returned u b.
Proof.
  intros S A B f g s u b E. unfold bind in E.
  destruct (f s) as [t a|t e| |] eqn:F; try discriminate.
  exists t, a. split; auto.
Qed.
Lemma bind_preserves_undefined : forall S A B (f : computation S A) (g : A -> computation S B) s,
  f s = Undefined -> bind f g s = Undefined.
Proof. intros. unfold bind. now rewrite H. Qed.
Lemma handler_cannot_catch_undefined : forall S A (f : computation S A) h s,
  f s = Undefined -> handle f h s = Undefined.
Proof. intros. unfold handle. now rewrite H. Qed.
Lemma noexcept_exception_terminates : forall S A (f : computation S A) s t e,
  f s = Raised t e -> no_throw f s = Terminated.
Proof. intros. unfold no_throw. now rewrite H. Qed.
Lemma scoped_returned : forall S A (f : computation S A) d s u a,
  scoped f d s = Returned u a -> exists t, f s = Returned t a /\ d t = Returned u tt.
Proof.
  intros S A f d s u a E. unfold scoped in E.
  destruct (f s) as [t b|t e| |] eqn:F; try discriminate.
  - destruct (d t) as [v []|v ex| |] eqn:D; try discriminate.
    inversion E; subst. exists t. auto.
  - destruct (d t); discriminate.
Qed.
Lemma unwind_runs_destructor : forall S A (f : computation S A) d s t u e,
  f s = Raised t e -> d t = Returned u tt -> scoped f d s = Raised u e.
Proof. intros. unfold scoped. now rewrite H, H0. Qed.
Lemma unwind_second_exception : forall S A (f : computation S A) d s t u e e',
  f s = Raised t e -> d t = Raised u e' -> scoped f d s = Terminated.
Proof. intros. unfold scoped. now rewrite H, H0. Qed.

Theorem while_evaluator_sound : forall S fuel (c : computation S bool) b s t,
  run_while fuel c b s = Finished (Returned t tt) -> while_returns c b s t.
Proof.
  intros S fuel. induction fuel as [|k IH]; intros c b s t E; simpl in E; [discriminate|].
  destruct (c s) as [u [|]|u e| |] eqn:C; try discriminate.
  - destruct (b u) as [v []|v e| |] eqn:B; try discriminate.
    eapply WhileStep; [exact C|exact B|]. eapply IH. exact E.
  - inversion E; subst. now apply WhileStop.
Qed.
Theorem while_evaluator_complete : forall S (c : computation S bool) b s t,
  while_returns c b s t -> exists fuel, run_while fuel c b s = Finished (Returned t tt).
Proof.
  intros S c b s t E. induction E as [s t C|s t u v C B E [k IH]].
  - exists 1. simpl. now rewrite C.
  - exists (Datatypes.S k). simpl. now rewrite C, B, IH.
Qed.
Theorem while_invariant : forall S (c : computation S bool) b (I : S -> Prop),
  (forall s t x, I s -> c s = Returned t x -> I t) ->
  (forall s t, I s -> b s = Returned t tt -> I t) ->
  forall s t, while_returns c b s t -> I s -> I t.
Proof.
  intros S c b I HC HB s t E. induction E as [s t C|s t u v C B E IH]; intros J.
  - eapply HC; [exact J|exact C].
  - apply IH. eapply HB; [eapply HC; [exact J|exact C]|exact B].
Qed.

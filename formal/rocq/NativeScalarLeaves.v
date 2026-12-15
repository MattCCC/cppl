(* Concrete reusable instantiation of the finite leaf contract machinery.
   Reuse NativeSourceFragment's source-fragment semantics and its exact
   refinement to NativeIntegerRefinement. This does not model new arithmetic
   operations or duplicate MachineDefined/CoreMachineOperations.
   It proves composition for arbitrary control flow over these already modeled
   scalar helper calls, not actual execution of kernel/src/types.cpp. *)
From Stdlib Require Import List Bool ZArith.
From CppL Require Import NativeExecution NativeStatementExecution NativeStatementSimulation
  NativeSourceFragment NativeIntegerRefinement Syntax Semantics Typing.
From CppL Require Import NativeLeafCoverage.
Import ListNotations.
Module NativeScalarLeavesRefinement.
Record request := mk_request { width : nat; sign : nat; operand : Z }.
Inductive predicate_leaf := WidthOK | IsMachine | IsUnbounded | IsSupported | IsRepresentable.
Inductive value_leaf := Minimum | Maximum | Wrapped.
(* All existing option-valued results remain option-valued. None is never
   turned into normal success, refusal, an exception or an invented integer. *)
Definition source_predicate (p : predicate_leaf) : computation request (option bool) := fun r =>
  Returned r (match p with
  | WidthOK => Some (native_width (width r) (sign r))
  | IsMachine => Some (native_machine (width r) (sign r))
  | IsUnbounded => Some (native_unbounded (width r) (sign r))
  | IsSupported => Some (native_supported (width r) (sign r))
  | IsRepresentable => native_representable (width r) (sign r) (operand r)
  end).
Definition model_predicate (p : predicate_leaf) : computation request (option bool) := fun r =>
  Returned r (Some (match p with
  | WidthOK => Syntax.int_ok (width r)
  | IsMachine => machine (width r) (sign r)
  | IsUnbounded => unbounded (width r) (sign r)
  | IsSupported => supported (width r) (sign r)
  | IsRepresentable => representable (width r) (sign r) (operand r)
  end)).
Theorem scalar_predicate_exact : forall p r, source_predicate p r = model_predicate p r.
Proof.
  intros p [w s z]. unfold source_predicate, model_predicate. destruct p; cbn [width sign operand].
  - now rewrite native_width_contract.
  - now rewrite native_machine_contract.
  - now rewrite native_unbounded_contract.
  - now rewrite native_supported_contract.
  - now rewrite native_representable_contract.
Qed.
Definition source_value (p : value_leaf) : computation request (option Z) := fun r =>
  Returned r (match p with
  | Minimum => native_min (width r) (sign r)
  | Maximum => native_max (width r) (sign r)
  | Wrapped => native_wrap (width r) (sign r) (operand r)
  end).
Definition model_value (p : value_leaf) : computation request (option Z) := fun r =>
  Returned r (Some (match p with
  | Minimum => lower (width r) (sign r)
  | Maximum => upper (width r) (sign r)
  | Wrapped => wrapped (width r) (sign r) (operand r)
  end)).
Theorem scalar_value_exact : forall p r, source_value p r = model_value p r.
Proof.
  intros p [w s z]. unfold source_value, model_value. destruct p; cbn [width sign operand].
  - now rewrite native_min_contract.
  - now rewrite native_max_contract.
  - now rewrite native_wrap_contract.
Qed.
(* The predicate helpers are total by the exact existing contract, so their
   use as control-flow guards cannot encounter None. The fallback explicitly
   propagates undefined to the model instead of assigning a bool to None. *)
Definition predicate_guard (f : predicate_leaf -> computation request (option bool)) p :=
  bind (f p) (fun b => match b with Some v => pure v | None => fun _ => Undefined end).
Theorem scalar_guard_exact : forall p r,
  predicate_guard source_predicate p r = predicate_guard model_predicate p r.
Proof. intros p r. unfold predicate_guard, bind. now rewrite scalar_predicate_exact. Qed.
Theorem scalar_guard_total : forall p r, exists b, predicate_guard source_predicate p r = Returned r b.
Proof. intros p r. rewrite scalar_guard_exact. destruct p; eexists; reflexivity. Qed.
Definition impossible_action (a : Empty_set) : computation request unit := match a with end.
Definition scalar_program := statement Empty_set predicate_leaf value_leaf.
Definition source_step := machine_step impossible_action (predicate_guard source_predicate) source_value.
Definition model_step := machine_step impossible_action (predicate_guard model_predicate) model_value.
Definition scalar_covered (p : scalar_program) := LeafCoverageRefinement.covered
  (fun a : Empty_set => match a with end) (fun _ : predicate_leaf => true) (fun _ : value_leaf => true) p.
Lemma scalar_program_covered : forall p, scalar_covered p = true.
Proof.
  intro p. unfold scalar_covered.
  induction p as [|o|x| | |p IH1 q IH2|t p IH1 q IH2|t p IH|e|p IH1 e q IH2|p IH o|p IH];
    cbn [LeafCoverageRefinement.covered] in *;
    try solve [repeat rewrite andb_true_iff; auto]; destruct o.
Qed.
Theorem scalar_program_refinement : forall p s r,
  reaches source_step (Running p s []) (Halted r) ->
  reaches model_step (Running p s []) (Halted r).
Proof.
  intros p s r R. unfold source_step, model_step in *.
  eapply LeafCoverageRefinement.checked_leaves_terminal with
    (op_ok := fun a : Empty_set => match a with end)
    (test_ok := fun _ => true) (expr_ok := fun _ => true).
  - intros a. destruct a.
  - intros t _ s0. apply scalar_guard_exact.
  - intros x _ s0. apply scalar_value_exact.
  - apply scalar_program_covered.
  - exact R.
Qed.
End NativeScalarLeavesRefinement.

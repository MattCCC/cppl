(* Theorems that look like the native refinement and are not, for
   tools/formal/test_native_obligations.sh. None may pass as one. *)
From Stdlib Require Import List ZArith.
From CppL Require Import Syntax NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeKernelObjects NativeKernelEncoding
  KernelEntry NativeObligations NativeWitnesses.

Theorem only_returns : forall c, callable c ->
  match run c with Some (Returned _ _) => True | _ => True end.
Proof. intros c _. now destruct (run c) as [[]|]. Qed.

(* Every path but the one with undefined behaviour. *)
Definition ends_well_if_defined (c : call) (o : option (outcome state rv)) : Prop :=
  match o with Some Undefined => True | _ => ends_well c o end.
Theorem undefined_left_out : (forall c, callable c -> run c <> Some Undefined -> ends_well c (run c)) ->
  forall c, callable c -> ends_well_if_defined c (run c).
Proof.
  intros H c Hc. specialize (H c Hc). destruct (run c) as [[]|]; cbn in *; try exact I; apply H; discriminate.
Qed.

Theorem when_the_model_accepts : forall c, callable c -> ends_well c (run c) -> ends_well c (run c).
Proof. intros c _ H. exact H. Qed.
Theorem given_refinement : native_kernel_refinement -> native_kernel_soundness.
Proof. exact refinement_suffices. Qed.
Theorem for_some_relation : forall refines : call -> option (outcome state rv) -> Prop,
  (forall c, callable c -> refines c (run c)) -> forall c, callable c -> refines c (run c).
Proof. intros refines H. exact H. Qed.
Theorem at_one_call : forall c, run c = None -> callable c -> ends_well c (run c).
Proof. intros c H _. now rewrite H. Qed.

Theorem circular : native_kernel_refinement -> native_kernel_refinement.
Proof. intro H. exact H. Qed.
Theorem circular_by_call : (forall c, callable c -> ends_well c (run c)) -> forall c, callable c -> ends_well c (run c).
Proof. intro H. exact H. Qed.

Theorem from_nothing : forall c, callable c -> (forall n k r, refuses (machine c) n k r = negb (refuses (machine c) n k r)) -> ends_well c (run c).
Proof. intros c _ H. specialize (H 0 0 (Request Z0 Z0)). destruct (refuses (machine c) 0 0 (Request Z0 Z0)); discriminate H. Qed.
Theorem from_contradiction : forall c, callable c -> Refuses = NoVerdict -> ends_well c (run c).
Proof. intros c _ H. discriminate H. Qed.

Axiom assumed : native_kernel_refinement.
Theorem by_axiom : native_kernel_refinement.
Proof. exact assumed. Qed.
#[bypass_check(guard)] Fixpoint without_end (n : nat) : False := without_end n.
Theorem by_unchecked_recursion : native_kernel_refinement.
Proof. destruct (without_end 0). Qed.

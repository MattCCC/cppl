From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeCxxSingleAction NativeKernelRelativeOrder NativeKernelRelativeDepth NativeKernelRelativeReads.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* When nothing moves, only the later actions can be chosen for an
   isolated trial. A successful read there cannot affect an exit. *)
Definition harmless_at (d : nat) (s : state) (u : operand) :=
  spent u = [] /\ exists r, act u d s = Some (Returned s r).

Lemma trial_identity : forall A E reads d s, Forall (harmless_at d s) reads ->
  forall (k : exec A), tried E (map (fun u => ([],u)) reads) k d s = k d s.
Proof.
  intros * All k. unfold tried. rewrite nth_error_map.
  destruct (nth_error reads (turn E (next s))) as [u|] eqn:N; [|reflexivity].
  apply nth_error_In in N. rewrite Forall_forall in All.
  destruct (All _ N) as [Clean [r Good]].
  cbn [option_map]. unfold attempt. rewrite Clean. unfold chain at 1. rewrite Good. reflexivity.
Qed.

Lemma operands_without_moves : forall A E us reads d s,
  all_spent us = [] -> trials false us = map (fun u => ([],u)) reads ->
  Forall (harmless_at d s) reads -> forall (k : list rv -> exec A),
  operands E false us k d s = in_turn false us k d s.
Proof.
  intros * Clean Tests Harmless k. unfold operands. destruct (interfere us);[|reflexivity].
  unfold among. rewrite Clean,Tests, (trial_identity A E _ d s Harmless).
  apply turn_agrees. intros rs t Len. now rewrite (spread_applies _ _ _ _ (eq_sym Len)).
Qed.

Lemma harmless_stable : forall P d s us, P s -> Forall (fun u => spent u = []) us ->
  Forall (constant_on P) (map (at_depth d) us) -> Forall (harmless_at d s) us.
Proof.
  intros P d s us Good Clean. induction Clean as [|u us U T IH]; intros C; [constructor|].
  inversion C as [|x xs H R]; subst. destruct H as [r A].
  constructor; [split; [exact U|exists r;exact (A d s Good)]|now apply IH].
Qed.

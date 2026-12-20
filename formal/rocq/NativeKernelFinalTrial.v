From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeCxxSingleAction NativeKernelRelativeOrder NativeKernelRelativeDepth NativeKernelRelativeReads NativeKernelRelativeTrials.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Trying the final argument can raise an exception. Prefix reads must
   leave exactly the starting state for that exception to agree. *)
Lemma prefix_reads : forall A d s xs u, Forall (harmless_at d s) xs ->
  forall (k : list rv -> exec A),
    exists f, in_turn false (xs ++ [u]) k d s = chain (act u) f d s.
Proof.
  intros * H. induction H as [|x xs [_ [r Read]] T IH]; intros k.
  - exists (fun a => k [a]). reflexivity.
  - cbn [app in_turn]. unfold chain at 1. rewrite Read.
    exact (IH (fun rs => k (r::rs))).
Qed.

Lemma try_last : forall A E d s u, spent u = [] ->
  forall (k : exec A) f, k d s = chain (act u) f d s ->
  tried E [([],u)] k d s = k d s.
Proof.
  intros * Empty k f Run. unfold tried.
  destruct (turn E (next s)) as [|[|n]]; try reflexivity.
  cbn [nth_error]. unfold attempt. rewrite Empty,Run.
  unfold chain. destruct (act u d s) as [[t a| | |]|]; reflexivity.
Qed.

Lemma final_trial_source : forall A E xs u d s, all_spent (xs ++ [u]) = [] ->
  trials false (xs ++ [u]) = [([],u)] -> spent u = [] ->
  Forall (harmless_at d s) xs -> forall (k : list rv -> exec A),
    operands E false (xs ++ [u]) k d s = in_turn false (xs ++ [u]) k d s.
Proof.
  intros * Empty Trials U Reads k. unfold operands. destruct (interfere _); [|reflexivity].
  unfold among. rewrite Empty,Trials.
  destruct (prefix_reads A d s xs u Reads (spread (xs ++ [u]) k)) as [f Run].
  rewrite (try_last _ E _ _ _ U _ f Run).
  apply turn_agrees. intros rs t Len. now rewrite (spread_applies _ _ _ _ (eq_sym Len)).
Qed.

Definition final_trial xs u :=
  all_spent (xs ++ [u]) = [] /\ trials false (xs ++ [u]) = [([],u)] /\ spent u = [] /\
  Forall (fun v => spent v = []) xs.

Theorem final_trial_orders : forall A E P xs u, final_trial xs u ->
  Forall (stable_read P) xs -> maintains P u ->
  exists n, forall d, n <= d -> forall order run, arranged A (xs ++ [u]) order run ->
  forall k s, P s -> operands E false (xs ++ [u]) k d s = run k d s.
Proof.
  intros * [Empty [Trials [U Clean]]] Reads M.
  destruct (stable_list P _ Reads) as [m Ready].
  destruct (stable_around P xs u [] Reads M (Forall_nil _)) as [Keep [n One]].
  exists (m+n). intros d D order run Plan k s Good.
  rewrite (final_trial_source A E xs u d s Empty Trials U
    (harmless_stable P d s xs Good Clean (Ready d ltac:(lia)))).
  symmetry. exact (relative_at_depth A P d _ _ _ Plan (One d ltac:(lia)) Keep k s Good).
Qed.

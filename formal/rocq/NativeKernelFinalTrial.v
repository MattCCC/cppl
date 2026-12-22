From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeCxxSingleAction NativeKernelRelativeOrder NativeKernelRelativeDepth NativeKernelRelativeReads NativeKernelRelativeTrials
  NativeCxxOrderBridge.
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
  forall (k : list rv -> exec A),
    exists order run, arranged A (xs ++ [u]) order run /\
      operands E false (xs ++ [u]) k d s = run k d (begun (xs ++ [u]) s).
Proof.
  intros * Empty k.
  destruct (operands_arranged A E (xs ++ [u]) k s Empty) as (order & run & Plan & Same).
  exists order, run. split; [exact Plan|apply Same].
Qed.

(* A group begins its operands on the same heap, at the same or a later counter. *)
Lemma begun_state : forall us M j, exists j', begun us (State M j) = State M j' /\ j <= j'.
Proof. intros. unfold begun. destruct (interfere us); eexists; split; cbn [memory next]; reflexivity || lia. Qed.

(* Stable reads around one action: every order agrees with left to right. *)
Theorem final_trial_turn : forall A P m xs u, Forall (stable_read P) xs ->
  (forall d, m <= d -> maintains P (at_depth d u)) ->
  exists n, forall d, n <= d -> forall order run, arranged A (xs ++ [u]) order run ->
  forall k s, P s -> run k d s = in_turn false (xs ++ [u]) k d s.
Proof.
  intros * Reads Last. destruct (stable_list P xs Reads) as [n R].
  exists (m+n). intros d D order run Plan k s Good.
  pose proof (R d ltac:(lia)) as Frozen.
  destruct (frozen_plan _ d _ _ _ Plan) as [run' [New Same]].
  rewrite <- Same, <- frozen_turn. apply (relative_order P _ _ _ _ New); [| |exact Good].
  - rewrite map_app. apply stable_prefix; [exact Frozen|]. cbn [map]. right. constructor.
  - rewrite map_app. apply Forall_app. split.
    + eapply Forall_impl; [|exact Frozen]. intros x H. now apply constant_maintains.
    + constructor; [exact (Last d ltac:(lia))|constructor].
Qed.

Definition final_trial xs u :=
  all_spent (xs ++ [u]) = [] /\ trials false (xs ++ [u]) = [([],u)] /\ spent u = [] /\
  Forall (fun v => spent v = []) xs.

Theorem final_trial_orders : forall A E P xs u, final_trial xs u ->
  Forall (stable_read P) xs -> maintains P u ->
  exists n, forall d, n <= d -> forall order run, arranged A (xs ++ [u]) order run ->
  forall k s, P (begun (xs ++ [u]) s) ->
    operands E false (xs ++ [u]) k d s = run k d (begun (xs ++ [u]) s).
Proof.
  intros * [Empty _] Reads M.
  destruct (stable_around P xs u [] Reads M (Forall_nil _)) as [Keep [n One]].
  exists n. intros d D order run Plan k s Good.
  destruct (operands_arranged A E (xs ++ [u]) k s Empty) as (order' & run' & Plan' & Same).
  rewrite Same, (relative_at_depth A P d _ _ _ Plan' (One d D) Keep k _ Good).
  symmetry. exact (relative_at_depth A P d _ _ _ Plan (One d D) Keep k _ Good).
Qed.

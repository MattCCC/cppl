(* Run different checked requests on one caller stack. Plans, local
   layouts, goals, evidence, arguments and failure policies may change.
   Keep the actual post-call clock even if allocation failed. *)
From Stdlib Require Import List Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeKernelObjects NativeKernelEncoding KernelEntry NativeObligations NativeKernelSoundness
  NativeKernelUniversalPublication NativeKernelMemoryEntry NativeKernelCallerLifetime
  NativeKernelCallerHistory NativeKernelPublicHistory NativeKernelObservedInputs
  NativeKernelImagePublication NativeKernelPublicStack NativeKernelStackExecution NativeKernelStackSeries NativeKernelImageStorage NativeKernelRequestBatch.
Import ListNotations.
Local Open Scope nat_scope.

(* The next choice may depend on the original request. Preserve its
   actual input and caller image, including a failed preflight. *)
Section Replacement.
Context {P Q : Type}.
Variable select : request P -> Q.
Definition replace_choice (q : request P) := Request (input q) (layout q) (select q).

Lemma replace_valid : forall qs s,
  batch_valid s (map replace_choice qs) = batch_valid s qs.
Proof.
  unfold batch_valid. induction qs as [|q qs IH]; intros s; [reflexivity|].
  cbn [map forallb replace_choice input layout]. now rewrite IH.
Qed.

Lemma replace_ready : forall qs s,
  Forall (ready s) (map replace_choice qs) <-> Forall (ready s) qs.
Proof. intros. rewrite <- !batch_exact, replace_valid. reflexivity. Qed.

Variable run : P -> call -> exec rv.
Variable other : Q -> call -> exec rv.
Hypothesis Same : forall q s d, other (select q) (at_store (input q) s) d s =
    run (choice q) (at_store (input q) s) d s.

Theorem replace_run : forall qs d s,
  run_batch other (map replace_choice qs) d s = run_batch run qs d s.
Proof.
  induction qs as [|q qs IH]; intros d s; [reflexivity|].
  cbn [map run_batch replace_choice choice input]. rewrite Same.
  destruct (run (choice q) (at_store (input q) s) d s); [now rewrite IH|reflexivity].
Qed.

Theorem replace_checked : forall qs d s,
  checked_batch other (map replace_choice qs) d s = checked_batch run qs d s.
Proof. intros. unfold checked_batch. now rewrite replace_valid, replace_run. Qed.

Theorem replace_end : forall qs s events t,
  batch_end other (map replace_choice qs) s events t <-> batch_end run qs s events t.
Proof.
  intros. split; intros [k Run]; exists k; intros d Le; specialize (Run d Le).
  - now rewrite replace_run in Run.
  - now rewrite replace_run.
Qed.
End Replacement.

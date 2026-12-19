(* Once the image has been checked, arithmetic execution and its
   safety do not require tree witnesses. A caller may try again after
   catching a storage exception. The clock advances between calls. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeCxxPlatform NativeKernelLinearState NativeKernelLinear NativeKernelCallerLifetime
  NativeKernelCallerHistory NativeKernelMemoryEntry NativeKernelSubtractAgreement
  NativeKernelSubtractDecision NativeKernelExpressionExit NativeKernelExpressionScan.
Import ListNotations.
Local Open Scope nat_scope.

Lemma exit_storage : forall E a b R D x y s o,
  subtraction_exit E a b R D x y s o ->
  memory (exit_state s o) = memory s /\ advances_store s (exit_state s o).
Proof.
  intros E a b R D x y s [t r|t e| |] Post; try contradiction.
  all: exact (conj (proj1 (proj1 Post)) (proj1 (proj2 (proj1 Post)))).
Qed.

Definition decoded_exit E R D x y (o : outcome state rv) :=
  match o with
  | Returned _ r => difference_answer R D x y r
  | Raised _ e => only_allocation e /\ served E e
  | Undefined | Terminated => False
  end.

Theorem scanned_subtraction : forall E low under im s a b R x D y,
  live s -> scan_operands E low under im (memory s) a b = Some ((R,x),(D,y)) ->
  exists o, ends (builder_subtract E a b) s o /\
    (forall depth z, builder_subtract E a b depth s = Some z -> z = o) /\
    decoded_exit E R D x y o /\
    memory (exit_state s o) = memory s /\ advances_store s (exit_state s o) /\
    scan_operands E low under im (memory (exit_state s o)) a b = Some ((R,x),(D,y)).
Proof.
  intros E low under im [V m] a b R x D y Live Scan.
  destruct (scan_operands_sound _ _ _ _ _ _ _ _ _ _ _ Scan)
    as [[L [FR [I X]]] [[H [FD [J Y]]] _]].
  destruct (live_subtraction V m E a b R D x y Live L H FR I X FD J Y)
    as (o & End & Unique & Post).
  destruct (exit_storage _ _ _ _ _ _ _ _ _ Post) as [Keep Step].
  exists o. split; [exact End|]. split; [exact Unique|]. split.
  - destruct o; [exact (proj2 Post)|exact (proj2 Post)|contradiction|contradiction].
  - split; [exact Keep|]. split; [exact Step|]. now rewrite Keep.
Qed.

Inductive attempts E a b : state -> list (outcome state rv) -> state -> Prop :=
| EmptyAttempts s : attempts E a b s [] s
| NextAttempt s d o os t :
    builder_subtract E a b d s = Some o ->
    attempts E a b (exit_state s o) os t ->
    attempts E a b s (o :: os) t.

Theorem retries_exist : forall count E low under im s a b R x D y,
  live s -> scan_operands E low under im (memory s) a b = Some ((R,x),(D,y)) ->
  exists os t, attempts E a b s os t /\ length os = count.
Proof.
  induction count as [|k IH]; intros E low under im s a b R x D y Live Scan.
  - exists [],s. split; [constructor|reflexivity].
  - destruct (scanned_subtraction _ _ _ _ _ _ _ _ _ _ _ Live Scan)
      as (o & (d & End) & _ & _ & _ & Step & Next).
    destruct (IH _ _ _ _ _ _ _ _ _ _ _ (proj1 (proj2 Step)) Next) as (os & t & Tail & Count).
    exists (o::os),t. split; [exact (NextAttempt _ _ _ _ d _ _ _ (End d (le_n d)) Tail)|].
    cbn [length]. now rewrite Count.
Qed.

Theorem retries_safe : forall E low under im a b R x D y s os t,
  live s -> scan_operands E low under im (memory s) a b = Some ((R,x),(D,y)) ->
  attempts E a b s os t ->
  Forall (decoded_exit E R D x y) os /\
  memory t = memory s /\ advances_store s t /\
  scan_operands E low under im (memory t) a b = Some ((R,x),(D,y)).
Proof.
  intros E low under im a b R x D y s os t Live Scan Run. revert Live Scan.
  induction Run as [s|s d o os t Done Tail IH]; intros Live Scan.
  - split; [constructor|]. split; [reflexivity|]. split; [apply same_store; auto|exact Scan].
  - destruct (scanned_subtraction _ _ _ _ _ _ _ _ _ _ _ Live Scan)
      as (u & _ & Unique & Answer & Keep & Step & Next).
    specialize (Unique d o Done). subst u.
    destruct (IH (proj1 (proj2 Step)) Next) as [Safe [Memory [Later Last]]].
    split; [now constructor|]. split; [congruence|].
    exact (conj (store_trans _ _ _ Step Later) Last).
Qed.

Theorem repeated_payload : forall E low under im a b R x D y start s os t u p,
  history (State [] start) s ->
  scan_operands E low under im (memory s) a b = Some ((R,x),(D,y)) ->
  attempts E a b s os t -> In (Returned u (expression_success p)) os ->
  p = enc_expression (subtract_rows D R) (x-y) /\ difference_fits R D x y.
Proof.
  intros E low under im a b R x D y start s os t u p Hist Scan Run Found.
  pose proof (proj1 (retries_safe _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 (caller_clock _ _ Hist)) Scan Run))
    as Safe.
  rewrite Forall_forall in Safe. specialize (Safe _ Found).
  destruct Safe as [[Payload [Fit _]]|[err [Bad _]]]; [|discriminate Bad].
  split; [now injection Payload|exact Fit].
Qed.

From Stdlib Require Import List ZArith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear KernelFuel EvidenceReplay
  NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeCxxLogic NativeCxxRepresentation
  NativeKernelObjects NativeKernelEncoding KernelEntry NativeObligations
  NativeKernelSoundness NativeKernelUniversalPublication NativeKernelLiveEntry NativeKernelLivePublication
  NativeKernelCallerLifetime NativeKernelCallerHistory NativeKernelArgumentOwners NativeKernelMemoryEntry
  NativeKernelPublicHistory NativeKernelMemoryImage NativeKernelImageStorage NativeKernelRepresentation NativeKernelObservedInputs NativeKernelImagePublication NativeKernelAllocationTickets NativeKernelAllocationState
  NativeKernelAllocationLog NativeKernelAllocationCoverage NativeKernelAllocationImage
  NativeKernelAllocationFrame NativeKernelAllocationSnapshot NativeKernelAllocationPublication.
Import ListNotations.
Local Open Scope nat_scope.

(* Input recordings are taken at call boundaries. The event lists in
   successive entries must extend a common history, without resets. *)
Record capture := Capture {
  called : call;
  completed : outcome state rv;
  caller_objects : list value;
  caller_ids : list nat;
  caller_bytes : list (list Z);
  entry_events : list allocation_action;
  during_call : list allocation_action
}.

Definition erased_capture x : invocation := (called x,completed x).
Definition exit_events x := entry_events x ++ during_call x.
Definition is_prefix {A} (xs ys : list A) := exists suffix, ys = xs ++ suffix.

Definition capture_ready x :=
  (exists extra, recorded_inputs (called x) (caller_objects x) (entry_events x)
      (caller_ids x) (caller_bytes x) extra) /\
  Forall (keeps (caller_ids x)) (during_call x).

Inductive recorded_calls : state -> list allocation_action -> list capture ->
  state -> list allocation_action -> Prop :=
| RecordStop s events t final :
    history s t -> is_prefix events final ->
    recorded_calls s events [] t final
| RecordNext s events x tail t final :
    history s (before (called x)) -> is_prefix events (entry_events x) ->
    capture_ready x -> checked_run (called x) (completed x) ->
    recorded_calls (exit_state (before (called x)) (completed x)) (exit_events x) tail t final ->
    recorded_calls s events (x::tail) t final.

Lemma prefix_transitive : forall A (xs ys zs : list A),
  is_prefix xs ys -> is_prefix ys zs -> is_prefix xs zs.
Proof. intros * [a ->] [b ->]. exists (a++b). now rewrite app_assoc. Qed.

Theorem common_log : forall s log xs t final, recorded_calls s log xs t final ->
  is_prefix log final /\
  Forall (fun x => capture_ready x /\ is_prefix (exit_events x) final) xs.
Proof.
  intros * Trace. induction Trace as [s log t final H P|s log x xs t final H P R C T [Last All]].
  - split; [exact P|constructor].
  - split.
    + eapply prefix_transitive; [exact P|]. eapply prefix_transitive; [|exact Last].
      now exists (during_call x).
    + constructor; auto.
Qed.

Lemma prefix_audited : forall log final h, is_prefix log final -> audit_events final = Some h ->
  exists before, audit_events log = Some before.
Proof.
  intros * [rest ->] Done. unfold audit_events in Done. apply replay_split in Done as [g [Earlier Later]].
  exists g. exact Earlier.
Qed.

Theorem recorded_observations : forall s log xs t final, recorded_calls s log xs t final ->
  observations s (map erased_capture xs) t.
Proof.
  intros * Trace. induction Trace as [s log t final H P|s log x xs t final H P R C T IH].
  - now constructor.
  - destruct R as [[extra Ready] _].
    destruct (recorded_entry _ _ _ _ _ _ Ready) as [im [sel [Read _]]].
    exact (Observe s (called x) (completed x) (caller_objects x) im _ t H Read C IH).
Qed.

Definition stable_capture x :=
  exists im old current,
    recorded_image (machine (called x)) (low_byte_first (called x)) kernel_underlying
      (caller_objects x) (entry_events x) (caller_ids x) (caller_bytes x) = Some (im,old) /\
    recorded_image (machine (called x)) (low_byte_first (called x)) kernel_underlying
      (caller_objects x) (exit_events x) (caller_ids x) (caller_bytes x) = Some (im,current) /\
    disjoint (allocations im ++ map snd current).

Lemma capture_storage : forall x final h, capture_ready x ->
  is_prefix (exit_events x) final -> audit_events final = Some h -> stable_capture x.
Proof.
  intros * [[extra [_ [im Before]]] Kept] Prefix End.
  destruct (prefix_audited _ _ _ Prefix End) as [mid After].
  destruct (replay_preserves_owners _ _ _ _ _ _ _ _ _ _ _ Before After Kept) as [more [Safe Read]].
  exists im,extra,more. auto.
Qed.

Theorem every_capture_stable : forall s log xs t final h, recorded_calls s log xs t final ->
  audit_events final = Some h -> Forall stable_capture xs.
Proof.
  intros * Trace End. destruct (common_log _ _ _ _ _ Trace) as [_ All].
  eapply Forall_impl; [|exact All]. intros x [Ready Prefix].
  exact (capture_storage x final h Ready Prefix End).
Qed.

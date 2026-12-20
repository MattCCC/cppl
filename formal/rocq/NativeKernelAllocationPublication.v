From Stdlib Require Import List ZArith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear KernelFuel EvidenceReplay
  NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeCxxLogic NativeCxxRepresentation
  NativeKernelObjects NativeKernelEncoding KernelEntry NativeObligations
  NativeKernelSoundness NativeKernelUniversalPublication NativeKernelLiveEntry NativeKernelLivePublication
  NativeKernelCallerLifetime NativeKernelCallerHistory NativeKernelArgumentOwners NativeKernelMemoryEntry
  NativeKernelPublicHistory NativeKernelMemoryImage NativeKernelImageStorage NativeKernelRepresentation NativeKernelObservedInputs NativeKernelImagePublication NativeKernelAllocationTickets NativeKernelAllocationState
  NativeKernelAllocationLog NativeKernelAllocationCoverage NativeKernelAllocationImage.
Import ListNotations.
Local Open Scope nat_scope.

Definition recorded_inputs c owners log ids data extra :=
  inputs_at c owners (memory (before c)) /\
  exists im, recorded_image (machine c) (low_byte_first c) kernel_underlying
    owners log ids data = Some (im,extra).

Theorem recorded_entry : forall c owners log ids data extra,
  recorded_inputs c owners log ids data extra ->
  exists im selected, observed_inputs c owners im /\
    map fst selected = ids /\ map snd selected = allocations im /\
    NoDup (ids ++ map fst extra) /\ disjoint (allocations im ++ map snd extra) /\
    forall id b, survives id b log <-> In (id,b) selected \/ In (id,b) extra.
Proof.
  intros * [Inputs [im Read]].
  destruct (recorded_inversion _ _ _ _ _ _ _ _ _ Read) as [h [xs [_ [_ [_ [Image _]]]]]].
  destruct (recorded_coverage _ _ _ _ _ _ _ _ _ Read) as [selected Layout].
  exists im,selected. exact (conj (conj Image Inputs) Layout).
Qed.

Theorem allocation_execution : forall n owners log ids data extra c,
  history (State [] n) (before c) -> recorded_inputs c owners log ids data extra ->
  (exists o, ends (public_entry c) (before c) o /\ public_exit c o) /\
  (forall p q r s u v x y z,
    exists o, ends (live_check p q r s u v x y z c) (before c) o /\ public_exit c o) /\
  forall o, checked_run c o ->
    public_exit c o /\ o <> Undefined /\ o <> Terminated /\
    advances_store (before c) (exit_state (before c) o) /\
    inputs_at c owners (memory (exit_state (before c) o)) /\
    (forall p, expired (before c) p -> expired (exit_state (before c) o) p) /\
    forall t r p, o = Returned t r -> verdict_of r = Publishes p -> publication c t r p.
Proof.
  intros * History Ready.
  destruct (recorded_entry _ _ _ _ _ _ Ready) as [im [xs [Obs _]]].
  exact (image_execution n owners im c History Obs).
Qed.

Theorem allocation_acceptance : forall n owners log ids data extra c depth t r p C,
  history (State [] n) (before c) -> recorded_inputs c owners log ids data extra ->
  public_entry c depth (before c) = Some (Returned t r) ->
  verdict_of r = Publishes p -> context_of (definitions c) C ->
  r = acceptance_value c /\ p = enc_prop (goal c) /\
  exists P k, goal c = native_of_prop P /\ evidence c = native_of_evid k /\
    (exists l, forall l', l <= l' ->
      kernel_check_at_normal C (S (max_term_depth (limits c))) l' check_certificate P k = true) /\
    forall M : model C, Semantics.holds (m_carrier _ M) (m_interp _ M) [] P.
Proof.
  intros * History Ready.
  destruct (recorded_entry _ _ _ _ _ _ Ready) as [im [xs [Obs _]]].
  exact (image_acceptance n owners im c depth t r p C History Obs).
Qed.

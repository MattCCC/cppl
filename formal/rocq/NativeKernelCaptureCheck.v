(* Boolean checks for the evidence carried by a lifetime capture. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear KernelFuel EvidenceReplay
  NativeExecution NativeCxxValue NativeCxxOperands NativeCxxMachine NativeCxxPlatform NativeCxxLogic NativeCxxRepresentation
  NativeKernelObjects NativeKernelEncoding KernelEntry NativeObligations
  NativeKernelSoundness NativeKernelUniversalPublication NativeKernelLiveEntry NativeKernelLivePublication
  NativeKernelCallerLifetime NativeKernelCallerHistory NativeKernelArgumentOwners NativeKernelMemoryEntry
  NativeKernelPublicHistory NativeKernelMemoryImage NativeKernelImageStorage NativeKernelRepresentation NativeKernelObservedInputs NativeKernelImagePublication NativeKernelAllocationTickets NativeKernelAllocationState
  NativeKernelAllocationLog NativeKernelAllocationCoverage NativeKernelAllocationImage
  NativeKernelAllocationFrame NativeKernelAllocationSnapshot NativeKernelAllocationPublication NativeKernelRecordedCalls.
From CppL Require Import NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources NativeKernelTracePressure.
From CppL Require Import NativeKernelGrantOwnership NativeKernelImageClearance NativeKernelOwnerStorage NativeKernelAllocationRetirement.
From CppL Require Import NativeKernelAllocationReconcile NativeKernelUniqueBase NativeKernelAddressEvent NativeKernelAddressLog.
From CppL Require Import NativeKernelDistinctBase NativeKernelNumberRecovery NativeKernelNumberStream NativeKernelGrantOrdinal.
From CppL Require Import NativeKernelGrantPosition NativeKernelGrantOccurrence NativeKernelAddressReuse NativeKernelOriginList.
From CppL Require Import NativeKernelOwnerOrigins NativeKernelLiveOrigin NativeKernelImageContinuation NativeKernelImagePositions.
From CppL Require Import NativeKernelReleaseOrigin NativeKernelTaggedTrace NativeKernelTagCompleteness NativeKernelLifetimeAudit.
From CppL Require Import NativeKernelAuditPositions NativeKernelAddressImage.
From CppL Require Import NativeKernelLifetimeSource NativeKernelRecordedPublication NativeKernelLifetimeImage.
From CppL Require Import NativeKernelOriginProtection NativeKernelLifetimeEntry NativeKernelLifetimePrefixes.
From CppL Require Import NativeKernelLifetimeCapture.
From CppL Require Import NativeKernelLifetimeSeries NativeKernelLifetimeSnapshot.
From CppL Require Import NativeKernelLifetimePublication NativeKernelOwnerCuts NativeKernelOwnerCandidates NativeKernelOwnerAmbiguity NativeKernelCallerInstruction NativeKernelCallerReplay.
From CppL Require Import NativeKernelPublicLocations.
Import ListNotations.
Local Open Scope nat_scope.



Definition same_lifetime_event (a b : lifetime_event) :=
  match a,b with
  | Obtain x,Obtain y => Z.eqb (base x) (base y) && Z.eqb (extent x) (extent y)
  | ReturnFrom i x,ReturnFrom j y => Nat.eqb i j && Z.eqb x y
  | _,_ => false
  end.

Lemma same_event_exact : forall a b, same_lifetime_event a b = true <-> a = b.
Proof.
  intros [[x e]|i x] [[y f]|j y]; cbn [same_lifetime_event base extent];
    try (split;discriminate); rewrite andb_true_iff,?Nat.eqb_eq,!Z.eqb_eq;
    (split; [intros [-> ->];reflexivity|intros Eq;split;congruence]).
Qed.

Definition extends_trace past events :=
  list_same _ same_lifetime_event (firstn (length past) events) past.

Theorem extends_trace_exact : forall past events,
  extends_trace past events = true <-> is_prefix past events.
Proof.
  intros. unfold extends_trace. rewrite (list_same_iff _ _ same_event_exact). split.
  - intro Eq. exists (skipn (length past) events).
    pose proof (firstn_skipn (length past) events) as H. now rewrite Eq in H.
  - intros [suffix ->]. rewrite firstn_app,Nat.sub_diag,firstn_all,firstn_O,app_nil_r.
    reflexivity.
Qed.

Definition retains_slot positions e :=
  match e with
  | Obtain _ => true
  | ReturnFrom i _ => negb (existsb (Nat.eqb i) positions)
  end.

Lemma retains_slot_exact : forall positions e, retains_slot positions e = true <-> retains positions e.
Proof.
  intros positions [b|i a]; cbn [retains_slot retains]; [tauto|].
  rewrite negb_true_iff,<- not_true_iff_false,existsb_exists.
  split.
  - intros Miss Hit. apply Miss. exists i. now rewrite Nat.eqb_refl.
  - intros Miss (j & Hit & Eq). apply Nat.eqb_eq in Eq. subst j. contradiction.
Qed.

Definition protected_during x := forallb (retains_slot (owner_indices x)) (inside_trace x).

Lemma protected_during_exact : forall x, protected_during x = true <->
  Forall (retains (owner_indices x)) (inside_trace x).
Proof.
  intros. unfold protected_during. rewrite forallb_forall,Forall_forall.
  split; intros All e Hit; apply retains_slot_exact; now apply All.
Qed.

Definition captured_image x :=
  let c := request_call x in
  lifetime_image (machine c) (low_byte_first c) kernel_underlying
    (owner_objects x) (before_trace x) (owner_indices x) (owner_bytes x).

Definition has_image x :=
  match captured_image x with Some _ => true | None => false end.

Lemma has_image_exact : forall x, has_image x = true <->
  exists im extra, captured_image x = Some (im,extra).
Proof.
  intros. unfold has_image. destruct (captured_image x) as [[im extra]|].
  - split;[now exists im,extra|reflexivity].
  - split;[discriminate|intros (im & extra & Bad);discriminate].
Qed.

Definition captured_slots x :=
  locate_inputs (request_call x) (owner_objects x) (memory (before (request_call x))).

Definition check_capture x := captured_slots x && has_image x && protected_during x.

Theorem check_capture_exact : forall x, check_capture x = true <-> trace_ready x.
Proof.
  intros. unfold check_capture,captured_slots,trace_ready,lifetime_inputs.
  rewrite !andb_true_iff,locate_inputs_exact,has_image_exact,protected_during_exact.
  unfold captured_image. split.
  - intros [[Slots (im & extra & Read)] Keep]. split;[|exact Keep].
    exists extra. split;[exact Slots|now exists im].
  - intros [(extra & Slots & im & Read) Keep]. split;[|exact Keep].
    split; [exact Slots|now exists im,extra].
Qed.

Definition check_final_trace events :=
  match audit_lifetimes events with Some _ => true | None => false end.

Lemma check_final_trace_exact : forall raw, check_final_trace raw = true <->
  exists events h, audit_lifetimes raw = Some (events,h).
Proof.
  intros. unfold check_final_trace. destruct (audit_lifetimes raw) as [[events h]|].
  - split; [now exists events,h|reflexivity].
  - split; [discriminate|intros (events & h & Bad);discriminate].
Qed.

Theorem capture_prefix_valid : forall x, check_capture x = true ->
  check_final_trace (before_trace x) = true.
Proof.
  intros x Good. unfold check_capture in Good. rewrite !andb_true_iff in Good.
  destruct Good as [[_ Layout] _]. apply has_image_exact in Layout as (im & extra & Found).
  unfold captured_image in Found. apply lifetime_image_exact in Found as (events & ids & Label & _).
  apply label_parts in Label as [[h Run] _]. apply check_final_trace_exact. now exists events,h.
Qed.

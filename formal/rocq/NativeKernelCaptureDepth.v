(* A finite depth and a full outcome are supplied for each source call.
   Replay never infers agreement from the verdict alone. *)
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
From CppL Require Import NativeKernelCaptureCheck NativeKernelCallerResponse.
From CppL Require Import NativeKernelCaptureReplay.
Import ListNotations.
Local Open Scope nat_scope.



Definition replay_source d x :=
  compare_response (public_entry (request_call x) d (call_start x)) (call_outcome x).

Definition computed_call d x :=
  public_entry (request_call x) d (call_start x) = Some (call_outcome x).

Definition source_call x := exists d, computed_call d x.

Fixpoint replay_sources depths xs :=
  match depths,xs with
  | [],[] => true
  | d::ds,x::rest => replay_source d x && replay_sources ds rest
  | _,_ => false
  end.

Theorem replay_source_exact : forall d x, replay_source d x = true <->
  computed_call d x /\ call_outcome x <> Undefined /\ call_outcome x <> Terminated.
Proof. intros. apply compare_response_exact. Qed.

Theorem source_checked : forall x, source_call x -> checked_capture_run x.
Proof.
  intros x [d Run]. unfold checked_capture_run. exact (SourceDepth _ _ d Run).
Qed.

Theorem sources_exact : forall depths xs, replay_sources depths xs = true <->
  Forall2 (fun d x => replay_source d x = true) depths xs.
Proof.
  induction depths as [|d ds IH]; intros [|x xs]; cbn [replay_sources].
  - split;[constructor|reflexivity].
  - split;[discriminate|intro H;inversion H].
  - split;[discriminate|intro H;inversion H].
  - rewrite andb_true_iff,IH. split; [intros [A B];now constructor|].
    intro Both. inversion Both; subst. now split.
Qed.

Theorem sources_witness : forall xs,
  (exists depths, replay_sources depths xs = true) <->
  Forall (fun x => source_call x /\ call_outcome x <> Undefined /\ call_outcome x <> Terminated) xs.
Proof.
  intros xs. split.
  - intros [depths Good]. apply sources_exact in Good.
    induction Good as [|d x ds rest Hit More IH];[constructor|].
    apply replay_source_exact in Hit as [Run Safe].
    constructor; [|exact IH]. split;[now exists d|exact Safe].
  - intros All. induction All as [|x xs [[d Run] Safe] More [ds Hit]].
    + now exists [].
    + exists (d::ds). cbn [replay_sources]. now rewrite andb_true_iff,replay_source_exact.
Qed.

Theorem sources_checked : forall depths xs, replay_sources depths xs = true ->
  Forall checked_capture_run xs.
Proof.
  intros * Run. pose proof (proj1 (sources_witness xs) (ex_intro _ depths Run)) as All.
  rewrite Forall_forall in *. intros x Hit. exact (source_checked _ (proj1 (All x Hit))).
Qed.

Theorem sources_count : forall depths xs,
  replay_sources depths xs = true -> length depths = length xs.
Proof.
  intros * Run. apply sources_exact in Run. induction Run; simpl; congruence.
Qed.

Theorem sources_index : forall depths xs, replay_sources depths xs = true ->
  forall i x, nth_error xs i = Some x ->
    exists d, nth_error depths i = Some d /\ computed_call d x.
Proof.
  intros * Run. apply sources_exact in Run.
  induction Run as [|d x ds xs Hit More IH]; intros [|i] y At;try discriminate.
  - injection At as <-. exists d. split; [reflexivity|exact (proj1 (proj1 (replay_source_exact _ _) Hit))].
  - exact (IH _ _ At).
Qed.

Theorem sources_append : forall ds xs, replay_sources ds xs = true ->
  forall more ys, replay_sources (ds ++ more) (xs ++ ys) = replay_sources more ys.
Proof.
  intros * Good. apply sources_exact in Good. induction Good as [|d x ds xs Now Rest IH]; [reflexivity|].
  intros. cbn [app replay_sources]. rewrite Now. exact (IH _ _).
Qed.

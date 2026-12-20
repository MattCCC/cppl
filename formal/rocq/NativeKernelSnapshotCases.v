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
From CppL Require Import NativeKernelCaptureDepth.
From CppL Require Import NativeKernelSourceJournal.
From CppL Require Import NativeKernelCallerStackEffect NativeKernelCallerGenerations NativeKernelStackOwners NativeKernelSubtractionInputs.
From CppL Require Import NativeKernelBoundaryKeys NativeKernelRootRewrite NativeKernelLinkedCells NativeKernelFreshExtension.
From CppL Require Import NativeKernelCellRestore NativeKernelHistoryBoundary NativeKernelHistoryInitial NativeKernelStoreBoundary.
From CppL Require Import NativeKernelCallerExpiry NativeKernelBorrowWindow NativeKernelAssignProjection NativeKernelCellDistance.
From CppL Require Import NativeKernelCallerExchange NativeKernelRetireDistance NativeKernelHistoryCost NativeKernelHistoryLower.
From CppL Require Import NativeKernelHistoryMinimum NativeKernelHistoryDuration NativeKernelHistoryLengths NativeKernelCallerSpans.
From CppL Require Import NativeKernelSpanTimetable NativeKernelSpanTotal.
From CppL Require Import NativeKernelCaptureSpans.
From CppL Require Import NativeKernelSnapshotJournal.
From CppL Require Import NativeKernelJournalClock.
From CppL Require Import NativeKernelDepth NativeKernelCommonDepth NativeKernelDepthBisection NativeKernelSeriesThreshold.
From CppL Require Import NativeKernelDepthVector.
From CppL Require Import NativeKernelSeriesCertificate.
From CppL Require Import NativeKernelEndpointCases NativeKernelHistoryWork NativeKernelHistoryWrites NativeKernelSpanTotal.
Import ListNotations.
Local Open Scope nat_scope.



(* The same two endpoints can hide both a short-lived root and a
   write to a cell that will be popped. Neither is needed to replay. *)
Definition costly_steps :=
  [EnterScope VUnit;set_root 5 false VUnit;LeaveScope 5;
    set_root 4 true VUnit;LeaveScope 4;set_root 2 true VUnit].
Definition costly_final := State [(2,Cell 1 VUnit)] 6.

Example transient_and_lost_write :
  replay_caller stacked_two costly_steps = Some costly_final /\
  transient_count (next stacked_two) (memory costly_final) costly_steps = 1 /\
  length (filter is_change costly_steps) = 3 /\
  restore_cost (memory stacked_two) (memory costly_final) = 1.
Proof. vm_compute. repeat split. Qed.

Example compact_reconstruction :
  history_cost stacked_two costly_final = 3 /\
  within_budget stacked_two costly_final 2 = false /\
  time_possible stacked_two costly_final 3 = true /\
  time_possible stacked_two costly_final 6 = true /\
  check_history stacked_two (boundary_script plain_platform stacked_two costly_final) costly_final = true.
Proof. vm_compute. repeat split. Qed.

Example frozen_not_extensible :
  let frozen := (State [] 1,State [] 1) in
  check_total [frozen;frozen] 0 = true /\ check_total [frozen;frozen] 1 = false.
Proof. vm_compute. repeat split. Qed.

Example total_does_not_determine_split :
  let ps := [(State [] 0,State [] 1);(State [] 1,State [] 1);(stacked_two,costly_final)] in
  check_total ps 3 = false /\ check_total ps 5 = true /\
  time_table ps [1;0;4] = true /\ time_table ps [2;0;3] = true /\
  time_table ps [1;1;3] = false.
Proof. vm_compute. repeat split. Qed.

Example skipped_lower_cell_impossible :
  let ps := [(stacked_two,missing_under_top)] in
  check_total ps 12 = false /\ time_table ps [12] = false.
Proof. vm_compute. repeat split. Qed.

Example opening_clock_ambiguity :
  check_snapshots 0 [] stacked_two [] [] = true /\
  check_snapshots 2 [] stacked_two [] [] = true /\
  check_snapshots 3 [] stacked_two [] [] = false /\
  gap_cost (journal_spans 0 [] stacked_two) = 6 /\
  gap_cost (journal_spans 2 [] stacked_two) = 4.
Proof. vm_compute. repeat split. Qed.

Example malformed_stack_rejected :
  let bad := State [(2,Cell 0 VUnit);(2,Cell 1 VUnit)] 5 in
  check_series [] bad [] 0 = false /\ choose_depths [] bad [] 10 = None.
Proof. vm_compute. repeat split. Qed.

Example reused_grant_position :
  let first := Obtain (Block 64 24) in
  let reused := [first; ReturnFrom 0 64; first] in
  check_series [] stacked_two (reused ++ [ReturnFrom 2 64]) 0 = true /\
  check_series [] stacked_two (reused ++ [ReturnFrom 0 64]) 0 = false /\
  check_series [] stacked_two (reused ++ [ReturnFrom 2 65]) 0 = false.
Proof. vm_compute. repeat split. Qed.

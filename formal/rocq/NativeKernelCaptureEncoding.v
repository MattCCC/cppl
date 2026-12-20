From Stdlib Require Import List ZArith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear KernelFuel EvidenceReplay
  NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeCxxLogic NativeCxxRepresentation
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
From CppL Require Import NativeKernelLifetimeSeries NativeKernelCaptureOrigin.
From CppL Require Import NativeKernelLifetimeEquivalence.
Import ListNotations.
Local Open Scope nat_scope.


Fixpoint translate_calls xs :=
  match xs with
  | [] => Some []
  | x::rest =>
      match capture_numbers x with
      | None => None
      | Some y => option_map (cons y) (translate_calls rest)
      end
  end.

Theorem translated_captures : forall xs ys, translate_calls xs = Some ys <->
  Forall2 matches_capture xs ys.
Proof.
  intros. split.
  - revert ys. induction xs as [|x xs IH];intros ys Hit.
    + injection Hit as <-. constructor.
    + cbn [translate_calls] in Hit. destruct (capture_numbers x) as [y|] eqn:Step;[|discriminate].
      destruct (translate_calls xs) as [tail|];[|discriminate].
      injection Hit as <-. constructor;[exact Step|now apply IH].
  - intros Match. induction Match;[reflexivity|]. unfold matches_capture in H.
    cbn [translate_calls]. now rewrite H,IHMatch.
Qed.

Theorem translate_injective : forall xs ys other,
  translate_calls xs = Some ys -> translate_calls other = Some ys -> xs = other.
Proof.
  intros * One Two. apply translated_captures in One,Two. exact (unique_originals _ _ One _ Two).
Qed.

Theorem translate_call_append : forall xs ys, translate_calls xs = Some ys ->
  forall more updates, translate_calls more = Some updates ->
  translate_calls (xs ++ more) = Some (ys ++ updates).
Proof.
  intros * A more updates B. apply translated_captures.
  apply Forall2_app;now apply translated_captures.
Qed.

Theorem translate_call_length : forall xs ys, translate_calls xs = Some ys -> length xs = length ys.
Proof.
  intros * Hit. apply translated_captures in Hit. induction Hit; simpl;congruence.
Qed.

Theorem translate_call_cut : forall xs ys, translate_calls xs = Some ys ->
  forall count, translate_calls (firstn count xs) = Some (firstn count ys) /\
    translate_calls (skipn count xs) = Some (skipn count ys).
Proof.
  intros * Hit. apply translated_captures in Hit. induction Hit;intros [|count].
  - now split.
  - now split.
  - split;[reflexivity|]. apply translated_captures. now constructor.
  - destruct (IHHit count) as [A B]. split;[|exact B].
    unfold matches_capture in H. cbn [firstn translate_calls]. now rewrite H,A.
Qed.

Theorem translate_history : forall n xs after raw events h, audit_lifetimes raw = Some (events,h) ->
  (lifetime_calls (State [] n) [] xs after raw <->
   exists ys, translate_calls xs = Some ys /\ recorded_calls (State [] n) [] ys after events).
Proof.
  intros * Run. split.
  - intros Calls. destruct (numbered_calls _ _ _ _ _ Calls _ _ Run [] initial_arena eq_refl)
      as (ys & Match & History).
    exists ys. split;[now apply translated_captures|assumption].
  - intros (ys & Hit & History). apply translated_captures in Hit.
    exact (proj2 (matching_histories (State [] n) [] [] initial_arena raw events h after xs ys eq_refl Run Hit) History).
Qed.

Theorem checked_history_unique : forall n ys after events h,
  recorded_calls (State [] n) [] ys after events -> audit_events events = Some h ->
  exists! pair, let '(raw,xs) := pair in
    audit_lifetimes raw = Some (events,h) /\ translate_calls xs = Some ys /\
    lifetime_calls (State [] n) [] xs after raw.
Proof.
  intros * History Run.
  destruct (public_history_complete _ _ _ _ _ History Run) as (raw & xs & Valid & Match & Trace & _).
  apply translated_captures in Match. exists (raw,xs). split;[now split;[|split]|].
  intros [other zs] [Second [More _]].
  f_equal.
  - exact (proj1 (lifetime_encoding_unique _ _ _ _ _ Valid Second)).
  - exact (translate_injective _ _ _ Match More).
Qed.

(* The source comparison and the lifetime check concern the very same
   response. The checked prefixes include the entry, the exit and every
   intervening grant or release, even if the call throws. *)
From Stdlib Require Import List Arith Bool.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxRepresentation
  NativeKernelObjects NativeKernelEncoding NativeKernelRepresentation
  NativeKernelFrameBufferLayers NativeKernelFrameBufferPrefix NativeKernelImageStorage
  NativeKernelLifetimeImage NativeKernelLifetimeCapture NativeKernelLifetimePublication
  NativeKernelSeriesCertificate NativeKernelSourceSeries NativeKernelStackFamily
  NativeKernelOutputPathTruth NativeKernelInputPublication NativeKernelPublicationEntry
  NativeKernelPublicationLifetime NativeKernelPublicationWindow
  KernelEntry NativeObligations.
Import ListNotations.
Local Open Scope nat_scope.

Definition accounted x :=
  let c := request_call x in
  exists im, forall prefix suffix, inside_trace x = prefix ++ suffix ->
    exists extra, lifetime_image (machine c) (low_byte_first c) kernel_underlying
      (owner_objects x) (before_trace x ++ prefix) (owner_indices x) (owner_bytes x) = Some (im,extra) /\
      disjoint (allocations im ++ map snd extra) /\
      incl (allocations im ++ map snd extra) (observed_blocks x).

Lemma account_exit : forall x, trace_intact x -> accounted x.
Proof.
  intros x [_ [(im & old & now & Start & Finish & _) _]].
  exists im. intros prefix suffix Cut.
  destruct (reserve_lifetime _ _ _ _ _ _ _ _ _ _ _ Start Finish _ _ Cut) as (extra & Read & Good).
  exists extra. exact (conj Read (conj Good (event_included _ _ _ _ _ Cut Read))).
Qed.

Theorem recorded_execution : forall xs after final cap x,
  checked_inputs xs after final = true -> check_series xs after final cap = true -> In x xs ->
  let c := request_call x in let o := call_outcome x in
  (forall d, cap <= d -> source_check c d (before c) = Some o) /\
  safe_response c o /\ accounted x /\
  forall t r v, o = Returned t r -> verdict_of r = Publishes v ->
    observed_publication c t r v true /\
    exists ts Q e, goal c = native_of_prop (quantified ts Q) /\
      peel (quantified ts Q) (evidence c) (S (max_term_depth (limits c))) = (ts,Q,e) /\
      fixed_placement x (machine c) ts Q.
Proof.
  intros * Inputs Check Member c o.
  destruct (recorded_stages _ _ _ _ _ Inputs Check Member) as (Intact & Post & Run).
  split;[exact Run|]. split;[exact (proj1 Post)|]. split;[exact (account_exit _ Intact)|].
  intros t r v Eq Pub.
  destruct (recorded_storage _ _ _ _ _ _ _ _ Inputs Check Member Eq Pub) as (_ & Truth & Storage & Live).
  exact (conj Truth (single_reservation _ Storage Live)).
Qed.

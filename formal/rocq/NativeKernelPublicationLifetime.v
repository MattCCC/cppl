(* Recover the whole live reservation list at each event boundary of
   a checked call. The same owner image survives. Extra grants may come
   and go, and placement is recalculated at each boundary. *)
From Stdlib Require Import List Bool Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxRepresentation
  NativeKernelRepresentation NativeKernelImageStorage NativeKernelAllocationImage
  NativeKernelLifetimeImage NativeKernelLifetimeSource NativeKernelLifetimeSnapshot
  NativeKernelLifetimeCapture NativeKernelLifetimePublication NativeKernelStackEvidenceSeries
  NativeKernelSeriesCertificate NativeKernelSourceSeries NativeKernelInputPublication
  NativeKernelPublicationEntry NativeKernelPublicationStorage NativeKernelOutputPathTruth
  KernelEntry NativeObligations.
Import ListNotations.
Local Open Scope nat_scope.

Lemma reserve_lifetime : forall E low under owners raw positions data im old inside other,
  lifetime_image E low under owners raw positions data = Some (im,old) ->
  lifetime_image E low under owners (raw ++ inside) positions data = Some (im,other) ->
  forall prefix suffix, inside = prefix ++ suffix ->
    exists extra, lifetime_image E low under owners (raw ++ prefix) positions data = Some (im,extra) /\
      disjoint (allocations im ++ map snd extra).
Proof.
  intros * Before After prefix suffix Cut.
  pose proof (proj2 (lifetime_stable _ _ _ _ _ _ _ _ _ Before _ _ _ After)) as Kept.
  apply lifetime_image_exact in After as (events & ids & Label & _).
  apply label_parts in Label as [[last Valid] _].
  assert (Split : raw ++ inside = (raw ++ prefix) ++ suffix) by now rewrite Cut,app_assoc.
  destruct (lifetime_cut _ _ _ Valid _ _ Split) as (xs & ys & mid & _ & Run & _).
  rewrite Cut,Forall_app in Kept.
  destruct (proj1 (lifetime_preservation _ _ _ _ _ _ _ _ _ Before _ _ _ Run) (proj1 Kept))
    as [extra Current].
  exists extra. split;[exact Current|].
  apply lifetime_image_exact in Current as (log & indices & _ & Read).
  destruct (recorded_inversion _ _ _ _ _ _ _ _ _ Read) as (a & b & _ & _ & _ & _ & Good).
  exact Good.
Qed.

Definition live_publication x :=
  let c := request_call x in
  exists im, forall prefix suffix, inside_trace x = prefix ++ suffix ->
    exists extra,
      lifetime_image (machine c) (low_byte_first c) kernel_underlying (owner_objects x)
        (before_trace x ++ prefix) (owner_indices x) (owner_bytes x) = Some (im,extra) /\
      disjoint (allocations im ++ map snd extra) /\
      backed_publication c (allocations im ++ map snd extra).

Theorem storage_at_events : forall x,
  trace_intact x -> stored_publication (request_call x) -> live_publication x.
Proof.
  intros x [_ [(im & old & current & Before & After & _) _]] Storage.
  exists im. intros prefix suffix Cut.
  destruct (reserve_lifetime _ _ _ _ _ _ _ _ _ _ _ Before After _ _ Cut) as (extra & Read & Good).
  exists extra. exact (conj Read (conj Good (reserve_call _ Storage _ Good))).
Qed.

Theorem recorded_storage : forall xs after final cap x t r v,
  checked_inputs xs after final = true -> check_series xs after final cap = true -> In x xs ->
  call_outcome x = Returned t r -> verdict_of r = Publishes v ->
  let c := request_call x in
  (forall d, cap <= d -> source_check c d (before c) = Some (Returned t r)) /\
  observed_publication c t r v true /\ stored_publication c /\ live_publication x.
Proof.
  intros * Inputs Check Member Eq Pub c.
  destruct (recorded_stages _ _ _ _ _ Inputs Check Member) as (Intact & Post & Run).
  rewrite Eq in Post,Run.
  destruct Post as (_ & _ & _ & _ & _ & Publish).
  destruct (Publish t r v eq_refl Pub) as [Truth [_ Staged]].
  pose proof (proj2 (shape_entry _ _ _ _ (proj1 (proj1 (andb_true_iff _ _) Inputs)) Member)) as Ready.
  pose proof (stage_storage _ _ _ _ Ready (Staged eq_refl)) as Storage.
  exact (conj Run (conj Truth (conj Storage (storage_at_events x Intact Storage)))).
Qed.

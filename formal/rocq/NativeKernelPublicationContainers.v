(* The reserved blocks may include the operands, previously live
   allocations, or both. Site selection does not consume any byte at a
   reserved address. The table check still has to validate its own ABI
   and caller frame. *)
From Stdlib Require Import List ZArith Bool.
From CppL Require Import NativeCxxPlatform NativeCxxRepresentation NativeWideSubtract
  NativeX86Wide NativeX86Linear NativeKernelImageStorage NativeKernelMemoryImage
  NativeKernelExpressionScan NativeKernelContainerOffsets NativeKernelTablePrepared
  NativeKernelTableBoot NativeKernelTableStarted NativeKernelBufferStacks
  NativeKernelBufferStackAccess NativeKernelBufferProjection NativeKernelContainerMemory
  NativeKernelContainerBoot NativeKernelContainerAgreement NativeKernelContainerProbe
  NativeKernelWalkHeaderFrame NativeKernelWalkOutput NativeKernelByteGuard
  NativeKernelBytePause NativeKernelByteAgreement NativeKernelBackingBytes
  NativeKernelByteProbe NativeKernelPublicationSpace NativeKernelStackCheckpoint
  NativeCxxValue.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque scan_operands boot project_stacks stack_site accepted_layout machine_at.

Definition table_access E M G H cl ca bs m im :=
  let h := first_header bs in let g := second_header bs in
  forall low under image V left right x D y prior s p q dst N a pc (tls r : bank) offer,
    bs = allocations image ++ prior ->
    scan_operands E low under image V left right = Some (([],x),(D,y)) ->
    data_words r -> word (tls 40) ->
    match accepted_layout E s im p q dst with
    | false => ~(node_record E /\ disjoint (caller_reserve s (with_stacks im dst) p q))
    | true =>
      let status := boot E s (with_stacks im dst) p q dst N a D (stack_words im) pc x y in
      checked_boot E M G H cl ca h g bs im s p q dst N a D pc x y tls r offer
        low under image V left right status /\
      forall t place n, status = Started t place n ->
        region_replay E M G H cl ca h g bs im s p q dst N D pc x y tls r offer
          low under image V left right t place n /\
        forall visits last, machine_at s p q dst tls r
          (screened s q (both_keys h g) (checked_regions (stack_blocks im) offer)) t place n =
          Some (visits,last) ->
          preserved_at_stop (backing_blocks E cl ca bs im) m last
    end.

Definition placed E M G H cl ca bs :=
  if room_for_stacks E bs cl ca then
    forall m, data_words m -> exists im,
      installed E M G H cl ca bs m im /\ table_access E M G H cl ca bs m im
  else size_max < upper_limit E bs cl ca.

Theorem place_containers : forall E M G H cl ca bs,
  stack_projection E M G H cl ca -> stack_capacity_result E M G H cl ca ->
  disjoint bs -> placed E M G H cl ca bs.
Proof.
  intros * Project Capacity Good. unfold placed.
  destruct (room_for_stacks E bs cl ca) eqn:Room.
  2: { exact (proj1 (Z.leb_gt _ _) Room). }
  intros m W.
  destruct (install_after_caller _ _ _ _ _ _ _ _ Capacity Good W Room) as [im Installed].
  exists im. split;[exact Installed|].
  pose proof (proj1 Installed) as Build.
  pose proof (headers_from_space _ _ _ _ Good Room) as Site.
  destruct (probe_bytes _ _ _ _ _ _ (run_probe _ _ _ _ _ _ Project Capacity)) as [Probe Bytes].
  unfold table_access. cbv zeta.
  intros low under image V left right x D y prior s p q dst N a pc tls r offer Eq Scan R Guard.
  specialize (Probe low under image V left right x D y (first_header bs) (second_header bs) prior m s p q dst N a pc tls r offer
    Scan W R Guard).
  cbv zeta in Probe. rewrite <- Eq in Probe.
  rewrite Site,Build in Probe. destruct Probe as [_ [_ Result]].
  destruct (accepted_layout E s im p q dst) eqn:Layout;[|exact Result].
  split;[exact Result|]. intros t place n Start.
  specialize (Bytes low under image V left right x D y (first_header bs) (second_header bs) prior
    m s p q dst N a pc tls r offer im t place n Scan W R Guard).
  cbv zeta in Bytes. rewrite <- Eq in Bytes. exact (Bytes Site Build Layout Start).
Qed.

Corollary place_checkpoint : forall E s u l h G H cl ca bs,
  stack_checkpoint E s u l h G H cl ca -> disjoint bs ->
  placed E (memory s) G H cl ca bs.
Proof.
  intros * [_ [Project Capacity]].
  exact (place_containers _ _ _ _ _ _ _ Project Capacity).
Qed.

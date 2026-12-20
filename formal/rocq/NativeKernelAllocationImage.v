From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationLog NativeKernelAllocationReconcile NativeKernelAllocationCoverage.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.

(* Check bytes and the fit of each selected block. No second disjointness
   scan is needed after validating the allocator history. *)
Definition recorded_image E low under owners events ids data :=
  match audit_events events with
  | None => None
  | Some h =>
      match gather_grants ids (active h) with
      | None => None
      | Some (selected,other) =>
          if matches (reads_field low) (flat_map (scalar_fields under) owners) data &&
             matches (houses_test E) (flat_map stored owners) (map snd selected)
          then Some (Image data (map snd selected),other) else None
      end
  end.

Theorem recorded_inversion : forall E low under owners events ids data im extra,
  recorded_image E low under owners events ids data = Some (im,extra) ->
  exists h selected, audit_events events = Some h /\
    gather_grants ids (active h) = Some (selected,extra) /\
    im = Image data (map snd selected) /\ read_image E low under owners im = true /\
    disjoint (allocations im ++ map snd extra).
Proof.
  intros * Accept. unfold recorded_image in Accept.
  destruct (audit_events events) as [h|] eqn:Replay; [|discriminate].
  destruct (gather_grants ids (active h)) as [[chosen spare]|] eqn:Selected; [|discriminate].
  destruct (_ && _) eqn:Tests; [|discriminate]. injection Accept as <- <-.
  destruct (gathered_safe _ _ _ _ (audited_arena _ _ Replay) Selected) as [Together Safe].
  exists h,chosen. split; [reflexivity|]. split; [exact Selected|]. split; [reflexivity|].
  split; [|exact Together]. unfold read_image. cbn [allocations integers].
  rewrite Safe,andb_true_r. exact Tests.
Qed.

Theorem recorded_complete : forall E low under owners events ids data h selected extra,
  audit_events events = Some h ->
  gather_grants ids (active h) = Some (selected,extra) ->
  read_image E low under owners (Image data (map snd selected)) = true ->
  recorded_image E low under owners events ids data = Some (Image data (map snd selected),extra).
Proof.
  intros * Replay Found Read. unfold read_image in Read. cbn [integers allocations] in Read.
  rewrite !andb_true_iff in Read. destruct Read as [[Bytes _] Houses].
  unfold recorded_image. now rewrite Replay,Found,Bytes,Houses.
Qed.

Theorem recorded_native : forall E low under owners events ids data im extra,
  recorded_image E low under owners events ids data = Some (im,extra) ->
  native E low under owners.
Proof.
  intros * Good. apply image_exact. exists im.
  destruct (recorded_inversion _ _ _ _ _ _ _ _ _ Good) as [h [xs [_ [_ [_ [Read _]]]]]]. exact Read.
Qed.

Theorem recorded_coverage : forall E low under owners events ids data im extra,
  recorded_image E low under owners events ids data = Some (im,extra) ->
  exists selected, map fst selected = ids /\ map snd selected = allocations im /\
    NoDup (ids ++ map fst extra) /\ disjoint (allocations im ++ map snd extra) /\
    forall id b, survives id b events <-> In (id,b) selected \/ In (id,b) extra.
Proof.
  intros * Good.
  destruct (recorded_inversion _ _ _ _ _ _ _ _ _ Good) as [h [xs [Log [Select [-> [_ Safe]]]]]].
  destruct (audited_arena _ _ Log) as [_ [Unique _]].
  exists xs. split; [exact (proj1 (gather_partition _ _ _ _ Select))|].
  split; [reflexivity|]. split; [exact (gathered_keys _ _ _ _ Unique Select)|].
  exact (conj Safe (all_reservations _ _ _ _ _ Log Select)).
Qed.

Theorem recorded_permutation : forall E low under owners events data h selected extra,
  audit_events events = Some h -> Permutation (active h) (selected ++ extra) ->
  read_image E low under owners (Image data (map snd selected)) = true ->
  exists other, Permutation other extra /\
    recorded_image E low under owners events (map fst selected) data =
      Some (Image data (map snd selected),other).
Proof.
  intros * Replay Parts Read.
  destruct (audited_arena _ _ Replay) as [_ [Keys _]].
  destruct (gather_complete _ _ _ Keys Parts) as [other [Found Perm]].
  exists other. split; [exact Perm|]. eapply recorded_complete; eassumption.
Qed.

Corollary recorded_duplicate : forall E low under owners events ids data, ~ NoDup ids ->
  recorded_image E low under owners events ids data = None.
Proof.
  intros * Repeated. unfold recorded_image.
  destruct (audit_events events) as [h|] eqn:Log; [|reflexivity].
  destruct (audited_arena _ _ Log) as [_ [Keys _]].
  now rewrite (ticket_repeated _ _ Keys Repeated).
Qed.

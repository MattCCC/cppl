From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableRotate NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage.
From CppL Require Import NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationLog
  NativeKernelAllocationReconcile NativeKernelAllocationFrame NativeKernelAllocationRetirement.
From CppL Require Import NativeKernelGrantOwnership.
From CppL Require Import NativeKernelGrantUnwind NativeKernelGrantPrefix.
From CppL Require Import NativeKernelAllocationSnapshot NativeKernelAllocationImage NativeKernelEventCosts NativeKernelIssuedGrants NativeKernelScopedRecovery.
From CppL Require Import NativeKernelOrderedTable.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* The unselected blocks keep their exact order across a new prefix of
   live grants. In particular, selection does not sort equal addresses. *)
Lemma take_below : forall newer id xs b rest,
  ~ In id (map fst newer) -> take_grant id xs = Some (b,rest) ->
  take_grant id (newer ++ xs) = Some (b,newer ++ rest).
Proof.
  induction newer as [|[key c] more IH];intros id xs b rest Apart Take;[exact Take|].
  cbn [map fst] in Apart. cbn [take_grant app].
  destruct (Nat.eqb_spec id key);[subst;exfalso;apply Apart;now left|].
  rewrite (IH id xs b rest);[reflexivity|intros I;apply Apart;now right|exact Take].
Qed.

Theorem gather_below : forall ids newer xs selected extra,
  (forall id, In id ids -> ~ In id (map fst newer)) ->
  gather_grants ids xs = Some (selected,extra) ->
  gather_grants ids (newer ++ xs) = Some (selected,newer ++ extra).
Proof.
  induction ids as [|id tail IH];intros newer xs selected extra Apart Pick.
  - injection Pick as <- <-. reflexivity.
  - cbn [gather_grants] in Pick.
    destruct (take_grant id xs) as [[b rest]|] eqn:Take;[|discriminate].
    destruct (gather_grants tail rest) as [[picked more]|] eqn:Later;[|discriminate].
    injection Pick as <- <-. cbn [gather_grants].
    rewrite (take_below _ _ _ _ _ (Apart id (or_introl eq_refl)) Take).
    rewrite (IH newer rest picked more);[reflexivity| |exact Later].
    intros k Member. apply Apart. now right.
Qed.

Lemma selection_subset : forall ids xs selected extra,
  gather_grants ids xs = Some (selected,extra) -> incl ids (map fst xs).
Proof.
  intros * Pick. pose proof (selected_included _ _ _ _ Pick) as Subset.
  rewrite <- (proj1 (gather_partition _ _ _ _ Pick)). intros k Member.
  apply in_map_iff in Member as (p & <- & Inside). apply in_map. exact (Subset p Inside).
Qed.

Theorem gather_under_allocations : forall ids newer xs selected extra,
  NoDup (map fst (newer ++ xs)) -> gather_grants ids xs = Some (selected,extra) ->
  gather_grants ids (newer ++ xs) = Some (selected,newer ++ extra).
Proof.
  intros * Unique Pick. eapply gather_below;[|exact Pick].
  rewrite map_app in Unique. intros id Member Top.
  exact (nodup_app_apart _ _ _ Unique Top (selection_subset _ _ _ _ Pick id Member)).
Qed.

Theorem active_selection : forall ids h t local selected extra,
  owns_prefix t (active h) local ->
  gather_grants ids (active h) = Some (selected,extra) ->
  exists newer, active t = newer ++ active h /\ Permutation local newer /\
    gather_grants ids (active t) = Some (selected,newer ++ extra).
Proof.
  intros * [[Fresh [Unique Safe]] (newer & State & P)] Pick.
  exists newer. split;[exact State|]. split;[exact P|].
  rewrite State in Unique |- *. exact (gather_under_allocations _ _ _ _ _ Unique Pick).
Qed.

Theorem selection_cancellation : forall ids newer older xs selected extra,
  NoDup (map fst (newer ++ xs)) -> NoDup (map fst (older ++ xs)) ->
  gather_grants ids xs = Some (selected,extra) ->
  (gather_grants ids (newer ++ xs) = gather_grants ids (older ++ xs) <-> newer = older).
Proof.
  intros * First Second Pick.
  rewrite (gather_under_allocations _ _ _ _ _ First Pick),
    (gather_under_allocations _ _ _ _ _ Second Pick).
  split;[|intros ->;reflexivity]. intros Eq. injection Eq as Eq. now apply app_inv_tail in Eq.
Qed.

From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelAllocationTickets NativeKernelAllocationState.
From CppL Require Import NativeKernelAllocationLog.
From CppL Require Import NativeKernelTracePressure NativeKernelAllocationFrame NativeKernelGrantOwnership NativeKernelImageClearance.
From CppL Require Import NativeKernelOwnerStorage.
From CppL Require Import NativeKernelAllocationRetirement NativeKernelAllocationReconcile NativeKernelAllocationCoverage NativeKernelAllocationImage NativeKernelAllocationSnapshot.
From CppL Require Import NativeKernelUniqueBase.
From CppL Require Import NativeKernelAddressEvent.
From CppL Require Import NativeKernelAddressLog NativeKernelDistinctBase.
From CppL Require Import NativeKernelNumberRecovery NativeKernelNumberStream.
From CppL Require Import NativeKernelGrantOrdinal.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


Fixpoint reserve_position raw id : option nat :=
  match raw with
  | [] => None
  | ReserveAt _ :: tail =>
      match id with
      | O => Some 0
      | S k => option_map S (reserve_position tail k)
      end
  | ReleaseAt _ :: tail => option_map S (reserve_position tail id)
  end.

Theorem origin_reserve : forall b raw i,
  grant_origin (ReserveAt b :: raw) (S i) =
  option_map (fun g => (S (fst g),snd g)) (grant_origin raw i).
Proof.
  unfold grant_origin,ordinal. intros. cbn [nth_error firstn reserve_count].
  now destruct (nth_error raw i) as [[c|addr]|].
Qed.

Theorem origin_release : forall addr raw i,
  grant_origin (ReleaseAt addr :: raw) (S i) = grant_origin raw i.
Proof. reflexivity. Qed.

Theorem position_origin : forall raw id i, reserve_position raw id = Some i <->
  exists b, grant_origin raw i = Some (id,b).
Proof.
  induction raw as [|[b|addr] raw IH];intros id i.
  - split;[discriminate|]. intros (c & Hit). destruct i;discriminate.
  - destruct id as [|id];destruct i as [|i].
    + split;[intros;now exists b|reflexivity].
    + rewrite origin_reserve. split;[discriminate|].
      intros (c & Hit). destruct (grant_origin raw i) as [[key v]|];discriminate.
    + split.
      * cbn [reserve_position]. destruct (reserve_position raw id);discriminate.
      * intros (c & Hit). discriminate.
    + rewrite origin_reserve. cbn [reserve_position]. split.
      * destruct (reserve_position raw id) as [j|] eqn:Step;[|discriminate].
        intros Eq. injection Eq as <-. apply IH in Step as (v & Hit).
        exists v. now rewrite Hit.
      * intros (c & Hit). destruct (grant_origin raw i) as [[key v]|] eqn:Eq;[|discriminate].
        injection Hit as -> ->. assert (Pos : reserve_position raw id = Some i).
        { apply IH. now exists c. }
        now rewrite Pos.
  - cbn [reserve_position]. destruct i as [|i].
    + split;[destruct (reserve_position raw id);discriminate|intros (? & Hit);discriminate].
    + rewrite origin_release,<- IH. destruct (reserve_position raw id);simpl;
        split;intros;congruence.
Qed.

Theorem position_range : forall raw id,
  (exists i, reserve_position raw id = Some i) <-> id < reserve_count raw.
Proof.
  induction raw as [|[b|addr] raw IH];intros id.
  - split;[intros [? Eq];discriminate|simpl;lia].
  - destruct id as [|k];[split;[simpl;lia|intros;now exists 0]|].
    specialize (IH k). cbn [reserve_position reserve_count]. rewrite <- Nat.succ_lt_mono.
    rewrite <- IH. destruct (reserve_position raw k) as [i|];simpl.
    + split;intros;[now exists i|now exists (S i)].
    + split;intros [? Eq];discriminate.
  - cbn [reserve_position reserve_count]. rewrite <- IH. destruct (reserve_position raw id) as [i|];simpl.
    + split;intros;[now exists i|now exists (S i)].
    + split;intros [? Eq];discriminate.
Qed.

Theorem position_missing : forall raw id, reserve_position raw id = None <-> reserve_count raw <= id.
Proof.
  intros. pose proof (position_range raw id) as Test. destruct (reserve_position raw id) as [i|].
  - split;[discriminate|]. intros. pose proof (proj1 Test (ex_intro _ i eq_refl)). lia.
  - split;[|reflexivity]. intros. destruct (le_dec (reserve_count raw) id);[assumption|].
    destruct (proj2 Test ltac:(lia)) as [i Contradiction]. discriminate.
Qed.

Theorem origin_unique : forall raw i j id b c,
  grant_origin raw i = Some (id,b) -> grant_origin raw j = Some (id,c) -> i = j /\ b = c.
Proof.
  intros * A B.
  pose proof (proj2 (position_origin _ _ _) (ex_intro _ b A)) as P.
  pose proof (proj2 (position_origin _ _ _) (ex_intro _ c B)) as Q.
  assert (Eq : i = j) by congruence. subst j. split;congruence.
Qed.

Theorem position_stable : forall raw id i, reserve_position raw id = Some i ->
  forall more, reserve_position (raw ++ more) id = Some i.
Proof.
  intros * Pos more. apply position_origin in Pos as [b Hit].
  apply position_origin. exists b. now apply origin_stable.
Qed.

Theorem position_cut : forall raw b more,
  reserve_position (raw ++ ReserveAt b :: more) (reserve_count raw) = Some (length raw).
Proof. intros. apply position_origin. exists b. apply origin_cut. Qed.

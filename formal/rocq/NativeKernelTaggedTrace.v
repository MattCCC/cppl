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
From CppL Require Import NativeKernelGrantPosition NativeKernelGrantOccurrence NativeKernelAddressReuse.
From CppL Require Import NativeKernelOriginList.
From CppL Require Import NativeKernelReleaseOrigin.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


Fixpoint translate_trace past raw :=
  match raw with
  | [] => Some []
  | e::tail =>
      match number_at past e with
      | None => None
      | Some a =>
          option_map (cons a) (translate_trace (past ++ [untag e]) tail)
      end
  end.

Fixpoint attach_origins past actions :=
  match actions with
  | [] => Some []
  | a::tail =>
      match annotate_at past a with
      | None => None
      | Some e =>
          option_map (cons e) (attach_origins (past ++ [forget_number a]) tail)
      end
  end.

Theorem translate_cons : forall past e tail actions,
  translate_trace past (e::tail) = Some actions <->
  exists a rest, actions = a::rest /\ number_at past e = Some a /\
    translate_trace (past ++ [untag e]) tail = Some rest.
Proof.
  intros. cbn [translate_trace]. split.
  - destruct (number_at past e) as [a|];[|discriminate].
    destruct (translate_trace (past ++ [untag e]) tail) as [rest|];[|discriminate].
    intros Eq. injection Eq as <-. now exists a,rest.
  - intros (a & rest & -> & Step & End). now rewrite Step,End.
Qed.

Theorem attach_cons : forall past a tail raw,
  attach_origins past (a::tail) = Some raw <->
  exists e rest, raw = e::rest /\ annotate_at past a = Some e /\
    attach_origins (past ++ [forget_number a]) tail = Some rest.
Proof.
  intros. cbn [attach_origins]. split.
  - destruct (annotate_at past a) as [e|];[|discriminate].
    destruct (attach_origins (past ++ [forget_number a]) tail) as [rest|];[|discriminate].
    intros Eq. injection Eq as <-. now exists e,rest.
  - intros (e & rest & -> & Step & End). now rewrite Step,End.
Qed.

Theorem origins_inverse : forall past raw actions,
  translate_trace past raw = Some actions <-> attach_origins past actions = Some raw.
Proof.
  intros past raw actions. split.
  - revert past actions. induction raw as [|e tail IH];intros past actions Hit.
    + injection Hit as <-. reflexivity.
    + apply translate_cons in Hit as (a & rest & -> & Step & End).
      apply attach_cons. exists e,tail. split;[reflexivity|]. split;[now apply number_annotate|].
      rewrite (counted_observation _ _ _ Step). now apply IH.
  - revert past raw. induction actions as [|a tail IH];intros past raw Hit.
    + injection Hit as <-. reflexivity.
    + apply attach_cons in Hit as (e & rest & -> & Step & End).
      apply translate_cons. exists a,tail. apply number_annotate in Step.
      split;[reflexivity|]. split;[assumption|].
      rewrite <- (counted_observation _ _ _ Step). now apply IH.
Qed.

Theorem erase_translated : forall raw past actions, translate_trace past raw = Some actions ->
  erase_tickets actions = strip_origins raw.
Proof.
  induction raw as [|e tail IH];intros past actions Hit.
  - injection Hit as <-. reflexivity.
  - apply translate_cons in Hit as (a & rest & -> & Step & End).
    unfold erase_tickets,strip_origins in *. simpl.
    now rewrite (counted_observation _ _ _ Step),(IH _ _ End).
Qed.

Theorem translated_size : forall past raw actions, translate_trace past raw = Some actions ->
  length actions = length raw.
Proof.
  intros * Run. pose proof (f_equal (@length address_event) (erase_translated _ _ _ Run)) as Eq.
  unfold erase_tickets,strip_origins in Eq. now rewrite !length_map in Eq.
Qed.

Theorem translated_injective : forall past raw other actions,
  translate_trace past raw = Some actions -> translate_trace past other = Some actions ->
  raw = other.
Proof. intros * A B. apply origins_inverse in A,B. congruence. Qed.

Theorem translate_append : forall raw past actions, translate_trace past raw = Some actions ->
  forall more updates, translate_trace (past ++ strip_origins raw) more = Some updates ->
  translate_trace past (raw ++ more) = Some (actions ++ updates).
Proof.
  induction raw as [|e tail IH];intros past actions Hit more updates End.
  - injection Hit as <-. unfold strip_origins in End. cbn [map] in End. now rewrite app_nil_r in End.
  - apply translate_cons in Hit as (a & rest & -> & Step & Next).
    apply translate_cons. exists a,(rest ++ updates). split;[reflexivity|]. split;[assumption|].
    apply (IH _ _ Next). rewrite <- app_assoc. exact End.
Qed.

Theorem translate_split : forall raw past more full,
  translate_trace past (raw ++ more) = Some full ->
  exists actions updates, full = actions ++ updates /\ translate_trace past raw = Some actions /\
    translate_trace (past ++ strip_origins raw) more = Some updates.
Proof.
  induction raw as [|e raw IH];intros past more full Hit.
  - exists [],full. unfold strip_origins. cbn [map]. rewrite app_nil_r. now split.
  - apply translate_cons in Hit as (a & rest & -> & Step & Next).
    destruct (IH _ _ _ Next) as (xs & ys & -> & L & R).
    exists (a::xs),ys. rewrite <- app_assoc in R.
    split;[reflexivity|]. split;[|exact R]. apply translate_cons. now exists a,xs.
Qed.

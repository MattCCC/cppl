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
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


Fixpoint translate_indices (f : nat -> option nat) xs :=
  match xs with
  | [] => Some []
  | i::tail =>
      match f i, translate_indices f tail with
      | Some k, Some rest => Some (k::rest)
      | _,_ => None
      end
  end.

Definition origin_number raw i := option_map fst (grant_origin raw i).
Definition owner_numbers raw := translate_indices (origin_number raw).
Definition owner_positions raw := translate_indices (reserve_position raw).

Theorem origin_number_iff : forall raw i id,
  origin_number raw i = Some id <-> reserve_position raw id = Some i.
Proof.
  intros. rewrite position_origin. unfold origin_number.
  destruct (grant_origin raw i) as [[j b]|].
  - split.
    + intros Eq. injection Eq as <-. now exists b.
    + intros (c & Eq). injection Eq as -> ->. reflexivity.
  - split;[discriminate|intros (? & Bad);discriminate].
Qed.

Theorem translation_cons : forall f x xs ys,
  translate_indices f (x::xs) = Some ys <->
  exists y rest, ys = y::rest /\ f x = Some y /\ translate_indices f xs = Some rest.
Proof.
  intros. cbn [translate_indices]. split.
  - destruct (f x) as [y|];[|discriminate].
    destruct (translate_indices f xs) as [rest|];[|discriminate].
    intros Eq. injection Eq as <-. now exists y,rest.
  - intros (y & rest & -> & A & B). now rewrite A,B.
Qed.

Theorem translation_pair : forall f xs ys,
  translate_indices f xs = Some ys <-> Forall2 (fun i j => f i = Some j) xs ys.
Proof.
  intros f xs ys. split.
  - revert ys. induction xs as [|i xs IH];intros ys Hit.
    + injection Hit as <-. constructor.
    + apply translation_cons in Hit as (j & rest & -> & One & More). constructor;auto.
  - intros P. induction P;[reflexivity|]. cbn [translate_indices]. now rewrite H,IHP.
Qed.

Theorem translation_size : forall f xs ys, translate_indices f xs = Some ys -> length xs = length ys.
Proof. intros * Hit. apply translation_pair in Hit. induction Hit;simpl;congruence. Qed.

Theorem translation_index : forall f xs ys, translate_indices f xs = Some ys ->
  forall i x, nth_error xs i = Some x -> exists y, nth_error ys i = Some y /\ f x = Some y.
Proof.
  intros * Hit. apply translation_pair in Hit. induction Hit;intros [|i] v Pos;try discriminate.
  - injection Pos as <-. now exists y.
  - exact (IHHit i v Pos).
Qed.

Theorem translation_member : forall f xs ys, translate_indices f xs = Some ys ->
  forall x, In x xs -> exists y, In y ys /\ f x = Some y.
Proof.
  intros * Hit x Inside. apply In_nth_error in Inside as (i & Pos).
  destruct (translation_index _ _ _ Hit i x Pos) as (y & At & Value).
  exists y. split;[eapply nth_error_In;eassumption|assumption].
Qed.

Theorem translation_domain : forall f xs,
  (exists ys, translate_indices f xs = Some ys) <-> Forall (fun i => exists j, f i = Some j) xs.
Proof.
  intros f xs. split.
  - intros (ys & Hit). apply Forall_forall. intros x Inside.
    destruct (translation_member _ _ _ Hit x Inside) as (y & _ & Value). now exists y.
  - intros All. induction All as [|x xs [y Eq] _ [rest More]];[now exists []|].
    exists (y::rest). apply translation_cons. now exists y,rest.
Qed.

Theorem owner_inverse : forall raw positions ids,
  owner_numbers raw positions = Some ids <-> owner_positions raw ids = Some positions.
Proof.
  intros. unfold owner_numbers,owner_positions. rewrite !translation_pair. split.
  - intros P. induction P;[constructor|]. constructor;[now apply origin_number_iff|assumption].
  - intros P. induction P;[constructor|]. constructor;[now apply origin_number_iff|assumption].
Qed.

Theorem owner_extension : forall raw positions ids,
  owner_numbers raw positions = Some ids -> forall more,
    owner_numbers (raw ++ more) positions = Some ids.
Proof.
  intros * Hit more. apply owner_inverse in Hit. apply owner_inverse.
  unfold owner_positions in *. rewrite translation_pair in *.
  induction Hit;[constructor|]. constructor;[now apply position_stable|assumption].
Qed.

Theorem owner_domain : forall raw ids, (exists positions, owner_numbers raw positions = Some ids) <->
  Forall (fun id => id < reserve_count raw) ids.
Proof.
  intros. setoid_rewrite owner_inverse. unfold owner_positions.
  rewrite translation_domain,!Forall_forall. split;intros H x Inside;apply position_range;now apply H.
Qed.

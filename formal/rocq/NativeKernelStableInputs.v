(* A successful check certifies a fixed witness for each input role
   throughout a caller program. It permits several roles in one slot. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxRepresentation NativeCxxLogic NativeCxxFrames NativeKernelObjects NativeKernelEncoding
  NativeKernelRepresentation KernelEntry NativeObligations NativeKernelSoundness NativeKernelOwnerStorage
  NativeKernelCallerLifetime NativeKernelCallerHistory NativeKernelArgumentOwners
  NativeKernelMemoryImage NativeKernelImageStorage.
From CppL Require Import NativeCxxOperands NativeKernelObservedInputs.
From CppL Require Import NativeKernelOwnerCuts.
From CppL Require Import NativeKernelOwnerCandidates.
From CppL Require Import NativeKernelOwnerAmbiguity.
From CppL Require Import NativeKernelPublicLocations NativeKernelBorrowFrame.
From CppL Require Import NativeKernelCallerInstruction NativeKernelCallerReplay NativeKernelCallerStackEffect NativeKernelCallerGenerations.
From CppL Require Import NativeKernelCallerExpiry NativeKernelBorrowWindow NativeKernelSlotReplacement NativeKernelSelectorReplacement.
From CppL Require Import NativeKernelPathReplacement NativeKernelPathOrder NativeKernelProjectionApart NativeKernelAssignProjection.
From CppL Require Import NativeKernelSlotFrame.
Import ListNotations.
Local Open Scope nat_scope.


Definition stable_role c owners M ops role :=
  stable_location M owners (role_argument c role) (role_encoding c role) ops.

Definition stable_inputs c owners M ops := forallb (stable_role c owners M ops) input_roles.

Lemma cut_frame_append : forall r n xs ys, cut_frame r n (xs ++ ys) = true <->
  cut_frame r n xs = true /\ cut_frame r n ys = true.
Proof.
  intros [v|p|p] n xs ys; [cbn [cut_frame];tauto|apply place_frame_join|apply place_frame_join].
Qed.

Theorem stable_inputs_exact : forall c owners M ops, stable_inputs c owners M ops = true <->
  forall role, exists n i, n <= cut_limit (role_argument c role) /\
    slot_at M owners (role_argument c role) (role_encoding c role) n i /\
    cut_frame (role_argument c role) n ops = true.
Proof.
  intros. unfold stable_inputs,stable_role. rewrite forallb_forall. split.
  - intros All role. apply stable_location_exact. now apply All,role_listed.
  - intros All role _. apply stable_location_exact. exact (All role).
Qed.

Theorem stable_empty : forall c owners M, stable_inputs c owners M [] = true <-> inputs_at c owners M.
Proof.
  intros. rewrite stable_inputs_exact,input_candidates. split.
  - intros All role. destruct (All role) as (n & i & Bound & At & _).
    exists (n,i). now apply owner_candidates_exact.
  - intros All role. destruct (All role) as ([n i] & Hit).
    apply owner_candidates_exact in Hit as [Bound At]. exists n,i.
    split;[exact Bound|]. split;[exact At|]. now destruct (role_argument c role).
Qed.

Theorem stable_inputs_split : forall s t prefix c owners suffix,
  live s -> replay_caller s prefix = Some t ->
  stable_inputs c owners (memory s) (prefix ++ suffix) = true ->
  stable_inputs c owners (memory s) prefix = true /\
  stable_inputs c owners (memory t) suffix = true.
Proof.
  intros * Live Run. rewrite !stable_inputs_exact. intro All. split; intro role.
  - destruct (All role) as (n & i & Bound & At & Frame). apply cut_frame_append in Frame as [First _].
    now exists n,i.
  - destruct (All role) as (n & i & Bound & At & Frame). apply cut_frame_append in Frame as [First Last].
    exists n,i. split;[exact Bound|].
    exact (conj (frame_preserves_slot _ _ _ _ _ _ _ _ Live Run At First) Last).
Qed.

Theorem stable_inputs_at_end : forall c owners s ops t, live s -> replay_caller s ops = Some t ->
  stable_inputs c owners (memory s) ops = true -> inputs_at c owners (memory t).
Proof.
  intros * Live Run Stable. apply stable_empty.
  rewrite <- (app_nil_r ops) in Stable. exact (proj2 (stable_inputs_split _ _ _ _ _ _ Live Run Stable)).
Qed.

Theorem stable_inputs_window : forall c owners s ops t, live s -> replay_caller s ops = Some t ->
  stable_inputs c owners (memory s) ops = true ->
  forall k, exists u, replay_caller s (firstn k ops) = Some u /\
    inputs_at c owners (memory u) /\ stable_inputs c owners (memory u) (skipn k ops) = true.
Proof.
  intros * Live Run Stable k. destruct (replay_prefix_state _ _ _ Run k) as [u [Before _]].
  rewrite <- (firstn_skipn k ops) in Stable.
  destruct (stable_inputs_split _ _ _ _ _ _ Live Before Stable) as [Prefix Suffix].
  exists u. split;[exact Before|].
  exact (conj (stable_inputs_at_end _ _ _ _ _ Live Before Prefix) Suffix).
Qed.

Theorem stable_role_witness : forall c owners s ops t, live s -> replay_caller s ops = Some t ->
  stable_inputs c owners (memory s) ops = true ->
  forall role, exists n i v, nth_error owners i = Some v /\ n <= cut_limit (role_argument c role) /\
    forall k u, replay_caller s (firstn k ops) = Some u ->
      inspect_argument (memory u) (role_argument c role) n = Some (v,role_encoding c role).
Proof.
  intros * Live Run Stable role.
  destruct (proj1 (stable_inputs_exact _ _ _ _) Stable role) as (n & i & Bound & (v & Read & At) & Frame).
  exists n,i,v. split;[exact At|]. split;[exact Bound|].
  intros k u Before. exact (framed_argument _ _ _ _ _ _ _ Live Before Read
    (cut_frame_firstn _ _ _ Frame k)).
Qed.

Theorem stable_observation : forall c owners s ops t im, live s -> replay_caller s ops = Some t ->
  stable_inputs c owners (memory s) ops = true -> t = before c ->
  read_image (machine c) (low_byte_first c) kernel_underlying owners im = true ->
  observed_inputs c owners im.
Proof.
  intros * Live Run Stable -> Read. split; [exact Read|].
  exact (stable_inputs_at_end _ _ _ _ _ Live Run Stable).
Qed.

Theorem stable_supply : forall n c owners s ops im, history (State [] n) s ->
  replay_caller s ops = Some (before c) -> stable_inputs c owners (memory s) ops = true ->
  read_image (machine c) (low_byte_first c) kernel_underlying owners im = true -> supplied c.
Proof.
  intros * Past Run Stable Read. apply (observed_supply n c owners im).
  - exact (replay_caller_follow _ _ _ Run _ Past).
  - exact (stable_observation _ _ _ _ _ _ (proj1 (caller_clock _ _ Past)) Run Stable eq_refl Read).
Qed.

(* The same selected owner serves at every cut of every legal plan. *)
From Stdlib Require Import List Bool Arith Lia Permutation.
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
From CppL Require Import NativeKernelStableInputs.
From CppL Require Import NativeKernelProjectionExchange NativeKernelSelectorExchange NativeKernelWritableProjection NativeKernelPathExchange.
From CppL Require Import NativeKernelCallerExchange NativeKernelCallerPermutation NativeKernelCallerSwaps NativeKernelSwapCoverage.
From CppL Require Import NativeKernelEditSelection NativeKernelEditFront NativeKernelEditPlan NativeKernelEditPlanCoverage.
From CppL Require Import NativeKernelResidualSwap.
Import ListNotations.
Local Open Scope nat_scope.


Theorem plan_same_exit : forall plan ops result, order_edits plan ops = Some result ->
  forall s, replay_caller s result = replay_caller s ops.
Proof.
  intros * Run s. symmetry. exact (proj2 (edit_swaps_sound _ _ _ (plan_compiled _ _ _ Run)) s).
Qed.

Theorem plan_retains_borrow : forall plan ops result, order_edits plan ops = Some result ->
  forall p, loses_borrow p ops = loses_borrow p result.
Proof.
  intros * Run p. unfold loses_borrow. apply Bool.eq_true_iff_eq.
  rewrite !existsb_exists. pose proof (plan_permutation _ _ _ Run) as Perm.
  split; intros [x [Hit Lost]]; exists x;split;try assumption.
  - exact (Permutation_in _ Perm Hit).
  - exact (Permutation_in _ (Permutation_sym Perm) Hit).
Qed.

Theorem plan_cut_frame : forall plan ops result, order_edits plan ops = Some result ->
  forall r n, cut_frame r n ops = cut_frame r n result.
Proof.
  intros * Run [v|p|p] n;[reflexivity| |];
    exact (swap_preserves_cuts _ _ _ (plan_compiled _ _ _ Run) (prefix_place p n)).
Qed.

Theorem plan_location : forall plan ops result, order_edits plan ops = Some result ->
  forall M owners r w, stable_location M owners r w ops = stable_location M owners r w result.
Proof.
  intros * Run M owners r w. unfold stable_location.
  induction (owner_candidates M owners r w) as [|[n i] rest IH];[reflexivity|].
  cbn [existsb fst]. now rewrite (plan_cut_frame _ _ _ Run),IH.
Qed.

Theorem plan_input_frame : forall plan ops result, order_edits plan ops = Some result ->
  forall c owners M, stable_inputs c owners M ops = stable_inputs c owners M result.
Proof.
  intros * Run c owners M. unfold stable_inputs,stable_role.
  generalize input_roles. intro roles. induction roles as [|r roles IH];[reflexivity|].
  cbn [forallb]. now rewrite (plan_location _ _ _ Run),IH.
Qed.

Theorem universal_slot : forall c owners s ops,
  live s -> stable_inputs c owners (memory s) ops = true ->
  forall role, exists n i v, nth_error owners i = Some v /\ n <= cut_limit (role_argument c role) /\
    forall plan result, order_edits plan ops = Some result ->
    forall k u, replay_caller s (firstn k result) = Some u ->
      inspect_argument (memory u) (role_argument c role) n = Some (v,role_encoding c role).
Proof.
  intros * Live Stable role.
  destruct (proj1 (stable_inputs_exact _ _ _ _) Stable role)
    as (n & i & Bound & (v & Read & At) & Frame).
  exists n,i,v. split;[exact At|]. split;[exact Bound|].
  intros plan result Valid k u Before. rewrite (plan_cut_frame _ _ _ Valid) in Frame.
  exact (framed_argument _ _ _ _ _ _ _ Live Before Read (cut_frame_firstn _ _ _ Frame k)).
Qed.

Theorem planned_inputs : forall c owners s ops t, live s -> replay_caller s ops = Some t ->
  stable_inputs c owners (memory s) ops = true ->
  forall plan result, order_edits plan ops = Some result ->
  replay_caller s result = Some t /\
  forall k, exists u, replay_caller s (firstn k result) = Some u /\
    inputs_at c owners (memory u) /\ stable_inputs c owners (memory u) (skipn k result) = true.
Proof.
  intros * Live Run Stable plan result Done.
  assert (End : replay_caller s result = Some t) by now rewrite (plan_same_exit _ _ _ Done).
  rewrite (plan_input_frame _ _ _ Done) in Stable.
  exact (conj End (stable_inputs_window _ _ _ _ _ Live End Stable)).
Qed.

Theorem planned_supply : forall n c owners s ops im, history (State [] n) s ->
  replay_caller s ops = Some (before c) -> stable_inputs c owners (memory s) ops = true ->
  read_image (machine c) (low_byte_first c) kernel_underlying owners im = true ->
  forall plan result, order_edits plan ops = Some result ->
  check_history s result (before c) = true /\ observed_inputs c owners im /\ supplied c.
Proof.
  intros * Past Run Stable Read plan result Done.
  assert (End : replay_caller s result = Some (before c)) by now rewrite (plan_same_exit _ _ _ Done).
  rewrite (plan_input_frame _ _ _ Done) in Stable.
  split;[now apply check_history_exact|]. split.
  - exact (stable_observation _ _ _ _ _ _ (proj1 (caller_clock _ _ Past)) End Stable eq_refl Read).
  - exact (stable_supply _ _ _ _ _ _ Past End Stable Read).
Qed.

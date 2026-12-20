From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeExecution NativeCxxPlatform NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeCxxRepresentation
  NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeWideSubtract.
From CppL Require Import NativeKernelBufferPointers.
From CppL Require Import NativeKernelImageStorage NativeKernelSubscriptAllocation NativeKernelBufferIndex.
From CppL Require Import NativeKernelBufferRange NativeKernelNodeSearch NativeKernelNodePacking.
From CppL Require Import NativeKernelBufferSearch NativeKernelBufferShrink.
From CppL Require Import NativeKernelBufferGrant NativeKernelFrameBufferAppend NativeKernelFrameBufferGrowth.
Import ListNotations.
Local Open Scope Z_scope.

(* Select the allocation policy for one reserve or append operation. An append
   which needs storage asks for it before constructing the new value.
   A placement failure therefore stops before any copy request. *)
Definition slots_policy E t cap k bs :=
  if Nat.leb k cap then E else
  match pick_array E t k bs with
  | Some _ => E
  | None => allocation_policy E (fun _ _ _ => true)
  end.

Theorem within_capacity : forall E t cap k bs, (k <= cap)%nat ->
  slots_policy E t cap k bs = E.
Proof. intros. unfold slots_policy. now rewrite (proj2 (Nat.leb_le _ _) H). Qed.

Theorem preserve_refusals : forall E t cap k bs op j req,
  refuses E op j req = true -> refuses (slots_policy E t cap k bs) op j req = true.
Proof.
  intros. unfold slots_policy. destruct (Nat.leb k cap);[assumption|].
  destruct (pick_array E t k bs);[assumption|reflexivity].
Qed.

Theorem slots_fit : forall E t cap k bs i, (cap < k)%nat ->
  serve (slots_policy E t cap k bs) i 0 [Slots t (object_size E t) (Z.of_nat k)] = None ->
  exists p, pick_array E t k bs = Some p /\
    serve E i 0 [Slots t (object_size E t) (Z.of_nat k)] = None.
Proof.
  intros * G. unfold slots_policy. rewrite (proj2 (Nat.leb_gt _ _) G).
  destruct (pick_array E t k bs) as [p|].
  - intros Served. exists p. exact (conj eq_refl Served).
  - cbn [serve demand_of]. destruct (_ || _);[discriminate|].
    destruct (difference_max <? _);discriminate.
Qed.

Theorem reserve_has_room : forall E t cap k bs start stop,
  (cap < k)%nat ->
  reserve_window (slots_policy E t cap k bs) t (object_size E t) cap k start stop None ->
  exists p, pick_array E t k bs = Some p /\
    reserve_window E t (object_size E t) cap k start stop None.
Proof.
  intros * Grow. unfold reserve_window.
  rewrite (proj2 (Z.leb_gt (Z.of_nat k) (Z.of_nat cap)) ltac:(lia)). unfold slots_window.
  destruct (max_frame _ <? _) eqn:Limit;[discriminate|].
  intros (i & Range & Serve).
  destruct (slots_fit E t cap k bs i Grow Serve) as (p & Pick & Original).
  exists p. split;[exact Pick|]. exists i. exact (conj Range Original).
Qed.

Theorem append_has_room : forall E t cap k bs r x start stop,
  (cap < k)%nat ->
  append_window (slots_policy E t cap k bs) t (object_size E t) cap k r x start stop None ->
  exists p, pick_array E t k bs = Some p /\
    append_window E t (object_size E t) cap k r x start stop None.
Proof.
  intros * Grow Window. pose proof Window as (j & out & Begin & End & Slots & Copy).
  destruct out as [e|];[discriminate Copy|].
  destruct (reserve_has_room E t cap k bs start j Grow Slots) as (p & Pick & _).
  exists p. split;[exact Pick|].
  unfold slots_policy in Window. rewrite (proj2 (Nat.leb_gt _ _) Grow), Pick in Window. exact Window.
Qed.

Theorem full_window_failure : forall E t cap k bs start stop,
  (cap < k)%nat -> pick_array E t k bs = None ->
  ~reserve_window (slots_policy E t cap k bs) t (object_size E t) cap k start stop None.
Proof.
  intros * G Exhausted Window.
  destruct (reserve_has_room _ _ _ _ _ _ _ G Window) as (p & Hit & _). congruence.
Qed.

From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeExecution NativeCxxPlatform NativeCxxSyntax NativeCxxSemantics NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeCxxRepresentation
  NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeWideSubtract.
From CppL Require Import NativeKernelBufferPointers.
From CppL Require Import NativeKernelBufferIndex NativeKernelProgram.
From CppL Require Import NativeKernelBufferSource NativeKernelFrameBufferGrowth NativeKernelOrderedTableRotate.
Import ListNotations.
Local Open Scope Z_scope.

(* remove_cell discards the first matching binding.  Uniqueness prevents
   an older binding with the same identifier from becoming visible. *)
Definition retired (M : heap) b :=
  lookup b M = None /\ forall i, fetch M (slot b i) = None.

Theorem retired_lookup : forall M b, lookup b M = None -> retired M b.
Proof.
  intros * H. split;[exact H|]. intro i. unfold fetch. cbn [slot root]. rewrite H. reflexivity.
Qed.

Theorem dropped_lookup : forall M b c, unique M -> lookup b M = Some c ->
  lookup b (drop b M) = None.
Proof.
  intros * U L. exact (remove_cell_gone _ _ _ U (remove_cell_drop _ _ _ L)).
Qed.

Theorem moved_retires : forall t w M n a b xs cap fresh ys k,
  holds t w M a (Some b) xs cap -> unique M -> below n M -> (n <= fresh)%nat ->
  retired (moved_to t M a (Some b) fresh ys k) b.
Proof.
  intros * H U B F. destruct (holds_storage _ _ _ _ _ _ _ H) as [_ [g Old]].
  pose proof (B _ _ Old) as Bound. apply retired_lookup. unfold moved_to.
  rewrite lookup_app_new by (apply lookup_put_none;exact (dropped_lookup _ _ _ U Old)).
  rewrite lookup_cons_ne by lia. reflexivity.
Qed.

Local Opaque frame_run.
Theorem destructor_retires : forall E t M n a b xs cap,
  holds t (object_size E t) M a (Some b) xs cap -> unique M ->
  wp (frame_run E t (object_size E t) fb_destructor [RLoc (at_cell a)])
    (fun s r => r = RVal VUnit /\ retired (memory s) b)
    (fun _ _ => False) (State M n).
Proof.
  intros * H U. destruct (holds_storage _ _ _ _ _ _ _ H) as [Ne [g Old]].
  eapply wp_mono;[exact (frame_destructor_spec _ _ _ _ _ _ _ _ _ (element_width E t) H)| |].
  - intros s r [-> Eq]. split;[reflexivity|]. rewrite Eq. apply retired_lookup.
    eapply dropped_lookup.
    + unfold unique in *. rewrite map_fst_put. exact U.
    + rewrite lookup_put_other by exact Ne. exact Old.
  - intros s e X. exact X.
Qed.

Theorem reserve_lifetime : forall E t M n a b xs cap r k,
  holds t (object_size E t) M a (Some b) xs cap -> unique M -> below n M ->
  gives M r (VSize k) -> NativeCxxHeapLogic.word k ->
  wp (frame_run E t (object_size E t) fb_reserve [RLoc (at_cell a);r])
    (fun s v => v = RVal VUnit /\ (n <= next s)%nat /\
      ((k <= cap)%nat /\ memory s = M \/
       (cap < k)%nat /\ retired (memory s) b /\ exists fresh,
       (n <= fresh < next s)%nat /\
       holds t (object_size E t) (memory s) a (Some fresh) xs k))
    (fun s e => (n <= next s)%nat /\ memory s = M /\ only_allocation e)
    (State M n).
Proof.
  intros * H U B G W.
  eapply wp_mono;[exact (frame_reserve_spec _ _ _ _ _ _ _ _ _ _ _ (element_width E t) H B G W)| |].
  - intros s v (V & N & Change). split;[exact V|]. split;[exact N|].
    destruct Change as [Keep|(Greater & Max & fresh & Range & Eq)];[left;exact Keep|].
    right. split;[exact Greater|]. rewrite Eq. split.
    + exact (moved_retires _ _ _ _ _ _ _ _ _ _ _ H U B (proj1 Range)).
    + exists fresh. split;[exact Range|].
      pose proof (holds_size _ _ _ _ _ _ _ H).
      exact (moved_to_holds t (object_size E t) M n a (Some b) xs cap fresh xs k H B (proj1 Range) ltac:(lia)
        Max (holds_elements _ _ _ _ _ _ _ H)).
  - intros s e X. exact X.
Qed.

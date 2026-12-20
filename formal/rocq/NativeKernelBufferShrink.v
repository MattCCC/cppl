From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeExecution NativeCxxPlatform NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeCxxRepresentation
  NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeWideSubtract.
From CppL Require Import NativeKernelBufferPointers.
From CppL Require Import NativeKernelBufferIndex NativeKernelProgram.
From CppL Require Import NativeKernelBufferSource.
Import ListNotations.
Local Open Scope Z_scope.

Theorem live_prefix : forall E t p xs ys i,
  (i < length xs)%nat ->
  read_live E t p (xs ++ ys) (element_at E t p i) = read_live E t p xs (element_at E t p i).
Proof. intros. rewrite !read_at_slot. now apply nth_error_app1. Qed.

Theorem last_read : forall E t p xs v,
  read_live E t p (xs ++ [v]) (element_at E t p (length xs)) = Some v.
Proof. intros. rewrite read_at_slot, nth_error_app2, Nat.sub_diag by lia. reflexivity. Qed.

Theorem lost_last : forall E t p xs v,
  read_live E t p (xs ++ [v]) (element_at E t p (length xs)) = Some v /\
  read_live E t p xs (element_at E t p (length xs)) = None.
Proof.
  intros. split;[apply last_read|apply spare_inaccessible;lia].
Qed.

Local Opaque frame_run.
Theorem source_pop_last : forall E t M n a b xs v cap p,
  holds t (object_size E t) M a (Some b) (xs ++ [v]) cap ->
  wp (frame_run E t (object_size E t) fb_pop_back [RLoc (at_cell a)])
    (fun s r => r = RVal VUnit /\ next s = n /\
      holds t (object_size E t) (memory s) a (Some b) xs cap /\
      fetch (memory s) (slot b (length xs)) = Some vacant /\
      read_live E t p xs (element_at E t p (length xs)) = None /\
      forall i, (i < length xs)%nat ->
        fetch (memory s) (slot b i) = fetch M (slot b i))
    (fun _ _ => False) (State M n).
Proof.
  intros * H. pose proof (holds_size _ _ _ _ _ _ _ H) as Size.
  rewrite length_app in Size. cbn [length] in Size.
  eapply wp_mono;[exact (frame_pop_back_counted _ _ _ _ _ _ _ _ _ (element_width E t) H)| |].
  - intros s r (R & _ & N & Eq). rewrite removelast_last in Eq.
    assert (New : holds t (object_size E t) (memory s) a (Some b) xs cap).
    { rewrite Eq. apply (stored_holds _ _ _ _ _ _ _ _ H);[lia|].
      pose proof (holds_elements _ _ _ _ _ _ _ H) as All. now apply Forall_app in All as [L _]. }
    destruct (vacant_slot_read E t _ _ _ _ _ p (length xs) New ltac:(lia)) as [Gone Empty].
    split;[exact R|]. split;[exact N|]. split;[exact New|].
    split;[exact Gone|]. split;[exact Empty|]. intros i I.
    destruct (live_slot_read E t M a b _ cap p i H ltac:(rewrite length_app;lia)) as (x & X & Old & _).
    destruct (live_slot_read E t _ _ _ _ _ p i New I) as (y & Y & Now & _).
    rewrite (live_prefix _ _ _ _ _ _ I), Y in X. exact (eq_trans Now (eq_trans X (eq_sym Old))).
  - intros s e (_ & _ & Nil). apply app_eq_nil in Nil as [_ Bad]. discriminate Bad.
Qed.

Theorem source_clear : forall E t M n a b xs cap p,
  holds t (object_size E t) M a (Some b) xs cap ->
  wp (frame_run E t (object_size E t) fb_clear [RLoc (at_cell a)])
    (fun s r => r = RVal VUnit /\
      holds t (object_size E t) (memory s) a (Some b) [] cap /\
      (forall i, (i < cap)%nat -> fetch (memory s) (slot b i) = Some vacant) /\
      forall addr, read_live E t p [] addr = None)
    (fun _ _ => False) (State M n).
Proof.
  intros * H. eapply wp_mono;[exact (frame_clear_spec _ _ _ _ _ _ _ _ _ (element_width E t) H)| |].
  - intros s r [R Eq].
    assert (New : holds t (object_size E t) (memory s) a (Some b) [] cap).
    { rewrite Eq. apply (stored_holds _ _ _ _ _ _ _ _ H);[apply Nat.le_0_l|constructor]. }
    split;[exact R|]. split;[exact New|]. split.
    + intros i I. exact (proj1 (vacant_slot_read E t _ _ _ _ _ p i New (conj (Nat.le_0_l _) I))).
    + intro addr. unfold read_live. destruct (buffer_index _ _ _ _ _) as [[|i]|]; reflexivity.
  - intros s e F. exact F.
Qed.

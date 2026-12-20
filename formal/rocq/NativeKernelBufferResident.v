From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxPlatform NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeCxxRepresentation
  NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideFrame.
From CppL Require Import NativeKernelBufferPointers.
From CppL Require Import NativeKernelImageStorage NativeKernelSubscriptAllocation NativeKernelBufferIndex.
From CppL Require Import NativeKernelBufferSearch NativeKernelBufferSource NativeKernelProgram.
From CppL Require Import NativeKernelBufferRange NativeKernelBufferHeader.
Import ListNotations.
Local Open Scope Z_scope.

Definition array_state E t h (data : option nat) cap bs p :=
  match data with
  | None => p = 0 /\ cap = 0%nat /\ disjoint (header_region h :: bs)
  | Some _ => array_check E t p cap (header_region h :: bs) = true
  end.

Definition place_array E t h (data : option nat) cap bs :=
  match data with
  | None => Some 0
  | Some _ => pick_array E t cap (header_region h :: bs)
  end.

Definition resident_buffer E t M a data xs cap h p bs m :=
  holds t (object_size E t) M a data xs cap /\ header_fits h /\
  array_state E t h data cap bs p /\ data_words m /\ header_image m h p (length xs) cap.

Theorem place_array_state : forall E t M a data xs cap h bs p,
  holds t (object_size E t) M a data xs cap -> disjoint (header_region h :: bs) ->
  place_array E t h data cap bs = Some p ->
  array_state E t h data cap bs p.
Proof.
  intros * H D Placed. destruct data as [b|].
  - exact (pick_valid _ _ _ _ _ D Placed).
  - cbn [place_array] in Placed. injection Placed as <-.
    exact (conj eq_refl (conj (holds_storage _ _ _ _ _ _ _ H) D)).
Qed.

Theorem array_pointer : forall E t h data cap bs p,
  array_state E t h data cap bs p ->
  word p /\ (p = 0 <-> data = None).
Proof.
  intros * State. destruct data as [b|].
  - destruct (proj1 (array_check_exact _ _ _ _ _) State) as [A D].
    pose proof (proj1 (pointer_bounds _ _ _ _ A 0 (Nat.le_0_l _))) as W.
    change (word (p+0)) in W. rewrite Z.add_0_r in W.
    split;[exact W|]. destruct A as [L _]. split;[lia|discriminate].
  - destruct State as [-> _]. split;[unfold word, radix;lia|split;reflexivity].
Qed.

Theorem make_resident : forall E t M a data xs cap h bs p m,
  holds t (object_size E t) M a data xs cap ->
  header_fits h -> disjoint (header_region h :: bs) -> data_words m ->
  place_array E t h data cap bs = Some p ->
  resident_buffer E t M a data xs cap h p bs (header_set m h p (length xs) cap).
Proof.
  intros * H Fits D W Pick.
  pose proof (place_array_state _ _ _ _ _ _ _ _ _ _ H D Pick) as A.
  exact (conj H (conj Fits (conj A (conj
    (header_words _ _ _ _ _ _ _ _ _ _ H (proj1 (array_pointer _ _ _ _ _ _ _ A)) W)
    (header_installed _ _ _ _ _ Fits))))).
Qed.

Theorem resident_size : forall E t M a data xs cap h p bs m,
  resident_buffer E t M a data xs cap h p bs m ->
  m (offset h 16) <= m (offset h 24) /\
  (m (offset h 8) = 0 <-> data = None) /\
  (m (offset h 8) = 0 -> xs = [] /\ m (offset h 24) = 0).
Proof.
  intros * [H [_ [A [_ [P [S C]]]]]].
  pose proof (holds_size _ _ _ _ _ _ _ H) as Size.
  pose proof (proj2 (array_pointer _ _ _ _ _ _ _ A)) as Null.
  rewrite P,S,C. split;[lia|]. split;[exact Null|].
  intros Zp. apply Null in Zp. subst data. destruct A as [_ [-> _]].
  split;[destruct xs;[reflexivity|cbn in Size;lia]|reflexivity].
Qed.

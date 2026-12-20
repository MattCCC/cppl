From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeExecution NativeCxxPlatform NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeCxxRepresentation
  NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideFrame.
From CppL Require Import NativeKernelBufferPointers.
From CppL Require Import NativeKernelImageStorage NativeKernelSubscriptAllocation NativeKernelBufferIndex.
From CppL Require Import NativeKernelBufferSearch NativeKernelBufferSource NativeKernelProgram.
From CppL Require Import NativeKernelBufferRange NativeKernelBufferHeader.
From CppL Require Import NativeKernelBufferResident.
Import ListNotations.
Local Open Scope Z_scope.

Definition checked_slot E t (m : bank) h i :=
  if Z.of_nat i <? m (offset h 16)
  then Some (element_at E t (m (offset h 8)) i)
  else None.

Theorem checked_slot_exact : forall E t M a data xs cap h p bs m i addr,
  resident_buffer E t M a data xs cap h p bs m ->
  (checked_slot E t m h i = Some addr <->
   (i < length xs)%nat /\ addr = element_at E t p i).
Proof.
  intros * (_ & _ & _ & _ & P & S & _). unfold checked_slot. rewrite P,S.
  destruct (Z.ltb_spec (Z.of_nat i) (Z.of_nat (length xs))).
  - split;[intro K;injection K as <-;split;[lia|reflexivity]|intros [_ ->];reflexivity].
  - split;[discriminate|intros [B _];lia].
Qed.

Theorem checked_slot_invalid : forall E t M a data xs cap h p bs m i,
  resident_buffer E t M a data xs cap h p bs m ->
  (checked_slot E t m h i = None <-> (length xs <= i)%nat).
Proof.
  intros * (_ & _ & _ & _ & P & S & _). unfold checked_slot. rewrite S.
  destruct (Z.ltb_spec (Z.of_nat i) (Z.of_nat (length xs)));
    split;try discriminate;try reflexivity;lia.
Qed.

Definition safe_slot E t M data xs cap h p bs m i b addr :=
  data = Some b /\ checked_slot E t m h i = Some addr /\
  word addr /\ (object_alignment E t | addr) /\
  p <= addr /\ addr + object_size E t <= element_at E t p cap /\
  (forall other, In other (header_region h :: bs) ->
    addr + object_size E t <= NativeCxxRepresentation.base other \/
    NativeCxxRepresentation.base other + extent other <= addr) /\
  exists v, read_live E t p xs addr = Some v /\ fetch M (NativeCxxHeap.slot b i) = Some v /\
    settled kernel_layout t v.

Theorem resident_access : forall E t M a data xs cap h p bs m i,
  resident_buffer E t M a data xs cap h p bs m ->
  (i < length xs)%nat -> exists b addr, safe_slot E t M data xs cap h p bs m i b addr.
Proof.
  intros * Image I. pose proof Image as [H [_ [Array _]]].
  pose proof (holds_size _ _ _ _ _ _ _ H) as Size.
  destruct data as [b|];[|destruct Array as [_ [Z _]];lia].
  change (array_check E t p cap (header_region h :: bs) = true) in Array.
  pose proof (proj1 (proj1 (array_check_exact _ _ _ _ _) Array)) as Live.
  destruct (live_index_address E t M a b xs cap p i H Live I) as (W & Align & High & Read).
  exists b,(element_at E t p i). split;[reflexivity|]. split.
  - exact (proj2 (checked_slot_exact _ _ _ _ _ _ _ _ _ _ _ i _ Image) (conj I eq_refl)).
  - split;[exact W|]. split;[exact Align|].
    pose proof (stride_nonnegative E t i).
    split;[unfold element_at;lia|]. split;[exact High|]. split;[|exact Read].
    intros other Member. pose proof (array_check_away _ _ _ _ _ _ Array Member).
    unfold element_at in *. lia.
Qed.

Local Opaque frame_run.
Theorem resident_index : forall E t M n a data xs cap h p bs m i,
  resident_buffer E t M a data xs cap h p bs m -> below n M -> NativeCxxHeapLogic.word i ->
  wp (frame_run E t (object_size E t) fb_index [RLoc (at_cell a);RVal (VSize i)])
    (fun s r => s = State M (S n) /\ exists b addr, r = RLoc (NativeCxxHeap.slot b i) /\
       safe_slot E t M data xs cap h p bs m i b addr)
    (fun s e => s = State M (S n) /\ e = OtherException /\ checked_slot E t m h i = None)
    (State M n).
Proof.
  intros * Image B W. eapply wp_mono;[exact (frame_index_counted _ _ _ _ _ _ _ _ _ _
    (element_width E t) (proj1 Image) B W)| |].
  - intros s r [StateEq (j & D & I & R)].
    destruct (resident_access _ _ _ _ _ _ _ _ _ _ _ _ Image I) as (b & addr & Safe).
    pose proof (proj1 Safe) as Found. rewrite D in Found. injection Found as ->.
    split;[exact StateEq|]. exists b,addr. exact (conj R Safe).
  - intros s e (StateEq & X & I). exact (conj StateEq (conj X
      (proj2 (checked_slot_invalid _ _ _ _ _ _ _ _ _ _ _ i Image) I))).
Qed.

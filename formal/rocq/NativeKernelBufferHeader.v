From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxPlatform NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeCxxRepresentation
  NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideFrame.
From CppL Require Import NativeKernelBufferPointers.
From CppL Require Import NativeKernelImageStorage NativeKernelSubscriptAllocation NativeKernelBufferIndex.
From CppL Require Import NativeKernelBufferRange NativeKernelBufferSearch NativeKernelBufferSource NativeKernelProgram.
Import ListNotations.
Local Open Scope Z_scope.

(* Clang 22 in check.cpp places the pointer and the two size_t members
   at 8, 16 and 24. Do not initialize the leading allocator or padding. *)
Definition header_region h := NativeCxxRepresentation.Block h 32.
Definition header_fits h := 0 < h /\ h + 32 <= radix /\ (8 | h).

Definition header_set (m : bank) h p (size cap : nat) :=
  put (put (put m (h+8) p) (h+16) (Z.of_nat size)) (h+24) (Z.of_nat cap).

Definition header_image (m : bank) h p (size cap : nat) :=
  m (offset h 8) = p /\ m (offset h 16) = Z.of_nat size /\
  m (offset h 24) = Z.of_nat cap.

Theorem header_offsets : forall h, header_fits h ->
  offset h 8 = h+8 /\ offset h 16 = h+16 /\ offset h 24 = h+24 /\
  (8 | h+8) /\ (8 | h+16) /\ (8 | h+24).
Proof.
  intros * (Lo & Hi & [i Eq]). unfold offset. repeat split;
    first [apply Z.mod_small;lia|exists (i+1);lia|exists (i+2);lia|exists (i+3);lia].
Qed.

Theorem header_installed : forall m h p size cap, header_fits h ->
  header_image (header_set m h p size cap) h p size cap.
Proof.
  intros * H. destruct (header_offsets _ H) as (P & S & C & _).
  unfold header_image. rewrite P,S,C. unfold header_set, put.
  repeat rewrite Z.eqb_refl. repeat match goal with
  | |- context [if ?x =? ?y then _ else _] => destruct (Z.eqb_spec x y);[lia|]
  end. repeat split;reflexivity.
Qed.

Theorem header_other : forall m h p size cap a,
  a <> h+8 -> a <> h+16 -> a <> h+24 -> header_set m h p size cap a = m a.
Proof.
  intros. unfold header_set, put.
  repeat match goal with
  | |- context [if ?x =? ?y then _ else _] => destruct (Z.eqb_spec x y);[lia|]
  end. reflexivity.
Qed.

Theorem header_words : forall E t M a data xs cap h p m,
  holds t (object_size E t) M a data xs cap -> word p -> data_words m ->
  data_words (header_set m h p (length xs) cap).
Proof.
  intros * H Ptr W.
  destruct (holds_word t _ M a data xs cap (element_width E t) H) as (Cap & _ & Size & _).
  unfold NativeCxxHeapLogic.word in Cap, Size.
  unfold header_set. repeat apply put_words;try assumption;unfold word, radix;lia.
Qed.

Theorem header_no_clobber : forall E t h p cap bs m size a,
  array_check E t p cap (header_region h :: bs) = true ->
  p <= a < element_at E t p cap -> header_set m h p size cap a = m a.
Proof.
  intros * Valid I.
  pose proof (array_check_away _ _ _ _ _ (header_region h) Valid (or_introl eq_refl)) as Sep.
  cbn [header_region NativeCxxRepresentation.base extent] in Sep. apply header_other;lia.
Qed.

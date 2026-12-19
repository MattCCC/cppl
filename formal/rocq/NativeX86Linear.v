(* The two Clang 22 -O2 x86-64 blocks from Builder::subtract, starting
   at offsets 0x75 and 0xd4. verify_native_wide.sh checks the byte lists
   and their locations against the object built from the pinned source. *)
From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeWideSubtract NativeX86Wide.
From CppL Require Export NativeX86Bytes.
Import ListNotations.
Local Open Scope Z_scope.

Lemma coefficient_decode : decode coefficient_code = Some (Block
  [Op Load64 1 0 16; Op Sub64 1 15 16; Op Load64 2 0 24; Op Sbb64 2 15 24;
   Op Store64 1 0 16; Op Store64 2 0 24] (OnOverflow true) 0x127).
Proof. vm_compute. reflexivity. Qed.

Lemma constant_decode : decode constant_code = Some (Block
  [Op Load64 0 4 16; Op Load64 1 4 24; Op Sub64 0 14 16; Op Sbb64 1 14 24;
   Op Store64 0 4 16; Op Store64 1 4 24] (OnOverflow false) 0x8e).
Proof. vm_compute. reflexivity. Qed.

Definition low (m : bank) p := m (offset p 16).
Definition high (m : bank) p := m (offset p 24).
Definition read_wide m p := wide (low m p) (high m p).
Definition write_wide m p l h := put (put m (offset p 16) l) (offset p 24) h.
Definition data_words (m : bank) := forall a, word (m a).

Lemma separate_halves : forall p, offset p 16 <> offset p 24.
Proof.
  intros p. unfold offset.
  pose proof (Z.div_mod (p + 16) radix ltac:(unfold radix; lia)).
  pose proof (Z.div_mod (p + 24) radix ltac:(unfold radix; lia)).
  unfold radix in *. lia.
Qed.

Lemma read_written : forall m p l h, read_wide (write_wide m p l h) p = wide l h.
Proof.
  intros. unfold read_wide, low, high, write_wide, put.
  rewrite !Z.eqb_refl, (proj2 (Z.eqb_neq _ _) (separate_halves p)). reflexivity.
Qed.

Lemma write_frame : forall m p l h a, a <> offset p 16 -> a <> offset p 24 ->
  write_wide m p l h a = m a.
Proof.
  intros m p l h a L H. unfold write_wide, put.
  rewrite (proj2 (Z.eqb_neq _ _) H), (proj2 (Z.eqb_neq _ _) L). reflexivity.
Qed.

(* Offsets ok and fail are relative to the start of the respective block.
   The observed memory includes every word, including on the overflow edge. *)
Definition block_result code pc (s : cpu) p q ok fail :=
  let m := mem s in
  let d := read_wide m p - read_wide m q in
  exists t, execute code pc s =
      Some (t, offset pc (if in_kind (KI 128) d then ok else fail)) /\
    negb (ofl t) = in_kind (KI 128) d /\
    read_wide (mem t) p = convert (KI 128) d /\
    data_words (mem t) /\
    (forall a, a <> offset p 16 -> a <> offset p 24 -> mem t a = m a).

Lemma arithmetic_result : forall m p q, data_words m ->
  let c := borrow64 (low m p) (low m q) false in
  let l := sub64 (low m p) (low m q) false in
  let h := sub64 (high m p) (high m q) c in
  let d := read_wide m p - read_wide m q in
  negb (overflow64 (high m p) (high m q) c) = in_kind (KI 128) d /\
  read_wide (write_wide m p l h) p = convert (KI 128) d /\
  data_words (write_wide m p l h) /\
  (forall a, a <> offset p 16 -> a <> offset p 24 -> write_wide m p l h a = m a).
Proof.
  intros m p q W c l h d.
  destruct (subtract_words (low m p) (high m p) (low m q) (high m q)
    (W _) (W _) (W _) (W _)) as [V O].
  split; [exact O|]. rewrite read_written. split; [exact V|]. split.
  - intros a. unfold write_wide, put.
    destruct (a =? offset p 24), (a =? offset p 16); first [apply W | apply sub64_word].
  - apply write_frame.
Qed.

Ltac execute_subtract decoded :=
  unfold block_result; cbv zeta; unfold execute; rewrite decoded;
  cbn [body fold_left step reg base displacement operation_of regs mem cf ofl
       put Z.eqb Pos.eqb relative branch];
  lazymatch goal with
  | |- exists _, Some (?t, _) = _ /\ _ => exists t
  end; split; [|apply arithmetic_result; assumption].

Theorem coefficient_execution : forall pc s, data_words (mem s) ->
  block_result coefficient_code pc s (regs s 0) (regs s 15) 0x1e 0x145.
Proof.
  intros pc s W.
  pose proof (proj1 (arithmetic_result _ (regs s 0) (regs s 15) W)) as O.
  execute_subtract coefficient_decode. rewrite <- O.
  unfold low, high. destruct (overflow64 _ _ _); reflexivity.
Qed.

Theorem constant_execution : forall pc s, data_words (mem s) ->
  block_result constant_code pc s (regs s 4) (regs s 14) 0xb0 0x22.
Proof.
  intros pc s W.
  pose proof (proj1 (arithmetic_result _ (regs s 4) (regs s 14) W)) as O.
  execute_subtract constant_decode. rewrite <- O.
  unfold low, high. destruct (overflow64 _ _ _); reflexivity.
Qed.

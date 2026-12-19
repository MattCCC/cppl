(* The byte representation of Wide on the little-endian target. An aligned
   qword store changes eight consecutive bytes. Other aligned words retain
   their eight bytes, even if the Wide subtraction reports overflow. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeCxxValue NativeCxxRepresentation NativeWideSubtract
  NativeX86Wide NativeX86Linear.
Import ListNotations.
Local Open Scope Z_scope.

Definition byte_memory (b : bank) := forall a, byte_value (b a).
Fixpoint octets (n : nat) (b : bank) (a : Z) :=
  match n with
  | O => []
  | S k => b a :: octets k b (a + 1)
  end.

Definition pack (b : bank) : bank := fun a => spelled (octets 8 b a).
Definition view (m : bank) : bank := fun a =>
  nth (Z.to_nat (a mod 8)) (digits 8 (m (a - a mod 8))) 0.

Lemma octets_length : forall n b a, length (octets n b a) = n.
Proof. induction n; intros; cbn [octets length]; [reflexivity | now rewrite IHn]. Qed.

Lemma octets_byte : forall n b a, byte_memory b -> Forall byte_value (octets n b a).
Proof. induction n; intros; constructor; auto. Qed.

Lemma pack_words : forall b, byte_memory b -> data_words (pack b).
Proof.
  intros b B a. pose proof (spelled_range _ (octets_byte 8 b a B)) as R.
  rewrite octets_length in R. exact R.
Qed.

Lemma octets_nth : forall n i b a, (i < n)%nat ->
  nth i (octets n b a) 0 = b (a + Z.of_nat i).
Proof.
  induction n; intros [|i] b a I; try lia; cbn [octets nth].
  - now rewrite Z.add_0_r.
  - rewrite IHn by lia. f_equal. lia.
Qed.

Lemma digits_spelled : forall bs, Forall byte_value bs -> digits (length bs) (spelled bs) = bs.
Proof.
  intros bs H. induction H as [|x xs X T IH]; [reflexivity|].
  cbn [length spelled digits]. unfold byte_value in X.
  rewrite <- (Z.mod_unique (x + 256 * spelled xs) 256 (spelled xs) x) by lia.
  rewrite <- (Z.div_unique (x + 256 * spelled xs) 256 (spelled xs) x) by lia.
  now rewrite IH.
Qed.

Lemma original_byte : forall b a, byte_memory b -> view (pack b) a = b a.
Proof.
  intros b a B. unfold view, pack. pose proof (Z.mod_pos_bound a 8 ltac:(lia)) as R.
  pose proof (digits_spelled _ (octets_byte 8 b (a - a mod 8) B)) as D.
  rewrite octets_length in D. rewrite D, octets_nth by lia. f_equal. lia.
Qed.

Lemma view_word : forall m a, (8 | a) -> octets 8 (view m) a = digits 8 (m a).
Proof.
  intros m a [q H]. apply nth_ext with (d := 0) (d' := 0).
  - rewrite octets_length, digits_length. reflexivity.
  - intros i I. rewrite octets_length in I. rewrite octets_nth by lia. unfold view.
    rewrite <- (Z.mod_unique (a + Z.of_nat i) 8 q (Z.of_nat i)) by lia.
    rewrite Nat2Z.id. replace (a + Z.of_nat i - Z.of_nat i) with a by lia. reflexivity.
Qed.

Lemma octets_split : forall n k b a,
  octets (n + k) b a = octets n b a ++ octets k b (a + Z.of_nat n).
Proof.
  induction n; intros; cbn [Nat.add octets].
  - now rewrite Z.add_0_r.
  - rewrite IHn. replace (a + 1 + Z.of_nat n) with (a + Z.of_nat (S n)) by lia. reflexivity.
Qed.

Lemma spelled_append : forall l h,
  spelled (l ++ h) = spelled l + 2 ^ (8 * Z.of_nat (length l)) * spelled h.
Proof.
  induction l; intros; cbn [app spelled length].
  - change (2 ^ (8 * Z.of_nat 0)) with 1. lia.
  - rewrite IHl. replace (8 * Z.of_nat (S (length l))) with (8 + 8 * Z.of_nat (length l)) by lia.
    rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256. ring.
Qed.

Lemma wide_spelling : forall l h, word l -> word h ->
  spells true (KI 128) (digits 8 l ++ digits 8 h) (wide l h).
Proof.
  intros l h L H. unfold spells. split.
  - apply Forall_app. split; apply digits_bytes.
  - rewrite length_app, !digits_length. split; [reflexivity|]. split; [lia|].
    rewrite spelled_append, digits_length, !spelled_digits.
    change (2 ^ (8 * Z.of_nat 8)) with radix. rewrite (Z.mod_small _ _ L), (Z.mod_small _ _ H).
    unfold wide, signed64, signed_value, word, radix in *.
    destruct (Z.ltb_spec h (2 ^ 63)), (Z.ltb_spec (l + 2 ^ 64 * h) (2 ^ (128 - 1))); lia.
Qed.

(* p is the object base at the block entry. The 16-byte field begins at p+16. *)
Definition field_fits p := 0 <= p /\ p + 32 <= radix /\ (16 | p).

Lemma field_offsets : forall p, field_fits p ->
  offset p 16 = p + 16 /\ offset p 24 = p + 24 /\ (8 | p + 16) /\ (8 | p + 24).
Proof.
  intros p (P & B & q & Q). unfold offset. repeat split.
  - apply Z.mod_small. lia.
  - apply Z.mod_small. lia.
  - exists (2 * q + 2). lia.
  - exists (2 * q + 3). lia.
Qed.

Theorem field_representation : forall m p, data_words m -> field_fits p ->
  spells true (KI 128) (octets 16 (view m) (p + 16)) (read_wide m p).
Proof.
  intros m p W P. destruct (field_offsets p P) as (L & H & A & B).
  rewrite (octets_split 8 8). replace (p + 16 + Z.of_nat 8) with (p + 24) by lia.
  rewrite (view_word m _ A), (view_word m _ B). unfold read_wide, low, high.
  rewrite L, H. apply wide_spelling; apply W.
Qed.

Theorem field_frame : forall b m p, byte_memory b -> field_fits p ->
  (forall a, a <> offset p 16 -> a <> offset p 24 -> m a = pack b a) ->
  forall a, a < p + 16 \/ p + 32 <= a -> view m a = b a.
Proof.
  intros b m p B P F a A. destruct (field_offsets p P) as (L & H & _).
  pose proof (Z.mod_pos_bound a 8 ltac:(lia)). rewrite <- (original_byte b a B).
  unfold view. rewrite F by lia. reflexivity.
Qed.

(* The integer operations of the x86-64 SUB/SBB pair in Builder::subtract.
   Registers and memory words contain unsigned bit patterns. Only OF and the
   reconstruction of the C++ value interpret a sign bit. *)
From Stdlib Require Import ZArith Bool Lia.
From CppL Require Import NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxLogic.
Local Open Scope Z_scope.

Definition radix := 2 ^ 64.
Definition word (z : Z) := 0 <= z < radix.
Definition signed64 (z : Z) := if z <? 2 ^ 63 then z else z - radix.
Definition wide (lo hi : Z) := signed64 hi * radix + lo.

Definition sub64 (x y : Z) (cf : bool) := (x - y - Z.b2z cf) mod radix.
Definition borrow64 (x y : Z) (cf : bool) := x <? y + Z.b2z cf.
Definition overflow64 (x y : Z) (cf : bool) :=
  let z := signed64 x - signed64 y - Z.b2z cf in
  (z <? - 2 ^ 63) || (2 ^ 63 <=? z).

Lemma signed64_range : forall x, word x ->
  - 2 ^ 63 <= signed64 x < 2 ^ 63 /\ exists q, x = signed64 x + radix * q.
Proof.
  intros x X. unfold signed64, word, radix in *. destruct (Z.ltb_spec x (2 ^ 63)).
  - split; [lia | exists 0; lia].
  - split; [lia | exists 1; lia].
Qed.

Lemma wide_range : forall l h, word l -> word h -> in_kind (KI 128) (wide l h) = true.
Proof.
  intros l h L H. pose proof (proj1 (signed64_range h H)).
  unfold wide, word, radix in *. cbn [in_kind]. rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt. lia.
Qed.

(* Surjectivity matters here: the input relation covers every Wide value. *)
Lemma wide_words : forall x, in_kind (KI 128) x = true ->
  exists l h, word l /\ word h /\ wide l h = x.
Proof.
  intros x X. cbn [in_kind] in X. rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt in X.
  pose proof (Z.div_mod x radix ltac:(unfold radix; lia)) as E.
  pose proof (Z.mod_pos_bound x radix ltac:(unfold radix; lia)) as R.
  exists (x mod radix). destruct (Z.ltb_spec (x / radix) 0).
  - exists (x / radix + radix). unfold word, wide, signed64, radix in *.
    destruct (Z.ltb_spec (x / 2 ^ 64 + 2 ^ 64) (2 ^ 63)); lia.
  - exists (x / radix). unfold word, wide, signed64, radix in *.
    destruct (Z.ltb_spec (x / 2 ^ 64) (2 ^ 63)); lia.
Qed.

Lemma sub64_word : forall x y c, word (sub64 x y c).
Proof. intros. apply Z.mod_pos_bound. unfold radix. lia. Qed.

Lemma low_borrow : forall x y, word x -> word y ->
  sub64 x y false = x - y + radix * Z.b2z (borrow64 x y false).
Proof.
  intros x y X Y. unfold sub64, borrow64, word, radix in *. cbn [Z.b2z].
  destruct (Z.ltb_spec x (y + 0)); cbn [Z.b2z]; symmetry.
  - apply Z.mod_unique with (-1); lia.
  - apply Z.mod_unique with 0; lia.
Qed.

Lemma high_subtract : forall x y c, word x -> word y ->
  exists q, signed64 x - signed64 y - Z.b2z c =
    signed64 (sub64 x y c) + radix * q.
Proof.
  intros x y c X Y.
  destruct (signed64_range x X) as [_ [i A]], (signed64_range y Y) as [_ [j B]].
  destruct (signed64_range _ (sub64_word x y c)) as [_ [k C]].
  pose proof (Z.div_mod (x - y - Z.b2z c) radix ltac:(unfold radix; lia)) as D.
  exists ((x - y - Z.b2z c) / radix + k - i + j).
  unfold sub64, radix in *. lia.
Qed.

Theorem subtract_words : forall xl xh yl yh,
  word xl -> word xh -> word yl -> word yh ->
  let cf := borrow64 xl yl false in
  let d := wide xl xh - wide yl yh in
  wide (sub64 xl yl false) (sub64 xh yh cf) = convert (KI 128) d /\
  negb (overflow64 xh yh cf) = in_kind (KI 128) d.
Proof.
  intros xl xh yl yh A B C D cf d.
  pose proof (low_borrow xl yl A C) as Low. fold cf in Low.
  pose proof (sub64_word xl yl false) as L.
  destruct (high_subtract xh yh cf B D) as [q High].
  pose proof (proj1 (signed64_range _ (sub64_word xh yh cf))) as H.
  unfold d, wide, word, radix in *. split.
  - rewrite convert_centers by lia. rewrite <- Z.add_move_r.
    apply Z.mod_unique with q; lia.
  - cbn [in_kind]. unfold overflow64. apply Bool.eq_true_iff_eq.
    rewrite Bool.negb_true_iff, Bool.orb_false_iff, Bool.andb_true_iff,
      Z.ltb_ge, Z.leb_gt, Z.leb_le, Z.ltb_lt. lia.
Qed.

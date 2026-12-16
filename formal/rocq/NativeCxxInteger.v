(* Integer arithmetic of the C++ subset: promotion, the usual conversions,
   modular unsigned arithmetic, and signed arithmetic whose overflow, division
   by zero and out-of-range shifts are undefined (None). *)
From Stdlib Require Import ZArith Bool Lia.
From CppL Require Import NativeCxxSyntax NativeCxxValue.
Local Open Scope Z_scope.

Definition modular (bits z : Z) : Z := z mod 2 ^ bits.
Definition centered (bits z : Z) : Z :=
  let r := z mod 2 ^ bits in if r <? 2 ^ (bits - 1) then r else r - 2 ^ bits.

(* Whether z is a value of the type. *)
Definition in_kind (k : ikind) (z : Z) : bool :=
  match k with
  | KBool => (0 <=? z) && (z <=? 1)
  | KChar => (-128 <=? z) && (z <=? 127)
  | KI b => (- 2 ^ (b - 1) <=? z) && (z <? 2 ^ (b - 1))
  | KU b => (0 <=? z) && (z <? 2 ^ b)
  | KLiteral => (0 <=? z) && (z <? 128)
  end.

(* Conversion to an integer type never fails; to bool it tests for zero. *)
Definition convert (k : ikind) (z : Z) : Z :=
  if in_kind k z then z else
  match k with
  | KBool => 1
  | KChar => centered 8 z
  | KI b => centered b z
  | KU b => modular b z
  | KLiteral => z
  end.

Definition promote (k : ikind) : option ikind :=
  match k with
  | KBool | KChar => Some (KI 32)
  | KI b => Some (if b <? 32 then KI 32 else k)
  | KU b => Some (if b <? 32 then KI 32 else k)
  | KLiteral => None
  end.

(* The common type of two promoted operands. *)
Definition common (a b : ikind) : option ikind :=
  match a, b with
  | KI x, KI y => Some (KI (Z.max x y))
  | KU x, KU y => Some (KU (Z.max x y))
  | KI x, KU y | KU y, KI x => Some (if x <=? y then KU y else KI x)
  | _, _ => None
  end.

(* A result of the type: unsigned wraps, signed must fit. *)
Definition represent (k : ikind) (z : Z) : option (ikind * Z) :=
  match k with
  | KU b => Some (k, if in_kind k z then z else modular b z)
  | _ => if in_kind k z then Some (k, z) else None
  end.

Definition both (k l : ikind) : option ikind :=
  match promote k, promote l with Some a, Some b => common a b | _, _ => None end.

Definition shift_count (k : ikind) (n : Z) : bool :=
  match k with KI b | KU b => (0 <=? n) && (n <? b) | _ => false end.

Definition arith (op : binop) (k : ikind) (x : Z) (l : ikind) (y : Z) : option (ikind * Z) :=
  match op with
  | BShl | BShr =>
      match promote k, promote l with
      | Some a, Some _ =>
          if shift_count a y then
            match op with
            | BShr => Some (a, Z.shiftr x y)
            | _ => let z := Z.shiftl x y in Some (a, convert a z)
            end
          else None
      | _, _ => None
      end
  | _ =>
      match both k l with
      | None => None
      | Some c =>
          let x := convert c x in let y := convert c y in
          match op with
          | BAdd => represent c (x + y)
          | BSub => represent c (x - y)
          | BMul => represent c (x * y)
          | BDiv => if y =? 0 then None else represent c (Z.quot x y)
          | BRem => if y =? 0 then None
                    else match represent c (Z.quot x y) with Some _ => represent c (Z.rem x y) | None => None end
          | BAnd => represent c (Z.land x y)
          | BOr => represent c (Z.lor x y)
          | BXor => represent c (Z.lxor x y)
          | BEq => Some (KBool, Z.b2z (x =? y))
          | BNe => Some (KBool, Z.b2z (negb (x =? y)))
          | BLt => Some (KBool, Z.b2z (x <? y))
          | BLe => Some (KBool, Z.b2z (x <=? y))
          | BGt => Some (KBool, Z.b2z (y <? x))
          | BGe => Some (KBool, Z.b2z (y <=? x))
          | _ => None
          end
      end
  end.

Definition negate (k : ikind) (x : Z) : option (ikind * Z) :=
  match promote k with Some a => represent a (- x) | None => None end.
Definition complement (k : ikind) (x : Z) : option (ikind * Z) :=
  match promote k with
  | Some (KU b) => Some (KU b, 2 ^ b - 1 - x)
  | Some a => represent a (Z.lnot x)
  | None => None
  end.

Lemma convert_in_kind : forall k z, in_kind k z = true -> convert k z = z.
Proof. unfold convert. intros k z ->. reflexivity. Qed.

Lemma represent_in_kind : forall k z, in_kind k z = true -> represent k z = Some (k, z).
Proof. intros k z H. unfold represent. destruct k; rewrite H; reflexivity. Qed.

(* Binary digits. *)
Lemma land_low : forall x, Z.land x 1 = x mod 2.
Proof. intros x. exact (Z.land_ones x 1 ltac:(lia)). Qed.
Lemma lor_disjoint : forall x y, Z.land x y = 0 -> Z.lor x y = x + y.
Proof. intros x y H. rewrite <- Z.lxor_lor, Z.add_nocarry_lxor by exact H. reflexivity. Qed.
(* A number below 2^n under a multiple of 2^n. *)
Lemma lor_low : forall n x y, 0 <= n -> 0 <= y < 2 ^ n -> Z.lor (x * 2 ^ n) y = x * 2 ^ n + y.
Proof.
  intros n x y Hn Hy. apply lor_disjoint. apply Z.bits_inj'. intros i Hi.
  rewrite Z.land_spec, Z.bits_0. destruct (Z.lt_ge_cases i n) as [L|L].
  - rewrite Z.mul_pow2_bits_low by exact L. reflexivity.
  - destruct (Z.eq_dec y 0) as [->|N]; [rewrite Z.testbit_0_l; apply andb_false_r|].
    rewrite (Z.bits_above_log2 y i); [apply andb_false_r | lia |]. apply Z.lt_le_trans with n; [|exact L].
    apply Z.log2_lt_pow2; lia.
Qed.
Lemma lor_bit : forall x b, 0 <= b < 2 -> Z.lor (x * 2) b = x * 2 + b.
Proof. intros x b H. exact (lor_low 1 x b ltac:(lia) H). Qed.
(* The digit of x at k - 1. *)
Lemma digit_below : forall x k, 0 < k -> x / 2 ^ (k - 1) = 2 * (x / 2 ^ k) + (x / 2 ^ (k - 1)) mod 2.
Proof.
  intros x k H. replace (2 ^ k) with (2 ^ (k - 1) * 2).
  - rewrite <- Z.div_div by lia. apply Z.div_mod. lia.
  - replace k with (Z.succ (k - 1)) at 2 by lia. rewrite Z.pow_succ_r by lia. lia.
Qed.

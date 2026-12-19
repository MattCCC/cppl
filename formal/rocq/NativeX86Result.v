(* The successful successor of JNO. The four qword moves are followed by
   MOV r/m8, imm8. The byte store is the last instruction of this range.
   Its byte-addressed semantics does not read the previous discriminator. *)
From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxRepresentation NativeWideSubtract
  NativeX86Wide NativeX86Linear NativeWideMemory.
Import ListNotations.
Local Open Scope Z_scope.

Record byte_store := StoreByte { target : Z; disp : Z; immediate : Z }.

Fixpoint stores (fuel : nat) (code : list Z) : option (list instruction * byte_store) :=
  match fuel with
  | O => None
  | S k =>
    match code with
    | [0xc6; m; d; v] =>
        (* No REX extension. Only /0 with one displacement byte. *)
        match operand 0x48 m [d; v] with
        | Some ((0, p, a), [x]) => Some ([], StoreByte p a x)
        | _ => None
        end
    | rex :: op :: m :: tail =>
        match opcode op, operand rex m tail with
        | Some t, Some ((r, p, d), xs) =>
            match stores k xs with
            | Some (ops, b) => Some (Op t r p d :: ops, b)
            | None => None
            end
        | _, _ => None
        end
    | _ => None
    end
  end.

Definition decode_stores code :=
  if forallb (fun b => (0 <=? b) && (b <? 256)) code
  then stores (length code) code else None.

Definition run_stores code pc s : option (bank * Z) :=
  match decode_stores code with
  | Some (ops, b) =>
      let t := fold_left step ops s in
      let a := offset (regs t (target b)) (disp b) in
      Some (put (view (mem t)) a (immediate b), offset pc (Z.of_nat (length code)))
  | None => None
  end.

Lemma result_decode : decode_stores result_code = Some
  ([Op Load64 2 4 0; Op Store64 2 3 0; Op Store64 0 3 16; Op Store64 1 3 24],
   StoreByte 3 48 1).
Proof. vm_compute. reflexivity. Qed.

Definition result_fits p := field_fits p /\ p + 64 <= radix.
Definition result_words m p root l h := write_wide (put m p root) p l h.
Definition result_bytes m p root l h := put (view (result_words m p root l h)) (p + 48) 1.

Lemma base_offset : forall p, field_fits p -> offset p 0 = p.
Proof.
  intros p (P & H & A). unfold offset. rewrite Z.add_0_r. apply Z.mod_small. lia.
Qed.

Lemma result_stores : forall pc s, result_fits (regs s 3) -> field_fits (regs s 4) ->
  run_stores result_code pc s =
    Some (result_bytes (mem s) (regs s 3) (mem s (regs s 4)) (regs s 0) (regs s 1),
          offset pc 19).
Proof.
  intros pc s [P H] S. unfold run_stores. rewrite result_decode.
  cbn [fold_left step reg base displacement operation_of regs mem cf ofl
       put Z.eqb Pos.eqb target disp immediate].
  rewrite (base_offset _ P), (base_offset _ S).
  assert (T : offset (regs s 3) 48 = regs s 3 + 48).
  { unfold offset, field_fits in *. apply Z.mod_small. lia. }
  rewrite T. reflexivity.
Qed.

Lemma tag_outside : forall n m p a, a + Z.of_nat n <= p ->
  octets n (put m p 1) a = octets n m a.
Proof.
  induction n; intros m p a A; [reflexivity|].
  cbn [octets]. rewrite IHn by lia. unfold put at 1.
  rewrite (proj2 (Z.eqb_neq a p) ltac:(lia)). reflexivity.
Qed.

Definition returned_bytes out p root z :=
  spells true (KU 64) (octets 8 out p) root /\
  spells true (KI 128) (octets 16 out (p + 16)) z /\
  spells true KBool (octets 1 out (p + 48)) 1.

Lemma result_fields : forall m p root l h,
  data_words m -> result_fits p -> word root -> word l -> word h ->
  returned_bytes (result_bytes m p root l h) p root (wide l h).
Proof.
  intros m p root l h W [P T] R L H. destruct (field_offsets p P) as (A & B & _).
  assert (D : (8 | p)) by (destruct P as (_ & _ & q & Q); exists (2 * q); lia).
  assert (U : data_words (result_words m p root l h)).
  { intros a. unfold result_words, write_wide, put.
    destruct (a =? offset p 24), (a =? offset p 16), (a =? p); first [assumption | apply W]. }
  unfold returned_bytes, result_bytes. split.
  - rewrite tag_outside by lia. rewrite (view_word _ _ D). unfold result_words.
    rewrite write_frame by lia. unfold put. rewrite Z.eqb_refl. split; [apply digits_bytes|].
    rewrite digits_length, spelled_digits. split; [reflexivity | symmetry; apply Z.mod_small; exact R].
  - split.
    + rewrite tag_outside by lia. pose proof (field_representation _ _ U P) as F.
      unfold result_words in *. rewrite read_written in F. exact F.
    + cbn [octets]. unfold put at 1. rewrite Z.eqb_refl. split; [constructor; [unfold byte_value; lia | constructor]|]. cbn [spelled length]. lia.
Qed.

(* Padding, the bytes after the bool, and other objects are unchanged. *)
Lemma result_frame : forall m p root l h a, result_fits p ->
  (a < p \/ p + 8 <= a) -> (a < p + 16 \/ p + 32 <= a) -> a <> p + 48 ->
  result_bytes m p root l h a = view m a.
Proof.
  intros m p root l h a [P _] N S T. destruct (field_offsets _ P) as (A & B & _).
  pose proof (Z.mod_pos_bound a 8 ltac:(lia)).
  unfold result_bytes, put at 1. rewrite (proj2 (Z.eqb_neq _ _) T).
  unfold view, result_words. rewrite write_frame by lia.
  unfold put. rewrite (proj2 (Z.eqb_neq (a - a mod 8) p) ltac:(lia)). reflexivity.
Qed.

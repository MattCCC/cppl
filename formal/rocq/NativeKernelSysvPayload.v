From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
  NativeWideMemory NativeWideFields NativeWideInputs NativeX86Copy NativeX86Empty
  NativeX86Result NativeX86Image NativeX86Epilogue NativeX86Stack NativeWideCaller NativeWideImage NativeWideFinish
  NativeX86Entry NativeX86Clone NativeWideFrame NativeWideInvocation.
Import ListNotations.
Local Open Scope Z_scope.

(* Padding is intentionally omitted. The successful sequence of stores
   determines all 25 bytes that carry the returned value. *)
Definition value_bytes (out : bank) p := (octets 8 out p,octets 16 out (p+16),octets 1 out (p+48)).

Theorem spelled_same_bytes : forall bs cs, Forall byte_value bs -> Forall byte_value cs ->
  length bs = length cs -> spelled bs = spelled cs -> bs = cs.
Proof.
  intros * B C Len Same. pose proof (digits_spelled _ B) as Left.
  rewrite Len,Same,(digits_spelled _ C) in Left. now symmetry.
Qed.

Theorem equal_signed128 : forall b c x,
  spells true (KI 128) b x -> spells true (KI 128) c x -> b = c.
Proof.
  intros * [B [L [_ X]]] [C [R [_ Y]]].
  apply spelled_same_bytes;try assumption;[lia|].
  pose proof (spelled_range _ B) as P. pose proof (spelled_range _ C) as Q.
  rewrite L in P. rewrite R in Q. unfold signed_value in X,Y.
  destruct (Z.ltb_spec (spelled b) (2^(128-1))), (Z.ltb_spec (spelled c) (2^(128-1)));lia.
Qed.

Theorem equal_unsigned64 : forall b c x,
  spells true (KU 64) b x -> spells true (KU 64) c x -> b = c.
Proof.
  intros * [B [L X]] [C [R Y]]. apply spelled_same_bytes;try assumption;lia.
Qed.

Theorem equal_boolean : forall b c x,
  spells true KBool b x -> spells true KBool c x -> b = c.
Proof.
  intros * [B [L [X _]]] [C [R [Y _]]]. apply spelled_same_bytes;try assumption;congruence.
Qed.

Theorem same_return_bytes : forall a p b q root x,
  returned_bytes a p root x -> returned_bytes b q root x -> value_bytes a p = value_bytes b q.
Proof.
  intros * [A [B C]] [X [Y Z]]. unfold value_bytes.
  now rewrite (equal_unsigned64 _ _ _ A X),(equal_signed128 _ _ _ B Y),(equal_boolean _ _ _ C Z).
Qed.

Theorem value_bytes_exact : forall a p b q root x,
  returned_bytes a p root x -> (value_bytes a p = value_bytes b q <-> returned_bytes b q root x).
Proof.
  intros * Hit. split.
  - intro Eq. unfold returned_bytes in *.
    pose proof (f_equal (@fst _ _) Eq) as Fields.
    change ((octets 8 a p,octets 16 a (p+16)) =
      (octets 8 b q,octets 16 b (q+16))) in Fields.
    pose proof (f_equal (@fst _ _) Fields) as Root.
    pose proof (f_equal (@snd _ _) Fields) as Payload.
    pose proof (f_equal (@snd _ _) Eq) as Tag.
    unfold value_bytes in Tag. cbv beta iota delta [fst snd] in Root,Payload,Tag.
    now rewrite <- Root,<- Payload,<- Tag.
  - exact (same_return_bytes _ _ _ _ _ _ Hit).
Qed.

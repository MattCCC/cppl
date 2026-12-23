(* A64 at 0x2b8 after the call to operator new. X0 is the allocation,
   X19 the indirect result, and the PAGE21/PAGOF12 pair addresses
   l_.str.6. Project the stores on two distinct writable objects.
   None in a byte slot is indeterminate, never a zero byte. *)
From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxRepresentation NativeKernelDiagnosticText
  NativeUnrArmDiagnostic.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition store_words : list Z :=
  [0x528e4de8;0x79006008;0x90000008;0x91000108;0xad400500;0xad000400;
   0x3dc00900;0x3d800800;0x3900c81f;0x52800088;0x39000268;0x52800648;
   0xa900a260;0xd2800708;0xf2f00008;0xf9000e68;0x3906467f;0x140000c6].

Definition literal : list Z :=
  [0x64;0x65;0x70;0x74;0x68;0x20;0x6c;0x69;0x6d;0x69;0x74;0x20;0x6c;0x65;0x61;0x76;
   0x65;0x73;0x20;0x6e;0x6f;0x20;0x72;0x6f;0x6f;0x6d;0x20;0x66;0x6f;0x72;0x20;0x61;
   0x20;0x63;0x68;0x65;0x63;0x6b;0x65;0x64;0x20;0x73;0x75;0x63;0x63;0x65;0x73;0x73;
   0x6f;0x72;0x00].

Inductive base := X0 | X19.
Record write := Store { dst : base; displacement : nat; data : list Z }.
Definition immediate w := Z.land (Z.shiftr w 5) 65535.
Definition byte_offset w scale := Z.to_nat (scale * Z.land (Z.shiftr w 10) 4095).
Definition movz8 w := Z.land w 0xffe0001f =? 0x52800008.
Definition at_offset w fixed := Z.land w 0xffc003ff =? fixed.

(* Decode the immediate operands. The vector load/store pairs transfer
   32 then 16 bytes. MOVK replaces the top 16 bits of the preceding
   unshifted MOVZ. The pair store puts X0 before X8. *)
Definition stores (code src : list Z) ptr :=
  match code with
  | [tail;half;page;add;pairin;pairout;vin;vout;nul;kind;tag;size;stp;lo;hi;cap;side;br] =>
    if forallb (fun w => (0 <=? w) && (w <? 2^32)) code &&
       movz8 tail && at_offset half 0x79000008 &&
       (page =? 0x90000008) && (add =? 0x91000108) &&
       (pairin =? 0xad400500) && (pairout =? 0xad000400) &&
       (vin =? 0x3dc00900) && (vout =? 0x3d800800) && (48 <=? Z.of_nat (length src)) &&
       at_offset nul 0x3900001f && movz8 kind && at_offset tag 0x39000268 &&
       movz8 size && (stp =? 0xa900a260) &&
       (Z.land lo 0xffe0001f =? 0xd2800008) && (Z.land hi 0xffe0001f =? 0xf2e00008) &&
       at_offset cap 0xf9000268 && at_offset side 0x3900027f &&
       (Z.land br 0xfc000000 =? 0x14000000)
    then Some
      ([Store X0 (byte_offset half 2) (digits 2 (immediate tail));
        Store X0 0 (firstn 32 src); Store X0 32 (firstn 16 (skipn 32 src));
        Store X0 (byte_offset nul 1) [0];
        Store X19 (byte_offset tag 1) (digits 1 (immediate kind));
        Store X19 8 (digits 8 ptr ++ digits 8 (immediate size));
        Store X19 (byte_offset cap 8) (digits 8 (immediate lo + 2^48 * immediate hi));
        Store X19 (byte_offset side 1) [0]],
       0x2fc + 4 * signed_value 26 (Z.land br 0x3ffffff))
    else None
  | _ => None
  end.

Definition buffer := list (option Z).
Definition span b := match b with X0 => 56%nat | X19 => 416%nat end.
Definition blank b : buffer := repeat None (span b).
Definition put (old : buffer) (off : nat) (bs : list Z) : buffer :=
  firstn off old ++ map Some bs ++ skipn (off + length bs) old.

Fixpoint replay (ws : list write) (heap result : buffer) : option (buffer * buffer) :=
  match ws with
  | [] => Some (heap,result)
  | Store b off bs :: more =>
    if Nat.leb (off + length bs) (span b) then
      match b with
      | X0 => replay more (put heap off bs) result
      | X19 => replay more heap (put result off bs)
      end
    else None
  end.

Definition readback ptr code src :=
  match stores code src ptr with
  | None => None
  | Some (ws,pc) =>
      match replay ws (blank X0) (blank X19) with
      | None => None
      | Some (text,obj) =>
          Some (pc,firstn 51 text,skipn 51 text,nth_error obj 0,
            firstn 8 (skipn 8 obj),firstn 8 (skipn 16 obj),firstn 8 (skipn 24 obj),
            nth_error obj 401)
      end
  end.

(* Independent ABI expectations for Rejection and the long string.
   Five unused allocation bytes stay indeterminate. *)
Theorem readback_exact : forall ptr,
  readback ptr store_words literal =
    Some (0x614,map Some (message_bytes diagnostic_text),repeat None 5,
      Some (Some 4),map Some (digits 8 ptr),map Some (digits 8 50),
      map Some (digits 8 (2^63 + 56)),Some (Some 0)).
Proof. intros. reflexivity. Qed.

Definition separated ptr out :=
  0 < ptr /\ 0 < out /\ out mod 16 = 0 /\ ptr + 56 <= 2^64 /\ out + 416 <= 2^64 /\
  (ptr + 56 <= out \/ out + 416 <= ptr).
Definition target (ptr out : Z) b := match b with X0 => ptr | X19 => out end.
Definition covers ptr out b a := target ptr out b <= a < target ptr out b + Z.of_nat (span b).

Lemma checked_range : forall ws h r h' r',
  replay ws h r = Some (h',r') ->
  forall w, In w ws -> (displacement w + length (data w) <= span (dst w))%nat.
Proof.
  induction ws as [|[b off bs] more IH]; intros * Run w Member;[contradiction|].
  cbn [replay] in Run. destruct (Nat.leb _ _) eqn:Bound;[|discriminate].
  destruct Member as [<-|Rest];[exact (proj1 (Nat.leb_le _ _) Bound)|].
  destruct b; eapply IH; eassumption.
Qed.

Theorem confined : forall ptr out code src ws pc h r, separated ptr out ->
  stores code src ptr = Some (ws,pc) -> replay ws (blank X0) (blank X19) = Some (h,r) ->
  spelled (digits 8 ptr) = ptr /\
  forall w i, In w ws -> (i < length (data w))%nat ->
    let a := target ptr out (dst w) + Z.of_nat (displacement w + i) in
    0 < a < 2^64 /\ covers ptr out (dst w) a /\
    forall other, other <> dst w -> ~ covers ptr out other a.
Proof.
  intros * (P & O & Align & Top & Limit & Apart) Code Run. split.
  - rewrite spelled_digits. apply Z.mod_small. change (0 <= ptr < 2^64). lia.
  - intros [b off bs] i Hit Index.
    pose proof (checked_range _ _ _ _ _ Run _ Hit) as Range.
    cbn [dst displacement data] in *. unfold covers.
    destruct b;cbn [span target] in *; split;[lia| |lia|];
      split;[lia| |lia|]; intros [|] Other;cbn [span target];try contradiction;lia.
Qed.

Example short_literal : forall ptr, readback ptr store_words (firstn 47 literal) = None.
Proof. reflexivity. Qed.
Example crosses_boundary : replay [Store X0 55 [0;0]] (blank X0) (blank X19) = None.
Proof. reflexivity. Qed.

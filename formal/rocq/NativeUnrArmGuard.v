(* AArch64 guard of cppl::kernel::check. Offsets in __TEXT,__text,
   Apple Clang 21, -O2 -DNDEBUG -std=c++23. Entry 0x1e8, guard
   0x21c, fallthrough 0x228, diagnostic 0x36c. Only the data load,
   Z flag and control transfer are observed. See the M7 proof notes
   for the capture, register and memory obligations. *)
From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxPlatform NativeCxxRepresentation NativeKernelEncoding
  NativeObligations NativeUnrLimits NativeUnrCheck.
Import ListNotations.
Local Open Scope Z_scope.

Definition guard_text : list Z :=
  [0x68;0x08;0x40;0xb9; 0x1f;0x05;0x00;0x31; 0x40;0x0a;0x00;0x54].

(* Only LDR W8,[X3,#imm], CMN W8,#imm (no shift) and B.EQ.
   The masks constrain all other fields, including both register
   numbers and operand width. Branch displacement is relative to
   the branch instruction, not the following instruction. *)
Definition parse_guard (code : list Z) :=
  match code with
  | [a;b;c;d;e;f;g;h;i;j;k;l] =>
      let load := spelled [a;b;c;d] in
      let compare := spelled [e;f;g;h] in
      let branch := spelled [i;j;k;l] in
      if forallb (fun z => (0 <=? z) && (z <? 256)) code &&
         (Z.land load 0xffc003ff =? 0xb9400068) &&
         (Z.land compare 0xffc003ff =? 0x3100011f) &&
         (Z.land branch 0xff00001f =? 0x54000000) then
        Some (4 * Z.land (Z.shiftr load 10) 4095,
              Z.land (Z.shiftr compare 10) 4095,
              4 * signed_value 19 (Z.land (Z.shiftr branch 5) 0x7ffff))
      else None
  | _ => None
  end.

Lemma decoded_guard : parse_guard guard_text = Some (8,1,328).
Proof. vm_compute. reflexivity. Qed.

(* Partial instruction semantics, with a faulting or absent byte
   reported as no step. A separate theorem must establish success.
   The PC is a section offset. X3 is a native address. *)
Definition execute_guard code (mem : Z -> option Z) x3 pc :=
  match parse_guard code with
  | None => None
  | Some (off,imm,delta) =>
      match bytes_at mem ((x3 + off) mod 2^64) 4 with
      | None => None
      | Some bs =>
          let w8 := spelled bs in
          let zero := (w8 + imm) mod 2^32 =? 0 in
          Some (bs,w8,if zero then pc + 8 + delta else pc + 12)
      end
  end.

Lemma zero_after_increment : forall n, 0 <= n < 2^32 ->
  ((n + 1) mod 2^32 =? 0) = (n =? 4294967295).
Proof.
  intros n Range. destruct (Z.eqb_spec n 4294967295) as [->|Less]; [reflexivity|].
  rewrite Z.mod_small by lia. apply Z.eqb_neq. lia.
Qed.

Theorem instruction_guard : forall c b p,
  low_byte_first c = true -> decode true b p = Some (limits c) ->
  exists bs (flag : bool),
    execute_guard guard_text (octet b) (address b + offset p) 0x21c =
      Some (bs,Z.of_nat (max_term_depth (limits c)),if flag then 0x36c else 0x228) /\
    guard c bs flag /\
    (forall i z, nth_error bs i = Some z ->
      octet b (address b + offset p + 8 + Z.of_nat i) = Some z).
Proof.
  intros c b p Low Input.
  destruct (decoded_limits _ _ _ _ Input) as [Live [_ [Load Branch]]].
  pose proof (member_bounds b p Live) as [_ Members].
  specialize (Members 8 4 ltac:(cbn;auto)).
  destruct Members as (_ & _ & _ & Pos & Max).
  pose proof (load_range _ _ _ _ _ _ Load) as Range.
  destruct (layout_guard c b p (Z.of_nat (max_term_depth (limits c)) =? 4294967295)
    ltac:(now rewrite Low) ltac:(now rewrite Low)) as (bs & Bytes & Match).
  exists bs,(Z.of_nat (max_term_depth (limits c)) =? 4294967295).
  split; [|exact (conj Match (proj2 (proj2 (bytes_exact _ _ _ _ Bytes))))].
  unfold execute_guard. rewrite decoded_guard.
  rewrite Z.mod_small by (unfold size_max,size_bits in Max; lia).
  rewrite Bytes. unfold load_word in Load. rewrite Bytes in Load.
  injection Load as Eq. change (spelled bs = Z.of_nat (max_term_depth (limits c))) in Eq. rewrite Eq.
  rewrite zero_after_increment by exact Range. reflexivity.
Qed.

Theorem fallthrough : forall c b p bs w,
  low_byte_first c = true -> decode true b p = Some (limits c) ->
  execute_guard guard_text (octet b) (address b + offset p) 0x21c = Some (bs,w,0x228) ->
  guard c bs false /\ Z.of_nat (S (max_term_depth (limits c))) < 2 ^ 32.
Proof.
  intros * Little Read Run.
  destruct (instruction_guard _ _ _ Little Read) as (data & [|] & Exec & Match & _);
    rewrite Exec in Run; [discriminate|].
  injection Run as <- <-. split;[exact Match|]. pose proof (successor_room _ _ Match). lia.
Qed.

Example wrong_base_rejected :
  parse_guard [0x48;0x08;0x40;0xb9; 0x1f;0x05;0;0x31; 0x40;0x0a;0;0x54] = None.
Proof. reflexivity. Qed.
Example wrong_condition_rejected :
  parse_guard [0x68;0x08;0x40;0xb9; 0x1f;0x05;0;0x31; 0x41;0x0a;0;0x54] = None.
Proof. reflexivity. Qed.

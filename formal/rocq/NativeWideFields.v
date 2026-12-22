(* The initial machine state here comes from byte-addressed memory. A
   returned boolean selects the successor PC and the updated C++ value
   spells exactly the bytes left at the destination, on either edge. *)
From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxMachine
  NativeCxxLogic NativeCxxRepresentation NativeKernelObjects NativeKernelEncoding
  NativeKernelCertificate NativeKernelLinearState NativeWideSource
  NativeX86Wide NativeX86Linear NativeWideCorrespondence NativeWideMemory.
Import ListNotations.
Local Open Scope Z_scope.

Lemma unpack_octets : forall b n a, byte_memory b ->
  octets n (view (pack b)) a = octets n b a.
Proof.
  intros b n. induction n; intros a B; [reflexivity|].
  cbn [octets]. rewrite original_byte, IHn by assumption. reflexivity.
Qed.

Lemma field_value : forall b p x, byte_memory b -> field_fits p ->
  spells true (KI 128) (octets 16 b (p + 16)) x -> read_wide (pack b) p = x.
Proof.
  intros b p x B P X.
  pose proof (field_representation _ _ (pack_words b B) P) as H.
  rewrite unpack_octets in H by assumption.
  destruct H as [_ [_ [_ R]]], X as [_ [_ [_ V]]]. exact (eq_trans R (eq_sym V)).
Qed.

Definition byte_execution code pc b r carry overflow p q ok fail refuse M n loc y
    (after : Z -> heap) :=
  exists t z, execute code pc (Cpu r (pack b) carry overflow) =
      Some (t, offset pc (if negb (ofl t) then ok else fail)) /\
    spells true (KI 128) (octets 16 b (q + 16)) y /\
    spells true (KI 128) (octets 16 (view (mem t)) (p + 16)) z /\
    (forall a, a < p + 16 \/ p + 32 <= a -> view (mem t) a = b a) /\
    wp (run_subtract refuse loc y)
      (fun final ret => final = State (after z) (S (S n)) /\ ret = RVal (VBool (negb (ofl t))))
      (fun _ _ => False) (State M n).

Lemma bytes_agree : forall code pc b r c o p q ok fail refuse M n loc y after,
  byte_memory b -> field_fits p -> field_fits q ->
  spells true (KI 128) (octets 16 b (q + 16)) y ->
  agrees code pc (Cpu r (pack b) c o) p q ok fail refuse M n loc after ->
  byte_execution code pc b r c o p q ok fail refuse M n loc y after.
Proof.
  intros code pc b r c o p q ok fail refuse M n loc y after B P Q Y (t & X & W & F & H).
  exists t, (read_wide (mem t) p). split; [exact X|]. split; [exact Y|].
  split; [apply field_representation; assumption|]. split.
  - exact (field_frame _ _ _ B P F).
  - cbn [mem] in H. rewrite (field_value _ _ _ B Q Y) in H. exact H.
Qed.

Theorem coefficient_bytes : forall pc b r c o refuse M n a g rows k i v x y,
  byte_memory b -> field_fits (r 0) -> field_fits (r 15) ->
  spells true (KI 128) (octets 16 b (r 0 + 16)) x ->
  spells true (KI 128) (octets 16 b (r 15 + 16)) y ->
  below n M -> lookup a M = Some (Cell g (enc_expression rows k)) ->
  nth_error rows i = Some (v, x) ->
  byte_execution coefficient_code pc b r c o (r 0) (r 15) 0x1e 0x145 refuse M n
    (member (Place a (Some g) [PField F_terms; PRow i]) s_second) y
    (fun z => update a (Cell g (enc_expression (set_coefficient i z rows) k)) M).
Proof.
  intros pc b r c o refuse M n a g rows k i v x y B P Q X Y L A N.
  apply bytes_agree; try assumption.
  apply (coefficient_agrees pc (Cpu r (pack b) c o) refuse M n a g rows k i v);
    [exact (pack_words _ B) | exact L | exact A |].
  cbn [regs mem]. rewrite (field_value _ _ _ B P X). exact N.
Qed.

Theorem constant_bytes : forall pc b r c o refuse M n a g rows x y,
  byte_memory b -> field_fits (r 4) -> field_fits (r 14) ->
  spells true (KI 128) (octets 16 b (r 4 + 16)) x ->
  spells true (KI 128) (octets 16 b (r 14 + 16)) y ->
  below n M -> lookup a M = Some (Cell g (enc_expression rows x)) ->
  byte_execution constant_code pc b r c o (r 4) (r 14) 0xb0 0x22 refuse M n
    (member (at_cell a) F_constant) y
    (fun z => update a (Cell g (enc_expression rows z)) M).
Proof.
  intros pc b r c o refuse M n a g rows x y B P Q X Y L A.
  apply bytes_agree; try assumption.
  apply (constant_agrees pc (Cpu r (pack b) c o) refuse M n a g rows);
    [exact (pack_words _ B) | exact L |].
  cbn [regs mem]. rewrite (field_value _ _ _ B P X). exact A.
Qed.

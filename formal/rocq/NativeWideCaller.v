(* The empty-table path, from the lhs.constant copy and rhs.terms test
   through the overflow branch, against the entire captured Builder method.
   The machine trace ends at the branch. Storage failure in the method is
   still possible outside the trace (copy, error construction or return). *)
From Stdlib Require Import List String ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxMachine
  NativeCxxLogic NativeCxxRepresentation NativeKernelProgram NativeKernelObjects
  NativeKernelLogic NativeKernelLinearState NativeWideSource NativeWideEmpty
  NativeX86Wide NativeX86Linear NativeWideMemory NativeWideFields
  NativeX86Copy NativeX86Empty.
Import ListNotations.
Local Open Scope Z_scope.

Definition constant_at (b : bank) p := signed_value 128 (spelled (octets 16 b (p + 16))).

Lemma constant_spells : forall b p, byte_memory b ->
  spells true (KI 128) (octets 16 b (p + 16)) (constant_at b p).
Proof.
  intros b p B. split; [apply octets_byte, B|].
  rewrite octets_length. split; [reflexivity|]. split; [lia | reflexivity].
Qed.

Definition builder_call refuse a b := kernel refuse builder_subtract [a; b].

Theorem empty_builder : forall pc bytes r c o refuse M n a b rows,
  byte_memory bytes -> field_fits (r 4) -> field_fits (r 14) -> field_fits (r 15) ->
  separated (r 4) (r 14) -> pack bytes (r 14) = 0 ->
  below n M ->
  gives M a (enc_expression rows (constant_at bytes (r 15))) ->
  gives M b (enc_expression [] (constant_at bytes (r 14))) ->
  exists u t z,
    empty_trace pc (Cpu r (pack bytes) c o) u t /\
    spells true (KI 128) (octets 16 (view (mem t)) (r 4 + 16)) z /\
    (forall addr, addr < r 4 + 16 \/ r 4 + 32 <= addr -> view (mem t) addr = bytes addr) /\
    pure (builder_call refuse a b) M n (empty_result rows z (negb (ofl t))) only_allocation.
Proof.
  intros pc bytes r c o refuse M n a b rows B S R L A E V X Y.
  destruct (empty_execution pc (Cpu r (pack bytes) c o) (pack_words _ B) S R A E)
    as (u & t & T & O & H & W & F).
  exists u, t, (read_wide (mem t) (r 4)).
  split; [exact T|]. split; [apply field_representation; assumption|].
  split; [exact (field_frame _ _ _ B S F)|].
  pose proof (constant_spells bytes _ B : spells true (KI 128) _ (constant_at bytes (r 15))) as XL.
  pose proof (constant_spells bytes _ B : spells true (KI 128) _ (constant_at bytes (r 14))) as YR.
  cbn [regs mem] in H, O. rewrite H, O, (field_value _ _ _ B L XL), (field_value _ _ _ B R YR).
  apply subtract_empty; [exact V | exact X | exact Y | eapply spells_in_kind; exact XL | eapply spells_in_kind; exact YR].
Qed.

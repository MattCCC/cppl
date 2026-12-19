(* Read the next instructions from their measured object offsets. On
   success the table root, signed payload and tag occupy the caller's
   output bytes. On overflow execution stops at the error handler. *)
From Stdlib Require Import List ZArith Bool.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxMachine
  NativeCxxLogic NativeCxxRepresentation NativeKernelLinearState
  NativeWideEmpty NativeX86Wide NativeWideMemory NativeX86Copy NativeWideCaller
  NativeX86Result NativeX86Registers NativeWideReturn NativeX86Image.
Import ListNotations.
Local Open Scope Z_scope.

Definition observed s p root z (ok : bool) :=
  if ok then
    exists out, after_copy s = Some (ResultStored 407 out) /\
      returned_bytes out p root z /\
      (forall a, untouched_result p a ->
        a < regs s 4 + 16 \/ regs s 4 + 32 <= a -> out a = view (mem s) a)
  else
    exists t, after_copy s = Some (OverflowEdge 246 t) /\
      spells true (KI 128) (octets 16 (view (mem t)) (regs s 4 + 16)) z.

Theorem builder_image : forall bytes r c o refuse M n a b rows,
  byte_memory bytes -> field_fits (r 4) -> field_fits (r 14) -> field_fits (r 15) ->
  result_fits (r 3) -> separated (r 4) (r 14) -> pack bytes (r 14) = 0 ->
  below n M ->
  gives M a (enc_expression rows (constant_at bytes (r 15))) ->
  gives M b (enc_expression [] (constant_at bytes (r 14))) ->
  let d := constant_at bytes (r 15) - constant_at bytes (r 14) in
  let z := convert (KI 128) d in let ok := in_kind (KI 128) d in
  observed (Cpu r (pack bytes) c o) (r 3) (pack bytes (r 4)) z ok /\
  pure (builder_call refuse a b) M n (empty_result rows z ok) only_allocation.
Proof.
  intros bytes r c o refuse M n a b rows B S R L T A E V X Y d z ok.
  destruct (builder_result 44 bytes r c o refuse M n a b rows B S R L T A E V X Y)
    as (u & t & v & Tr & F & K & Outcome).
  pose proof (follow_empty _ _ _ Tr) as Run. fold d in Outcome.
  destruct (ofl t); cbn [negb] in K.
  - destruct Outcome as [O Z]. unfold ok, z. rewrite O, <- Z. split; [|exact K].
    exists t. exact (conj Run F).
  - destruct Outcome as [Z (out & Stores & Fields & Frame)].
    change (offset 44 0x158) with 388 in Stores. rewrite Stores in Run.
    assert (O : in_kind (KI 128) d = true).
    { pose proof (spells_in_kind _ _ _ _ F) as G. now rewrite Z in G. }
    unfold ok, z. rewrite O, (convert_in_kind _ _ O), <- Z.
    split; [|exact K]. exists out. exact (conj Run (conj Fields Frame)).
Qed.

(* The result stores and the scratch copy must leave all saved stack
   words and the return address alone. Relate the epilogue's actual reads
   to bytes at the start of the post-clone trace. *)
From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeWideSubtract NativeX86Wide NativeX86Linear
  NativeWideMemory NativeX86Result NativeX86Registers NativeX86Image NativeX86Epilogue.
Local Open Scope Z_scope.

Definition frame_room stack result :=
  0 <= stack /\ stack + 144 <= radix /\
  (result + 64 <= stack \/ stack + 144 <= result).

Definition kept (bytes out : bank) stack result :=
  forall a, untouched_result result a ->
    a < stack + 16 \/ stack + 32 <= a -> out a = view (pack bytes) a.

Lemma unchanged_octets : forall n a bytes out, (forall i, a <= i < a + Z.of_nat n -> out i = bytes i) ->
  octets n out a = octets n bytes a.
Proof.
  induction n; intros a bytes out H; [reflexivity|].
  cbn [octets]. rewrite H by lia. f_equal. apply IHn. intros. apply H. lia.
Qed.

Lemma saved_word : forall bytes out stack result,
  byte_memory bytes -> frame_room stack result -> kept bytes out stack result ->
  forall d, 96 <= d <= 136 ->
  pack out (offset stack d) = pack bytes (offset stack d).
Proof.
  intros bytes out stack result B (P & T & R) U d D.
  unfold pack, offset. rewrite Z.mod_small by lia. f_equal.
  apply unchanged_octets. intros i I. rewrite U.
  - apply original_byte. assumption.
  - unfold untouched_result. lia.
  - lia.
Qed.

(* Same four decoded moves as run_stores. Its final immediate store
   changes only memory. *)
Definition registers_after_store pc s :=
  match fetch_code pc code_ranges with
  | Some code =>
      match decode_stores code with
      | Some (ops, _) => Some (regs (fold_left step ops s))
      | None => None
      end
  | None => None
  end.

Lemma live_stack : forall s t, result_ready s t ->
  exists r, registers_after_store 388 t = Some r /\ r 3 = regs s 3 /\ r 4 = regs s 4.
Proof.
  intros s t (B & S & _). destruct code_targets as (_ & _ & _ & _ & C).
  unfold registers_after_store. rewrite C, result_decode. eexists.
  split; [reflexivity|]. split; [exact B | exact S].
Qed.

Definition returned tls bytes out stack result r :=
  if tls 40 =? pack bytes (offset stack 96) then
    exists final,
      run_epilogue 407 tls out r = Some (Back (pack bytes (offset stack 136)) final) /\
      resumed (pack bytes) stack result final
  else run_epilogue 407 tls out r = Some (GuardFailure 596).

Theorem saved_return : forall tls bytes out stack result r,
  byte_memory bytes -> frame_room stack result -> kept bytes out stack result ->
  r 3 = result -> r 4 = stack -> returned tls bytes out stack result r.
Proof.
  intros tls bytes out stack result r B F K R S.
  pose proof (checked_return tls out r) as T.
  pose proof (saved_word _ _ _ _ B F K) as U.
  cbv zeta in T. rewrite S, R in T. unfold resumed in T.
  rewrite !U in T by lia. exact T.
Qed.

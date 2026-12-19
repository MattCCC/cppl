(* The successful machine path constructs the returned expected object.
   The overflow path still stops at the error handler's first instruction. *)
From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxMachine
  NativeCxxLogic NativeCxxRepresentation NativeKernelLinearState
  NativeWideEmpty NativeX86Wide NativeX86Linear NativeWideMemory NativeWideFields
  NativeX86Copy NativeX86Empty NativeWideCaller NativeX86Result NativeX86Registers.
Import ListNotations.
Local Open Scope Z_scope.

Definition published_result pc s t z :=
  exists out, run_stores result_code pc t = Some (out, offset pc 19) /\
    returned_bytes out (regs s 3) (mem s (regs s 4)) z /\
    (forall a, untouched_result (regs s 3) a ->
      a < regs s 4 + 16 \/ regs s 4 + 32 <= a -> out a = view (mem s) a).

Lemma publish_constant : forall pc s t,
  result_ready s t -> data_words (mem t) ->
  field_fits (regs s 4) -> result_fits (regs s 3) ->
  (forall a, a <> offset (regs s 4) 16 -> a <> offset (regs s 4) 24 -> mem t a = mem s a) ->
  published_result pc s t (read_wide (mem t) (regs s 4)).
Proof.
  intros pc s t R W P T F.
  destruct (successful_stores pc s t R W P T) as (out & X & O & U).
  destruct (field_offsets _ P) as (L & H & _).
  exists out. split; [exact X|]. split.
  - rewrite F in O by lia. exact O.
  - intros a A B. rewrite U by assumption. unfold view.
    pose proof (Z.mod_pos_bound a 8 ltac:(lia)). rewrite F by lia. reflexivity.
Qed.

(* The branch target on success is exactly where the result stores begin. *)
Theorem loop_result : forall pc s,
  data_words (mem s) -> field_fits (regs s 4) -> result_fits (regs s 3) ->
  let d := read_wide (mem s) (regs s 4) - read_wide (mem s) (regs s 14) in
  exists t, execute constant_code pc s =
    Some (t, offset pc (if negb (ofl t) then 0xb0 else 0x22)) /\
    read_wide (mem t) (regs s 4) = convert (KI 128) d /\
    (if ofl t then in_kind (KI 128) d = false else
       in_kind (KI 128) d = true /\ published_result (offset pc 0xb0) s t d).
Proof.
  intros pc s W P T d.
  destruct (constant_execution pc s W) as (t & X & O & H & D & F).
  pose proof (publish_constant (offset pc 0xb0) s t (loop_exit_registers _ _ _ _ X) D P T F) as J.
  fold d in X, O, H. exists t. rewrite O. split; [exact X|]. split; [exact H|].
  destruct (ofl t); cbn [negb] in O; [symmetry; exact O|].
  split; [symmetry; exact O|]. rewrite H, (convert_in_kind _ _ (eq_sym O)) in J. exact J.
Qed.

Theorem builder_result : forall pc bytes r c o refuse M n a b rows,
  byte_memory bytes -> field_fits (r 4) -> field_fits (r 14) -> field_fits (r 15) ->
  result_fits (r 3) -> separated (r 4) (r 14) -> pack bytes (r 14) = 0 ->
  below n M ->
  gives M a (enc_expression rows (constant_at bytes (r 15))) ->
  gives M b (enc_expression [] (constant_at bytes (r 14))) ->
  let s := Cpu r (pack bytes) c o in
  let d := constant_at bytes (r 15) - constant_at bytes (r 14) in
  exists u t z, empty_trace pc s u t /\
    spells true (KI 128) (octets 16 (view (mem t)) (r 4 + 16)) z /\
    pure (builder_call refuse a b) M n (empty_result rows z (negb (ofl t))) only_allocation /\
    (if ofl t then in_kind (KI 128) d = false /\ z = convert (KI 128) d else
       z = d /\ published_result (offset pc 0x158) s t z).
Proof.
  intros pc bytes r c o refuse M n a b rows B S R L T A E V X Y s d.
  destruct (empty_execution pc s (pack_words _ B) S R A E) as (u & t & U & O & H & W & F).
  pose proof (publish_constant (offset pc 0x158) _ _ (empty_registers _ _ _ _ U) W S T F) as J.
  pose proof (constant_spells bytes (r 15) B) as XL.
  pose proof (constant_spells bytes (r 14) B) as YR.
  cbn [s regs mem] in H, O, J.
  rewrite (field_value _ _ _ B L XL), (field_value _ _ _ B R YR) in H, O. fold d in H, O.
  exists u, t, (read_wide (mem t) (r 4)).
  split; [exact U|]. split; [apply field_representation; assumption|]. split.
  - rewrite H, O. apply subtract_empty; [exact V | exact X | exact Y | eapply spells_in_kind; exact XL | eapply spells_in_kind; exact YR].
  - destruct (ofl t); cbn [negb] in O.
    + split; [symmetry; exact O | exact H].
    + split; [rewrite H; exact (convert_in_kind _ _ (eq_sym O)) | exact J].
Qed.

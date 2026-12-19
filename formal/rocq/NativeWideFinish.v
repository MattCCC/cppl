(* The normal return and a canary mismatch have distinct machine
   outcomes. The interpreted method still classifies storage exceptions. *)
From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxMachine
  NativeCxxLogic NativeCxxRepresentation NativeKernelLinearState
  NativeWideSubtract NativeWideEmpty NativeX86Wide NativeX86Linear NativeWideMemory
  NativeX86Copy NativeX86Empty NativeX86Result NativeX86Registers NativeX86Image
  NativeWideCaller NativeWideImage NativeWideInputs NativeX86Stack.
Import ListNotations.
Local Open Scope Z_scope.

Definition exit_path bytes r c o root z (ok : bool) :=
  let s := Cpu r (pack bytes) c o in
  if ok then
    exists u t out saved,
      empty_trace 44 s u t /\ ofl t = false /\
      after_copy s = Some (ResultStored 407 out) /\
      returned_bytes out (r 3) root z /\
      registers_after_store 388 t = Some saved /\
      forall tls, returned tls bytes out (r 4) (r 3) saved
  else observed s (r 3) root z false.

Theorem exit_of_image : forall bytes r c o root z ok,
  byte_memory bytes -> field_fits (r 4) -> field_fits (r 14) ->
  separated (r 4) (r 14) -> pack bytes (r 14) = 0 ->
  frame_room (r 4) (r 3) ->
  observed (Cpu r (pack bytes) c o) (r 3) root z ok ->
  exit_path bytes r c o root z ok.
Proof.
  intros bytes r c o root z [|] B S R A E F H; [|exact H].
  destruct H as (out & Run & Fields & Keep).
  destruct (empty_execution 44 (Cpu r (pack bytes) c o) (pack_words _ B) S R A E)
    as (u & t & T & _).
  assert (O : ofl t = false).
  { rewrite (follow_empty _ _ _ T) in Run. destruct (ofl t); [discriminate | reflexivity]. }
  destruct (live_stack _ _ (empty_registers _ _ _ _ T)) as (saved & Live & B3 & S4).
  exists u, t, out, saved. split; [exact T|]. split; [exact O|]. split; [exact Run|].
  split; [exact Fields|]. split; [exact Live|].
  intros tls. exact (saved_return _ _ _ _ _ _ B F Keep B3 S4).
Qed.

(* No allocated rows, caller configuration or operand-dependent layout is
   needed to construct a representative of every constant pair. *)
Theorem constant_exit : forall x y r c o refuse,
  in_kind (KI 128) x = true -> in_kind (KI 128) y = true ->
  let z := convert (KI 128) (x - y) in let ok := in_kind (KI 128) (x - y) in
  exists b, byte_memory b /\
    pack b 256 = 0 /\ pack b 512 = 0 /\ pack b 768 = 0 /\
    constant_at b 512 = x /\ constant_at b 768 = y /\
    exit_path b (registers r) c o 0 z ok /\
    pure (builder_call refuse (RVal (enc_expression [] x)) (RVal (enc_expression [] y)))
      [] 0 (empty_result [] z ok) only_allocation.
Proof.
  intros x y r c o refuse X Y z ok.
  destruct (all_constant_pairs x y r c o refuse X Y)
    as (b & B & Zs & Zl & Zr & L & R & O & K).
  exists b. split; [exact B|]. split; [exact Zs|]. split; [exact Zl|]. split; [exact Zr|].
  split; [exact L|]. split; [exact R|]. split; [|exact K].
  apply exit_of_image; [exact B | | | | exact Zr | | exact O].
  - change (field_fits 256). unfold field_fits, radix. repeat split; [lia | lia | exists 16; reflexivity].
  - change (field_fits 768). unfold field_fits, radix. repeat split; [lia | lia | exists 48; reflexivity].
  - change (separated 256 768). left. lia.
  - change (frame_room 256 1024). unfold frame_room, radix. lia.
Qed.

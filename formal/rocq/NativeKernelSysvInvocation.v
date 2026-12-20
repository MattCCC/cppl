From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeKernelLinearState NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
  NativeWideMemory NativeWideFields NativeWideInputs NativeX86Copy NativeX86Empty
  NativeX86Result NativeX86Image NativeX86Epilogue NativeX86Stack NativeWideCaller NativeWideImage NativeWideFinish
  NativeX86Entry NativeX86Clone NativeWideFrame NativeWideInvocation.
From CppL Require Import NativeKernelSysvFrames NativeKernelSysvSave NativeKernelSysvCall NativeKernelSysvBack.
From CppL Require Import NativeKernelSysvInputs.
From CppL Require Import NativeKernelSysvExit.
Import ListNotations.
Local Open Scope Z_scope.

(* Both paths start with the actual prologue and the relocated
   clone call. The overflow observation stops at the error edge. *)
Definition invocation_at s x y dst tls m r z (ok : bool) :=
  exists t copied,
    call_trace_at s x y dst tls m r t copied /\
    let cpu := Cpu t (pack (view copied)) false false in
    if ok then
      exists u v out saved final,
        empty_trace 44 cpu u v /\ ofl v = false /\
        after_copy cpu = Some (ResultStored 407 out) /\
        returned_bytes out dst 0 z /\
        registers_after_store 388 v = Some saved /\
        run_epilogue 407 tls out saved = Some (Back (m (frame_location s 136)) final) /\
        preserved_registers s dst r final
    else
      exists v, after_copy cpu = Some (OverflowEdge 246 v) /\
        NativeCxxRepresentation.spells true (KI 128) (octets 16 (view (mem v)) (s+16)) z.

Theorem placed_invocation : forall s x y dst tls m r refuse,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  m x = 0 -> m y = 0 ->
  let d := read_wide m x - read_wide m y in
  let z := convert (KI 128) d in let ok := in_kind (KI 128) d in
  invocation_at s x y dst tls m r z ok /\
  pure (local_call refuse (read_wide m x) (read_wide m y)) [] 0
    (empty_result [] z ok) only_allocation.
Proof.
  intros * Placed M R G L H d z ok.
  destruct (empty_clone_at s x y dst tls m r (placement_stack _ _ _ _ Placed)
    (placement_left_away _ _ _ _ Placed) L) as (t & X & T).
  destruct (ready_exit_at s x y dst m r (tls 40) t false false refuse Placed M R G H T) as [E K].
  split;[|exact K]. exists t,(saved_empty s x y dst m r (tls 40)). split;[exact X|].
  destruct T as (B & S & _). fold d z ok in E. destruct ok.
  - destruct E as (u & v & out & saved & U & O & P & F & A & J).
    rewrite S,B in J. destruct (returned_at s x y dst tls m r out saved Placed M R G (J tls))
      as (final & Y & Z).
    rewrite B in F. exists u,v,out,saved,final. exact (conj U (conj O (conj P (conj F (conj A (conj Y Z)))))).
  - destruct E as (v & P & F). cbn [regs] in F. rewrite S in F. exists v. exact (conj P F).
Qed.

Theorem reference_placement : placed_arguments 256 512 768 1024.
Proof.
  constructor;unfold room_for_frames,result_fits,field_fits,outside_frames,radix;
    repeat split;first [lia|apply Z.mod_divide;[lia|reflexivity]].
Qed.

Theorem invocation_specializes : forall tls m r z ok,
  invocation_at 256 512 768 1024 tls m r z ok <-> invocation tls m r z ok.
Proof. intros. reflexivity. Qed.

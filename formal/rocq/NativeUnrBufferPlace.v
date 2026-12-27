(* The caller's representation is unchanged by allocator replies made
   on the concrete FrameBuffer run. *)
From Stdlib Require Import List ZArith Bool Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxRepresentation NativeKernelEncoding NativeKernelRepresentation NativeKernelArgumentImage
  NativeKernelArgumentOwners NativeKernelPublicStack KernelEntry NativeSourceOctets NativeObligations
  NativeKernelLent NativeKernelLentPlaces NativeKernelLentDefine NativeUnrTarget
  NativeUnrHost NativeUnrLent NativeUnrEveryPlatform NativeUnrScope NativeUnrAnswering
  NativeUnrBufferExecution NativeUnrBufferClosed.
From CppL Require NativeUnrBufferEndpoint NativeKernelLentCalls NativeUnrKernelMembers.
Import ListNotations.
Module B := NativeUnrBufferEndpoint.

Theorem buffer_define_in_place : forall x g f owners,
  lendable x g f -> is_loan x g f ->
  native (host x) (host_low_byte_first x) kernel_underlying (context_before x :: owners) ->
  of_the_context x (definition_argument x) \/ exposes (memory (store_before x)) owners (definition_argument x) (given_definition x) ->
  NativeUnrKernelMembers.fit (host x) ->
  made_plainly B.point B.stepP B.exitP B.initial NativeUnrKernelMembers.fit (context_before x) ->
  forall sigma, exists pi,
  let i := Define (loan x g f) in let s := Calling B.point i sigma pi in
  start B.host source_octets define_point s /\ completes B.host (answered i pi) s /\
  forall es t o, NativeUnrTarget.path B.host s es t -> observe_exit B.host t = Some o ->
  let E := NativeUnrPlatforms.replying (host x) pi in
  exists out,
    NativeKernelLentCalls.settled kernel_beyond (store_before x) (reached_by x g) f
      (under f (context_before x)) (host_depth x) (Some o) = Some out /\
    extends_in_place kernel_beyond (on_host x E) g f (Some out) /\
    match out with Raised _ e => caused E es e | _ => True end.
Proof.
  intros x g f owners Hx L N Given Fit Made sigma.
  destruct (buffer_starts (Define (loan x g f)) sigma (loan_owed x g f owners Hx L N Given) Fit Made)
    as [pi Begin]. exists pi. cbv zeta.
  destruct (proj2 (proj1 buffer_refined define_point (or_intror eq_refl)) _ Begin)
    as (j & Args & _ & _ & Done).
  change (Some (answered (Define (loan x g f)) pi) = Some j) in Args. injection Args as <-.
  split; [exact Begin|]. split; [exact Done|].
  exact (definition_return B.host (on_host x (NativeUnrPlatforms.replying (host x) pi)) g f _ Hx Done).
Qed.

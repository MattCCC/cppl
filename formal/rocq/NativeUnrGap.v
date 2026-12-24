(* A call of check that was given a goal or an evidence with a gap: what its
   exit owes, however a host came to it. The store of the caller is back, and
   the result is a Rejection or the exception was paid for on the way. That is
   what NativeUnrTarget.post asks of the call (`gap_facts_sound`). *)
From Stdlib Require Import List Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeKernelObjects NativeKernelEncoding
  KernelEntry NativeObligations NativeKernelSoundness NativeKernelCallerLifetime NativeKernelOpenObjects NativeKernelOpenCaller NativeUnrTarget.
Import ListNotations.
Local Open Scope nat_scope.

Definition gap_facts c (es : list event) (o : outcome state rv) :=
  match o with
  | Returned t r => (memory t = memory (open_before c) /\ next (open_before c) <= next t) /\
      exists v, r = RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) false v)
  | Raised t e => (memory t = memory (open_before c) /\ next (open_before c) <= next t) /\ caused (open_machine c) es e
  | Undefined | Terminated => False
  end.

Lemma gap_facts_refuse : forall c es o, gap_facts c es o ->
  refuses_gap c (Some o) /\ match o with Raised _ x => caused (open_machine c) es x | _ => True end.
Proof.
  intros c es [t r|t x| |] Facts; try contradiction; destruct Facts as [[Mem _] Facts].
  - split; [exact (conj Facts Mem) | exact I].
  - split; [|exact Facts]. destruct Facts as (op & part & ds & _ & Failed).
    exact (conj Mem (conj (serve_kind _ _ _ _ _ Failed) (serve_failure _ _ _ _ _ Failed))).
Qed.

Theorem gap_facts_sound : forall c im es o, represented (CheckGap c im) -> gap_facts c es o -> post (CheckGap c im) es o.
Proof.
  intros c im es o (Image & _) Facts. destruct (gap_facts_refuse c es o Facts) as [Refused Cause].
  split; [exact Cause|]. split; [exact Refused|].
  destruct o as [t r|t x| |]; try contradiction; destruct Facts as [[Mem Time] _];
    pose proof (same_store _ _ (proj1 (open_caller_live _ _ _ Image)) Mem Time) as Progress;
    exact (conj (open_caller_later _ _ _ _ Image Mem Time) (conj Progress (fun p => expired_later _ _ p Progress))).
Qed.

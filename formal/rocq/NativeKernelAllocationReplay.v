(* Rerun the public entry point on the original arguments, including
   aliases. Changing the allocator cannot turn a rejection into a
   publication. The scheduled run either returns the very same result
   and state, or unwinds with a storage failure and the caller intact. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxRepresentation
  NativeKernelProgram NativeKernelEncoding NativeKernelTrees NativeKernelInterface
  NativeKernelChecker NativeKernelDepth NativeKernelRepresentation KernelEntry NativeObligations
  NativeKernelSoundness NativeKernelFrameBufferHistory NativeKernelAllocationAgreement
  NativeKernelAcceptance NativeKernelCheckRefinement.
Import ListNotations.
Local Open Scope nat_scope.

Local Opaque kernel.

Definition scheduled_call c f :=
  Call (scheduled (machine c) f) (low_byte_first c) (depth c) (before c)
    (definitions c) (revision c) (model_context c) (goal c) (evidence c) (limits c)
    (context_argument c) (goal_argument c) (evidence_argument c) (limits_argument c).

Lemma scheduled_objects : forall c f v, lies c v -> lies (scheduled_call c f) v.
Proof.
  intros c f v [Bytes [bs [Disjoint Placed]]].
  split; [exact Bytes|]. exists bs. split; [exact Disjoint|].
  clear Disjoint. cbn [scheduled_call machine]. induction Placed as [|d b ds bs Room Rows IH]; [constructor|].
  constructor; [destruct d; exact Room | apply IH].
Qed.

Theorem scheduled_callable : forall c f, callable c -> callable (scheduled_call c f).
Proof.
  intros c f (B & C & A & G & P & L & R1 & R2 & R3 & R4).
  split; [exact B|]. split; [exact C|]. split; [exact A|]. split; [exact G|].
  split; [exact P|]. split; [exact L|].
  split; [exact (scheduled_objects c f _ R1)|]. split; [exact (scheduled_objects c f _ R2)|].
  split; [exact (scheduled_objects c f _ R3) | exact (scheduled_objects c f _ R4)].
Qed.

Definition entry_on c f :=
  kernel (scheduled (machine c) f) entry_point
    [context_argument c; goal_argument c; evidence_argument c; limits_argument c].

Definition replay_entry c after r f :=
  wp (entry_on c f)
    (fun t a => t = after /\ a = r /\ caller_intact c t)
    (fun t x => caller_intact c t /\ only_allocation x /\ failure_of (scheduled (machine c) f) x)
    (before c).

Theorem replay_public : forall c after r f,
  callable c -> run c = Some (Returned after r) -> replay_entry c after r f.
Proof.
  intros c after r f Call Run.
  pose proof (check_decides type_of_ok describe_kind_holds check_under_holds) as Check.
  destruct (run_ends Check _ (scheduled_callable c f Call)) as [o [Stop H]].
  change (ends (entry_on c f) (before c) o) in Stop.
  exists o. split; [exact Stop|]. destruct o as [t a|t x| |]; try contradiction.
  - destruct H as [Mem _].
    assert (Original : ends (kernel (machine c) entry_point
      [context_argument c; goal_argument c; evidence_argument c; limits_argument c])
      (before c) (Returned after r)).
    { exists (depth c). intros d Le. exact (kernel_deeper _ _ _ _ _ d _ Le Run). }
    destruct (allocator_returns (machine c) (scheduled (machine c) f)
      _ _ _ _ _ _ _ (fun _ => eq_refl) Original Stop) as [Eq Value].
    split; [symmetry; exact Eq|]. split; [symmetry; exact Value|]. exact (retained_all _ _ Call Mem).
  - destruct H as [Mem Alloc]. split; [exact (retained_all _ _ Call Mem)|]. split; [exact Alloc|].
    destruct Stop as [d Stop]. exact (failure_caused _ _ _ _ _ _ _ (Stop d (le_n d)) Alloc).
Qed.

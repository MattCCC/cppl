From Stdlib Require Import String List ZArith Lia.
From CppL Require Import Syntax Typing Certificate Checker Linear LinearCanonical CheckedSubstitution
  NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelValues NativeKernelTrees NativeKernelInterface NativeKernelFrameBuffer
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory NativeKernelFrameBufferIsolation
  NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence NativeKernelFrameBufferShared
  NativeKernelFrameBufferContext NativeKernelFrameBufferExternal NativeKernelFrameBufferViews
  NativeKernelFactObjects NativeKernelFactActions NativeKernelFactSequence NativeKernelFactHistory
  NativeKernelFactRange NativeKernelFactReplay NativeKernelEvidence NativeKernelChecker NativeKernelCheckLin
  NativeKernelFactEvidence NativeKernelFactSystem NativeKernelLinearSystemMain
  NativeKernelFactLifetime NativeKernelFactConsumption NativeKernelFrameBufferCheck
  NativeKernelFactProjection NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend NativeKernelFactLayout
  NativeKernelFactTeardown NativeKernelFactScope NativeKernelPropositions NativeKernelLogic.
From CppL Require NativeKernelContainerFailures.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

From CppL Require Import NativeKernelFactFrames NativeKernelFactChecks NativeKernelFactPush NativeKernelFactLoop NativeKernelFactRun NativeKernelFactBranch NativeKernelFactValidation NativeKernelFactRoot.

From CppL Require Import NativeKernelFrameBufferPublication NativeKernelCheckRefinement
  NativeKernelRepresentation NativeKernelRefutes NativeKernelAcceptance KernelEntry NativeObligations
  NativeKernelSoundness.

(* This execution starts from an unverified native goal and proof.
   Its heap is local to the linear projection. It assumes neither
   publication by the original entry nor a successful validation. *)
Theorem linear_root_sound : forall c fs k,
  callable c -> evidence c = NELin fs k ->
  wp (run_linear_root (machine c) (definitions c) (revision c) (limits c) (goal c))
    (fun s ok => memory s = proof_storage fs k /\
      (ok = true -> exists P, goal c = native_of_prop P /\ sound_goal c P))
    (fun s e => memory s = proof_storage fs k /\ linear_exception e)
    (State (source_locals fs k) 2).
Proof.
  intros c fs k Call Ev. pose proof Call as (_ & _ & _ & _ & _ & _ & R1 & R2 & R3 & R4).
  apply lies_representable, context_member_fits in R1. apply lies_representable, prop_fits' in R2.
  apply lies_representable, evidence_fits in R3. apply lies_representable, limits_member_fit in R4.
  rewrite Ev in R3.
  eapply wp_mono;
    [exact (root_scope (arithmetic_system_ranges type_of_ok normalizer values_at_all_levels truth_holds)
      refutes_spec (machine c) (validate_spec type_of_ok describe_kind_holds _) (check_under_holds _)
      _ (revision c) _ _ _ _ R1 R4 R2 R3)| |auto].
  intros s ok [Mem Valid]. split; [exact Mem|]. intros Accepted.
  destruct (Valid Accepted) as (P & a & Goal & Good & Decode & Check).
  exists P. split; [exact Goal|]. eapply checked_sound;
    [exact Call|exact Goal|exact Good|rewrite Ev; exact Decode|exact Check].
Qed.

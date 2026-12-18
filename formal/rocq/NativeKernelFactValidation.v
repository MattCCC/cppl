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

From CppL Require Import NativeKernelFactFrames NativeKernelFactChecks NativeKernelFactPush NativeKernelFactLoop NativeKernelFactRun NativeKernelFactBranch.

(* Validate the raw native goal before using any decoded proposition.
   The recursive validator can allocate and change the generations of
   its temporary stacks. Only the original heap outlives this call. *)
Definition validate_linear_goal E ds rev L goal :=
  with_cell (locals_value []) (fun pl =>
    with_cell (premises_value []) (fun _ =>
      kernel E (check_function "validate_proposition" 0)
        [fact_context ds rev; RLoc pl; RVal (enc_prop goal); fact_limits L; RVal (VInt (KU 32) 0)])).

Lemma top_context : forall ds L,
  context_fits ds -> limits_fit L -> (Z.of_nat (max_term_depth L) < 4294967295)%Z ->
  row_context ds L [] [] 1.
Proof.
  intros ds L Ctx Fit Max. split; [exact Ctx|]. split; [exact Fit|]. split; [exact Max|].
  cbn [every]. unfold fits_size. repeat split; cbn; lia.
Qed.

Lemma validate_native_goal : forall E, validate_at E ->
  forall ds rev L goal M n,
  row_context ds L [] [] 1 -> fits_prop goal -> below n M ->
  pure (validate_linear_goal E ds rev L goal) M n (validated ds [] goal) only_allocation.
Proof.
  intros E Validate ds rev L goal M n Ctx Fit B.
  pose proof (shared_row_state _ rev _ _ _ _ _ 0 0 _ _ Ctx B (le_n _)) as Start.
  unfold pure. apply wp_cell. apply wp_cell.
  eapply wp_mono; [exact (Validate ds L [] [] _ n (S n) (RVal (enc_prop goal))
    _ 0 goal _ _ Start eq_refl Fit I ltac:(cbn; lia))| |].
  - intros [V m] r [Time [Frame Good]]. destruct (top_normal _ _ _ _ _ _ _ Frame) as (h & a & Eq).
    cbn [next memory] in Time, Eq. subst V. apply drop_stacks. split; [reflexivity|].
    split; [cbn [next]; lia|exact Good].
  - intros [V m] e [Time [Frame Bad]]. destruct (top_exception _ _ _ _ _ _ _ Frame) as (l & a & Eq).
    cbn [next memory] in Time, Eq. subst V. apply drop_stacks. split; [reflexivity|].
    split; [cbn [next]; lia|exact Bad].
Qed.

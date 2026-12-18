From Stdlib Require Import List ZArith Lia.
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
  NativeKernelFactTeardown NativeKernelFactCases.
From CppL Require NativeKernelContainerFailures.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition pair_scope deny :=
  destroying (release_local (fact_policy deny)) (gather_source (fact_policy deny) 2).

Example pair_scope_return :
  wp (pair_scope false)
    (fun s _ => memory s = proof_storage pair_of_facts empty_sum)
    (fun _ _ => False) (State pair_source 2).
Proof.
  apply wp_destroying. eapply wp_mono;
    [eapply NativeKernelContainerFailures.simultaneous;
      [exact both_facts_visible|exact (layout_gather _ _ _ pair_fits)]| |intros ? ? [[] _]].
  intros s _ [(es & _ & [o [_ R]]) Lay]. destruct o as [u w| | |]; try contradiction.
  destruct R as [_ [Live _]]. eapply pop_local; [exact Lay|].
  eapply release_facts; exact Live.
Qed.

Example pair_scope_unwind :
  wp (pair_scope true) (fun _ _ => False)
    (fun s e => memory s = proof_storage pair_of_facts empty_sum /\ e = AllocationFailure)
    (State pair_source 2).
Proof.
  apply wp_destroying. eapply wp_mono;
    [eapply NativeKernelContainerFailures.simultaneous;
      [exact second_copy_denied|exact (layout_gather _ _ _ pair_fits)]|intros ? ? [[] _]|].
  intros s e [[Fail [[u Live] _]] [_ [xs [cap Lay]]]].
  eapply wp_mono; [eapply pop_local; [exact Lay|eapply release_facts; exact Live]| |intros ? ? []].
  intros t r Restored. exact (conj Restored Fail).
Qed.

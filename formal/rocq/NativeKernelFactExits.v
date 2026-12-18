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
  NativeKernelFactTeardown NativeKernelFactScope NativeKernelFactPublication
  NativeKernelFrameBufferLayers NativeKernelFrameBufferNested NativeKernelFrameBufferPrefix
  NativeKernelFrameBufferPublication NativeKernelCheckRefinement NativeKernelAcceptance
  NativeKernelRepresentation KernelEntry NativeObligations NativeKernelSoundness.
From CppL Require NativeKernelContainerFailures.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma linear_node_fits : forall ts fs k,
  fits_evid (introductions ts (NELin fs k)) -> fits_evid (NELin fs k).
Proof.
  induction ts as [|T ts IH]; intros fs k Fit; [exact Fit|].
  exact (IH fs k (proj2 Fit)).
Qed.

Theorem published_exits : forall c after r v P ts Q fs k,
  callable c -> run c = Some (Returned after r) -> verdict_of r = Publishes v ->
  goal c = native_of_prop P ->
  peel P (evidence c) (S (max_term_depth (limits c))) = (ts, Q, NELin fs k) ->
  v = enc_of_prop P /\ sound_goal c P /\
  Forall (fact_ok (definitions c) (limits c) (scope_after ts []) []) fs /\
  scope_result (machine c) (definitions c) (revision c) (limits c)
    (scope_after ts []) [] Q fs k.
Proof.
  intros c after r v P ts Q fs k Call Run Verdict Goal Peel.
  destruct (published_facts _ _ _ _ _ _ _ _ _ Call Run Verdict Goal Peel)
    as [Value [Sound [Rows Projection]]].
  split; [exact Value|]. split; [exact Sound|]. split; [exact Rows|].
  apply leave_scope; [|exact Projection].
  destruct Call as (_ & _ & _ & _ & _ & _ & _ & _ & Fit & _).
  apply lies_representable, evidence_fits in Fit.
  destruct (peel_exact _ _ _ _ _ _ Peel) as [_ [Ev _]].
  rewrite Ev in Fit. exact (linear_node_fits ts _ _ Fit).
Qed.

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
  NativeKernelFactProjection NativeKernelFrameBufferLayers NativeKernelFrameBufferNested
  NativeKernelFrameBufferPrefix NativeKernelFrameBufferPublication NativeKernelCheckRefinement
  NativeKernelRefutes NativeKernelAcceptance KernelEntry NativeObligations NativeKernelSoundness.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Recover the inputs of the storage projection from a publication,
   including any matching universal introductions before the linear node.
   Neither the list of checked propositions nor the element bounds are
   hypotheses of the public result. *)
Lemma under_prefix_inputs : forall c P ts Q fs k,
  supported_call c P ->
  peel P (evidence c) (S (max_term_depth (limits c))) = (ts, Q, NELin fs k) ->
  valid (signature_of (definitions c)) [] P = true ->
  forall a, evid_of_native (evidence c) = Some a ->
  checks (definitions c) (limits c) [] [] P a ->
  linear_inputs (definitions c) (limits c) (scope_after ts []) [] Q fs k.
Proof.
  intros c P ts Q fs k [Ctx [Lim [Depth [Fit ProofTerm]]]] Peel Good a Decode Test.
  destruct (peel_exact _ _ _ _ _ _ Peel) as [-> [Ev [_ Bound]]].
  rewrite Ev in ProofTerm, Decode.
  destruct (inner_fits _ _ _ Fit ProofTerm) as [Types [FitQ FitE]].
  destruct (checked_body ts (definitions c) (limits c) [] Q (NELin fs k) a Good Decode Test)
    as [_ [b [Dec Checked]]].
  destruct (checked_linear _ _ _ _ _ _ _ _ Dec Checked) as [Shape Facts].
  split; [exact Ctx|]. split; [exact Lim|]. split.
  - unfold fits_size, scope_after. rewrite app_nil_r, length_rev. lia.
  - split.
    + unfold scope_after. rewrite app_nil_r. apply every_forall, Forall_rev.
      now apply every_forall.
    + exact (conj FitQ (conj Shape (conj FitE Facts))).
Qed.

Theorem published_facts : forall c after r v P ts Q fs k,
  callable c -> run c = Some (Returned after r) -> verdict_of r = Publishes v ->
  goal c = native_of_prop P ->
  peel P (evidence c) (S (max_term_depth (limits c))) = (ts, Q, NELin fs k) ->
  v = enc_of_prop P /\ sound_goal c P /\
  Forall (fact_ok (definitions c) (limits c) (scope_after ts []) []) fs /\
  fact_projection (machine c) (definitions c) (revision c) (limits c)
    (scope_after ts []) [] Q fs k.
Proof.
  intros c after r v P ts Q fs k Call Run Result Goal Peel.
  destruct (published_inputs check_under_holds c after r v Call Run Result)
    as (P' & a & Value & Goal' & Support & Decode & Good & Test).
  assert (Eq : P' = P).
  { rewrite Goal in Goal'. apply (f_equal prop_of_native) in Goal'.
    rewrite !prop_of_encoded in Goal'. congruence. }
  subst P'. split; [exact Value|]. split.
  - exact (checked_sound _ _ _ Call Goal Good Decode Test).
  - pose proof (under_prefix_inputs c P ts Q fs k Support Peel Good a Decode Test) as Inputs.
    split; [exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Inputs)))))))|].
    exact (checked_projection (arithmetic_system_ranges type_of_ok normalizer
      values_at_all_levels truth_holds) refutes_spec (machine c) _ (revision c)
      _ _ _ _ _ _ Inputs).
Qed.

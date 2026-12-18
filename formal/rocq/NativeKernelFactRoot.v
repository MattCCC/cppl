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

From CppL Require Import NativeKernelFactFrames NativeKernelFactChecks NativeKernelFactPush NativeKernelFactLoop NativeKernelFactRun NativeKernelFactBranch NativeKernelFactValidation.

Definition linear_root_body E ds rev L goal :=
  if (Z.of_nat (max_term_depth L) <? 4294967295)%Z then
    formed <- validate_linear_goal E ds rev L goal ;
    match formed with
    | RVal (VExp _ _ true _) => linear_body E ds rev L [] [] goal 0
    | RVal (VExp _ _ false _) => ret false
    | _ => undefined
    end
  else ret false.

Definition run_linear_root E ds rev L goal :=
  destroying (release_local E) (linear_root_body E ds rev L goal).

Definition justified ds L goal fs k (ok : bool) :=
  ok = true -> exists P a, goal = native_of_prop P /\ valid (signature_of ds) [] P = true /\
    evid_of_native (NELin fs k) = Some a /\ checks ds L [] [] P a.

Lemma root_decision : arithmetic_with_empty -> refutes_refines ->
  forall E, validate_at E -> check_under_at E ->
  forall ds rev L goal fs k,
  context_fits ds -> limits_fit L -> fits_prop goal -> fits_evid (NELin fs k) ->
  wp (linear_root_body E ds rev L goal)
    (fun s ok => releasable E fs k s /\ justified ds L goal fs k ok)
    (abort_rows E fs k) (State (source_locals fs k) 2).
Proof.
  intros Sys Ref E Validate Under ds rev L goal fs k Ctx Lim Fit ProofTerm.
  unfold linear_root_body. destruct (Z.ltb_spec (Z.of_nat (max_term_depth L)) 4294967295) as [Max|Full].
  2: { apply wp_ret. split; [apply empty_release; lia|intros Bad; discriminate]. }
  pose proof (top_context _ _ Ctx Lim Max) as Args.
  pose proof (proj1 (begin_gather E fs k)) as B.
  apply wp_chain. eapply wp_pure;
    [exact (validate_native_goal _ Validate _ rev _ _ (source_locals fs k) 2 Args Fit B)| |].
  2: { intros n e Le Bad. split; [now apply empty_release|now left]. }
  intros n r Le [[[w ->] [P [Decode Good]]]|[w [-> _]]].
  2: { apply wp_ret. split; [now apply empty_release|intros Bad; discriminate]. }
  apply encoded_prop in Decode. subst goal. apply prop_fits_iff in Fit.
  eapply wp_mono; [exact (run_linear_body Sys Ref E Validate Under ds rev L [] [] P fs k n 0
    Args Fit ProofTerm Le)| |auto].
  intros s ok [Release Check]. split; [exact Release|].
  intros Passed. destruct (Check Passed) as [a [Dec Test]]. exists P,a. auto.
Qed.

Theorem root_scope : arithmetic_with_empty -> refutes_refines ->
  forall E, validate_at E -> check_under_at E ->
  forall ds rev L goal fs k,
  context_fits ds -> limits_fit L -> fits_prop goal -> fits_evid (NELin fs k) ->
  wp (run_linear_root E ds rev L goal)
    (fun s ok => memory s = proof_storage fs k /\ justified ds L goal fs k ok)
    (fun s e => memory s = proof_storage fs k /\ linear_exception e)
    (State (source_locals fs k) 2).
Proof.
  intros Sys Ref E Validate Under ds rev L goal fs k Ctx Lim Fit ProofTerm.
  apply wp_destroying. eapply wp_mono;
    [exact (root_decision Sys Ref E Validate Under ds rev L goal fs k Ctx Lim Fit ProofTerm)| |].
  - intros s ok [Release Good]. eapply wp_mono; [exact Release|auto|intros ? ? []].
  - intros s e [Release Bad]. eapply wp_mono; [exact Release|auto|intros ? ? []].
Qed.

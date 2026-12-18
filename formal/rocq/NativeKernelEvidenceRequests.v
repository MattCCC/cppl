From Stdlib Require Import String List ZArith Lia.
From CppL Require Import Syntax Semantics Typing Certificate Checker Linear KernelFuel NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxFrames NativeCxxHeapLogic
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelTrees NativeKernelInterface NativeKernelChecker
  NativeKernelFrameBuffer NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence
  NativeKernelFrameBufferShared NativeKernelFrameBufferCopy NativeKernelFrameBufferContext
  NativeKernelFrameBufferExternal NativeKernelFrameBufferBinder NativeKernelFrameBufferLayers NativeKernelFrameBufferDescent
  NativeKernelFrameBufferReturn NativeKernelFrameBufferCheck NativeKernelEvidence
  NativeKernelPropositions NativeKernelCheckRefinement NativeKernelFrameBufferNested NativeKernelFrameBufferStart
  NativeKernelFrameBufferValidation NativeKernelFrameBufferPrefix NativeKernelRepresentation
  NativeKernelDepth KernelEntry NativeObligations NativeKernelSoundness NativeKernelAcceptance
  NativeKernelFrameBufferPublication NativeKernelFrameBufferPasses NativeKernelFrameBufferReuse NativeKernelFrameBufferSecond
  NativeKernelFrameBufferJoined NativeKernelAllocationAgreement NativeKernelFrameBufferChoice NativeKernelFrameBufferPolicy
  NativeKernelLogic NativeKernelValidation NativeKernelValidationSpace NativeKernelValidationPeak
  NativeKernelPublicBindings NativeKernelPublicTrace NativeKernelPublicExecution NativeKernelPublicSpace NativeKernelPublicFrames NativeCxxAllocationAgreement NativeKernelPublicReuse NativeKernelPublicCapacity
  NativeKernelBinderTraversal NativeKernelBinderWindows NativeKernelBinderHistory NativeKernelBinderBuffers NativeKernelBinderPublication
  NativeKernelValidationClock NativeKernelValidationTicks NativeKernelBinderTimed NativeKernelPublicTicks NativeKernelAllocationReplay
  NativeKernelBinderIntervals NativeKernelBinderSlots NativeKernelBinderRequest NativeKernelBinderOutcome
  NativeKernelBinderAlignment NativeKernelBinderReuse NativeKernelBinderPasses NativeKernelPublicValidator NativeKernelPublicAlignment
  NativeKernelEvidenceClock NativeKernelEvidenceTicks NativeKernelEvidenceIntervals.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.

Lemma accepted_introductions : forall (under_ok : forall E, check_under_at E)
  E ds L ctx q k lim ts Q e N l g h t a,
  inputs_live E ds L ctx q k lim (quantified ts Q) (introductions ts e) N l g h ->
  prop_fits (quantified ts Q) -> fits_evid (introductions ts e) ->
  ends (kernel E (check_function "check_under" 0) (under_args ctx l h q k lim))
    (State (evidence_frame N l g h 0) (S h)) (Returned t a) ->
  passed a ->
  introduction_ticks E ts 0 (S h) (next t).
Proof.
  intros under_ok E ds L ctx q k lim ts Q e N l g h t a
    [Start [AQ [AK [Read [ProofRead _]]]]] Fit Ready Run Yes.
  assert (Intro : intro_case E ts Q e).
  { apply intro_ticks; auto using type_of_ok, describe_kind_holds, describe_in_context_holds. }
  pose proof (Intro ds L [] [] ctx l h q k lim 0 _ _ Start Read Fit AQ ProofRead Ready AK
    ltac:(cbn; lia)) as Checked.
  destruct (wp_alike E _ _ _ _ _ _
    (under_from_zero type_of_ok describe_kind_holds under_ok E ctx (at_cell l) (at_cell h) q k lim)
    Checked) as [o [[d Result] Verdict]].
  unfold under_args in Run. destruct Run as [j Run]. pose proof (Run (j+d) ltac:(lia)) as Eq.
  rewrite (Result (j+d) ltac:(lia)) in Eq. injection Eq as ->.
  destruct Verdict as [_ [_ [[_ Cost]|[v [Refusal _]]]]]; [exact Cost|].
  destruct Yes as [w Good]. congruence.
Qed.

Definition evidence_alignment E l q ts V g a b n s o :=
  aligned E l q (opening ts []) V g a b (scope_after ts []) n (next s) o.

Lemma align_openings : forall E l q ts Q V g a b M n W m cap,
  let p := input_slot 4 in
  every ty_fits ts -> length ts <= cap -> introduction_ticks E ts 0 a b ->
  below n M -> rooted_object M p -> fetch M p = Some (enc_of_prop (quantified ts Q)) ->
  stacks_at E (State M n) (State W m) 0 1 [] [] cap 0 ->
  fetch W p = Some (enc_of_prop (quantified ts Q)) ->
  root q <> l -> fetch V q = Some (enc_of_prop (quantified ts Q)) ->
  lookup l V = Some (Cell g (locals_value [])) ->
  wp (source_layers E ts p)
    (fun s _ => evidence_alignment E l q ts V g a b n s None)
    (fun s d => evidence_alignment E l q ts V g a b n s (Some d)) (State M n).
Proof.
  intros E l q ts Q V g a b M n W m cap p Fit Size Tick B Obj X Both Y L Read Old.
  pose proof (introduction_intervals ts E Q [] _ [] cap a b Fit eq_refl Size Tick) as Plan.
  rewrite <- opening_calls.
  exact (align_intervals _ _ _ _ _ _ _ _ _ Plan l q M n W m V g B Both Obj X Y L Read Old).
Qed.

Lemma shadow_after : forall E P V s cap,
  matched E 0 1 (input_slot 4) (traversal P []) (fresh_source P) 5 V 6 [] cap s None ->
  fetch V (input_slot 4) = Some (enc_of_prop P) ->
  exists W m, stacks_at E s (State W m) 0 1 [] [] cap 0 /\
    fetch W (input_slot 4) = Some (enc_of_prop P).
Proof.
  intros E P V s cap (_ & _ & es & W & G & final & _ & Apart & Both & Done & _) Read.
  destruct (Done eq_refl) as [-> ->]. exists W, (6 + length es). split; [exact Both|].
  unfold fetch. rewrite (Apart (root (input_slot 4)) ltac:(discriminate) ltac:(discriminate)).
  exact Read.
Qed.

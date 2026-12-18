(* Align each ForallIntroduction with the time occupied by the
   corresponding push in check_under. The validated buffer already
   has enough room for every prefix of this sequence. *)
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
  NativeKernelEvidenceClock NativeKernelEvidenceTicks.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers
  enc_of_prop enc_evid checked_under checks signature_of.

Fixpoint opening (ts : list ty) path :=
  match ts with
  | [] => []
  | _ :: rest => introduce (binder_path path 1) :: opening rest (child_path path 1 F_body)
  end.

Lemma opening_count : forall ts path, length (opening ts path) = length ts.
Proof. induction ts; intros; cbn [opening length]; auto. Qed.

Lemma opening_layers : forall E ts p path,
  run_edits (source_edit_at E p) (opening ts path) = source_layers E ts (subplace p path).
Proof.
  unfold source_layers. induction ts; intros p path; [reflexivity|].
  cbn [opening run_edits enter_layers source_edit_at]. rewrite IHts.
  unfold binder_path, child_path, binder, body, subplace. cbn [root version NativeCxxValue.path].
  now rewrite !app_assoc.
Qed.

Lemma opening_calls : forall E ts p,
  run_edits (source_edit_at E p) (opening ts []) = source_layers E ts p.
Proof.
  intros E ts [z g path]. rewrite opening_layers. unfold subplace.
  cbn [root version NativeCxxValue.path]. now rewrite app_nil_r.
Qed.

Theorem introduction_intervals : forall ts E Q path v G cap n m,
  every ty_fits ts ->
  path_get path v = Some (enc_of_prop (quantified ts Q)) ->
  length G + length ts <= cap ->
  introduction_ticks E ts (length G) n m ->
  intervals E v G cap n (opening ts path) (scope_after ts G) cap m.
Proof.
  induction ts as [|T ts IH]; intros E Q path v G cap n m Fit At Size Run.
  - constructor. exact Run.
  - destruct Fit as [FT Fs]. destruct Run as [i [j [Lo [Paid Tail]]]].
    cbn [opening]. rewrite scope_cons.
    eapply push_at with (T := T) (i := i) (j := j).
    + unfold binder_path. rewrite path_get_app, At. reflexivity.
    + exact FT.
    + lia.
    + exact Paid.
    + cbn [length] in Size. rewrite Nat.max_l by lia. eapply IH with (Q := Q).
      * exact Fs.
      * unfold child_path. rewrite path_get_app, At. reflexivity.
      * cbn [length]. lia.
      * exact Tail.
Qed.

Lemma ticks_bound : forall ts E h n m,
  introduction_ticks E ts h n m -> n + 2 * length ts <= m.
Proof.
  induction ts as [|T ts IH]; intros E h n m Run; cbn [introduction_ticks length] in *; [lia|].
  destruct Run as [i [j [Lo [Paid Tail]]]]. pose proof (paid_later _ _ _ _ _ Paid).
  specialize (IH _ _ _ _ Tail). lia.
Qed.

Lemma assigned_both : forall xs ys f, assigned f (xs ++ ys) <-> assigned f xs /\ assigned f ys.
Proof.
  induction xs as [|[i es] xs IH]; intros ys f; cbn [app assigned]; [tauto|].
  rewrite IH. tauto.
Qed.

Lemma sparse_both : forall E n m a b xs, sparse E n m a b xs ->
  forall z i j ys, b <= i -> sparse E m z i j ys -> sparse E n z a j (xs ++ ys).
Proof.
  intros E n m a b xs Plan. induction Plan; intros stop first last ys At Next; cbn [app].
  - eapply sparse_earlier; [exact Next|lia].
  - eapply at_counter; [eassumption|eassumption|]. eapply IHPlan; eassumption.
Qed.

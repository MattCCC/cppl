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
  NativeKernelBinderAlignment NativeKernelBinderReuse NativeKernelBinderPasses.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.

Definition rescheduled_validation E N l ctx q lim P g m r f :=
  let policy := scheduled E f in
  wp (kernel policy (check_function "validate_proposition" 0)
    [RLoc ctx; RLoc (at_cell l); RLoc q; RLoc lim; RVal (VInt (KI 32) 0)])
    (fun s a => s = State (local_frame N l g) m /\ a = r /\ passed a /\
      validation_projection policy P N l q g m)
    (fun s x => S l <= next s /\ disturbed (local_frame N l 0) l l s /\
      only_allocation x /\ failure_of policy x)
    (State (local_frame N l 0) (S l)).

Lemma repeat_validator : forall (under_ok : forall E, check_under_at E)
  E N l ctx q lim rev P ds L g m r,
  below l N -> context_fits ds -> limits_fit L ->
  (Z.of_nat (max_term_depth L) < 4294967295)%Z ->
  fetch N ctx = Some (enc_context ds rev) -> fetch N q = Some (enc_of_prop P) ->
  fetch N lim = Some (enc_limits L) -> prop_fits P ->
  validation_call E N l ctx q lim g m r -> passed r ->
  forall f, rescheduled_validation E N l ctx q lim P g m r f.
Proof.
  intros under_ok E N l ctx q lim rev P ds L g m r B C D Limit A G H Fit Run Passed f.
  set (policy := scheduled E f).
  pose proof (fetch_root _ _ _ _ A B) as RC.
  pose proof (fetch_root _ _ _ _ G B) as RQ.
  pose proof (fetch_root _ _ _ _ H B) as RD.
  assert (Ext : extends N (local_frame N l 0)).
  { unfold local_frame. eapply extends_cons; [apply extends_refl | exact B | lia]. }
  assert (Start : alone_state ds L [] (RLoc ctx) (RLoc lim) l (local_frame N l 0) (S l)).
  { split; [apply below_cons; [eapply below_later; [exact B|lia]|lia]|].
    split; [split; [exact C|exists rev; exact (fetch_extends _ _ _ _ A Ext)]|].
    split; [split; [exact D|exact (fetch_extends _ _ _ _ H Ext)]|].
    split; [exact Limit|]. split; [exists 0; cbn [local_frame lookup]; now rewrite Nat.eqb_refl|].
    split; [exact I|]. split; [unfold fits_size; cbn; lia|]. cbn [away]. repeat split; lia. }
  assert (Old : lookup l (local_frame N l 0) = Some (Cell 0 (locals_value []))).
  { cbn [local_frame lookup]. now rewrite Nat.eqb_refl. }
  assert (Away : away (RLoc q) l l) by (split; lia).
  pose proof (validate_ticks type_of_ok describe_kind_holds policy (native_of_prop P) ds L [] ctx l
    q lim 0 _ _ 0 Start Old (fetch_extends _ _ _ _ G Ext) (proj2 (prop_fits_iff P) Fit)
    Away ltac:(cbn; lia)) as Checked.
  destruct (wp_alike policy _ _ _ _ _ _
    (validate_from_zero type_of_ok describe_kind_holds under_ok policy ctx (at_cell l) q lim) Checked)
    as [o [Stop Verdict]].
  exists o. split; [exact Stop|]. destruct o as [u a|u x| |]; try contradiction.
  - destruct (allocator_returns E policy _ _ _ _ _ _ _ (fun _ => eq_refl) Run Stop) as [<- <-].
    split; [reflexivity|]. split; [reflexivity|]. split; [exact Passed|].
    exact (validation_ticks under_ok policy _ _ _ _ _ _ _ _ _ _ _ _ B C D Limit A G H Fit Stop Passed).
  - destruct Verdict as [Time [Frame _]]. split; [exact Time|]. split; [exact Frame|].
    exact (allocator_interruption E f _ _ _ _ _ _ _ Run Stop).
Qed.

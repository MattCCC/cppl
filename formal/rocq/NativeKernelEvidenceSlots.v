(* Keep the original argument cells. Only the locals cell is updated
   by the projected pushes, and the premise buffer remains empty. *)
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
  NativeKernelEvidenceClock NativeKernelEvidenceTicks NativeKernelEvidenceIntervals NativeKernelEvidenceRequests.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.

Definition pushed_view V l g ts :=
  update l (Cell (g + length ts) (locals_value (scope_after ts []))) V.

Lemma pair_openings : forall E s u cap ts l h V g m,
  stacks_at E s u l h (scope_after ts []) [] (capacity_after ts [] cap) 0 ->
  length ts <= cap ->
  lookup l V = Some (Cell g (locals_value [])) ->
  lookup h V = Some (Cell 0 (premises_value [])) ->
  stacks_at E s (State (pushed_view V l g ts) m) l h (scope_after ts []) [] cap 0.
Proof.
  intros E s u cap ts l h V g m Both Size L H. rewrite (prefix_room _ _ Size) in Both.
  destruct Both as [Rep Apart].
  pose proof (Rep 0 (Buffer l binders (types_of (scope_after ts [])) cap) eq_refl) as [Fit [Loc _]].
  pose proof (Rep 2 (Buffer h hypotheses [] 0) eq_refl) as [Empty [Prem _]].
  assert (Ne : h <> l).
  { apply not_eq_sym. exact (proj1 (Apart 0 (Buffer l binders (types_of (scope_after ts [])) cap)
      2 (Buffer h hypotheses [] 0) eq_refl eq_refl ltac:(discriminate))). }
  split; [|exact Apart].
  intros [|[|[|i]]] b Eq; try discriminate; injection Eq as <-.
  - split; [exact Fit|]. split; [exact Loc|].
    exists (g + length ts). exact (update_same _ _ _ _ L).
  - split; [exact Empty|]. split; [exact Prem|].
    exists 0. unfold pushed_view. cbn [memory vector_cell].
    rewrite (update_other _ _ _ _ _ L Ne). exact H.
Qed.

Definition retained E s V l h g last cap pre :=
  stacks_at E s (State (pushed_view V l g pre) last) l h (scope_after pre []) [] cap 0.

Definition prefix_outcome E ts Q V l h g last cap t (o : option exception_kind) :=
  match o with
  | None => retained E t V l h g last cap ts /\
      fetch (memory t) (innermost ts (input_slot 4)) = Some (enc_of_prop Q)
  | Some _ => exists pre T rest, ts = pre ++ T :: rest /\
      retained E t V l h g last cap pre /\
      fetch (memory t) (innermost pre (input_slot 4)) = Some (enc_of_prop (PAll T (quantified rest Q)))
  end.

Local Opaque wp.

Lemma projected_prefix : forall E ts Q V l h g q last cap M n,
  let p := input_slot 4 in
  every ty_fits ts -> length ts <= cap -> below n M ->
  stacks_at E (State M n) (State V (S h)) l h [] [] cap 0 ->
  rooted_object M p -> root q <> l -> root q <> h ->
  fetch M p = Some (enc_of_prop (quantified ts Q)) ->
  fetch V q = Some (enc_of_prop (quantified ts Q)) ->
  lookup l V = Some (Cell g (locals_value [])) ->
  lookup h V = Some (Cell 0 (premises_value [])) ->
  wp (source_layers E ts p)
    (fun s _ => prefix_outcome E ts Q V l h g last cap s None)
    (fun s x => prefix_outcome E ts Q V l h g last cap s (Some x)) (State M n).
Proof.
  intros E ts Q V l h g q last cap M n p Fit Size B Live Obj A D Parent Read L H.
  eapply wp_mono; [exact (descend E l h ts [] 0 Q Fit [] cap M n V (S h) _ q B Live Obj A D Parent Read)| |].
  - intros s r (_ & Inner & _ & es & W & _ & _ & _ & Both & _).
    split; [|exact Inner]. eapply pair_openings; eassumption.
  - intros s x (_ & pre & T & rest & es & W & Cut & _ & _ & Inner & _ & Both & _).
    exists pre, T, rest. split; [exact Cut|]. split; [|exact Inner].
    eapply pair_openings; [exact Both| |exact L|exact H]. rewrite Cut, length_app in Size. lia.
Qed.

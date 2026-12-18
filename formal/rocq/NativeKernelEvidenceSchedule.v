(* Overlay both sets of disjoint intervals on the original policy.
   Even after an early exception, every unselected allocator query
   still uses its original counter and decision. *)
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
  NativeKernelEvidenceClock NativeKernelEvidenceTicks NativeKernelEvidenceIntervals NativeKernelEvidenceRequests NativeKernelEvidenceSlots.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.

Definition original_slots (xs : entries) := arrange xs (fun i => (i, None)).

Definition preserves_gaps E xs f :=
  forall i part ds, untouched xs i -> serve (scheduled E f) i part ds = serve E i part ds.

Lemma slots_preserve : forall E xs, preserves_gaps E xs (original_slots xs).
Proof.
  intros E xs i part ds Gap. apply scheduled_copy. unfold original_slots.
  now rewrite arrange_gap by exact Gap.
Qed.

Definition under_policy E l h q V g ts Q cap xs last n (Use : schedule -> Prop) t o :=
  prefix_outcome E ts Q V l h g last cap t o /\
  exists ys, sparse E n (next t) (S h) last ys /\
    sparse E 5 (next t) (S l) last (xs ++ ys) /\
    let f := original_slots (xs ++ ys) in
    assigned f (xs ++ ys) /\ preserves_gaps E (xs ++ ys) f /\ Use f /\
    result_at (scheduled E f) l q (opening ts []) V g (S h) last (scope_after ts []) o.

Lemma joint_policy : forall E l h q V g ts Q cap xs last n (Use : schedule -> Prop) t o,
  sparse E 5 n (S l) (Nat.pred h) xs ->
  (forall f, assigned f xs -> Use f) ->
  evidence_alignment E l q ts V g (S h) last n t o ->
  prefix_outcome E ts Q V l h g last cap t o ->
  under_policy E l h q V g ts Q cap xs last n Use t o.
Proof.
  intros E l h q V g ts Q cap xs last n Use t o Validation First [ys [Check Run]] Result.
  pose proof (sparse_both _ _ _ _ _ _ Validation (next t) (S h) last ys ltac:(lia) Check) as Both.
  pose proof (arrange_assigns _ _ _ _ _ _ Both (fun i => (i, None))) as All.
  split; [exact Result|]. exists ys. split; [exact Check|]. split; [exact Both|].
  split; [exact All|]. split; [apply slots_preserve|].
  destruct (proj1 (assigned_both _ _ _) All) as [Left Right].
  exact (conj (First _ Left) (Run _ Right)).
Qed.

Local Opaque wp.

Lemma second_alignment : forall E l h q V g ts Q cap xs last M n (Use : schedule -> Prop) W m,
  let p := input_slot 4 in
  sparse E 5 n (S l) (Nat.pred h) xs ->
  (forall f, assigned f xs -> Use f) ->
  every ty_fits ts -> length ts <= cap -> introduction_ticks E ts 0 (S h) last ->
  below n M -> rooted_object M p -> fetch M p = Some (enc_of_prop (quantified ts Q)) ->
  stacks_at E (State M n) (State W m) 0 1 [] [] cap 0 ->
  fetch W p = Some (enc_of_prop (quantified ts Q)) ->
  stacks_at E (State M n) (State V (S h)) l h [] [] cap 0 ->
  root q <> l -> root q <> h -> fetch V q = Some (enc_of_prop (quantified ts Q)) ->
  lookup l V = Some (Cell g (locals_value [])) -> lookup h V = Some (Cell 0 (premises_value [])) ->
  wp (source_layers E ts p)
    (fun s _ => under_policy E l h q V g ts Q cap xs last n Use s None)
    (fun s x => under_policy E l h q V g ts Q cap xs last n Use s (Some x)) (State M n).
Proof.
  intros E l h q V g ts Q cap xs last M n Use W m p Plan First Fit Size Paid B Obj X Both Y Live A D Read L H.
  eapply wp_mono; [eapply paired_wp;
    [exact (align_openings E l q ts Q V g _ _ M n W m cap Fit Size Paid B Obj X Both Y A Read L)
    |exact (projected_prefix E ts Q V l h g q last cap M n Fit Size B Live Obj A D X Read L H)]| |];
    (intros s r [Run Result]; eapply joint_policy; eassumption).
Qed.

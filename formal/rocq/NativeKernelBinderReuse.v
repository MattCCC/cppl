(* The evidence prefix starts after all validator intervals. Install
   both sets of allocator entries without changing any other request. *)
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
  NativeKernelBinderAlignment.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.

Definition combined xs k es := arrange xs (place_events k es (fun i => (i, None))).

Lemma sparse_end : forall E n m a b xs, sparse E n m a b xs -> a <= b.
Proof.
  intros E n m a b xs Plan. induction Plan; lia.
Qed.

Lemma sparse_outside : forall E n m a b xs,
  sparse E n m a b xs -> forall k, k < a \/ b <= k -> untouched xs k.
Proof.
  intros E n m a b xs Plan. induction Plan; intros k Bound i' line Inside.
  - contradiction.
  - destruct Inside as [Eq|Later].
    + injection Eq as Eq1 Eq2. subst i' line. pose proof (sparse_end _ _ _ _ _ _ Plan) as End.
      destruct Bound as [Lo|Hi]; [left; exact (Nat.lt_le_trans _ _ _ Lo H)|right; exact (Nat.le_trans _ _ _ End Hi)].
    + eapply IHPlan; [|exact Later]. lia.
Qed.

Lemma combined_covers : forall E n m a b xs k es,
  sparse E n m a b xs -> b <= k ->
  assigned (combined xs k es) xs /\ covers (combined xs k es) k es.
Proof.
  intros E n m a b xs k es Plan Bound. split; [eapply arrange_assigns; exact Plan|].
  eapply covers_agree; [exact (placed es k (fun i => (i, None)))|]. intros i Range.
  unfold combined. apply arrange_gap. eapply sparse_outside; [exact Plan|lia].
Qed.

Theorem unaffected : forall E xs k es i part ds,
  untouched xs i -> (i < k \/ k + length es <= i) ->
  serve (scheduled E (combined xs k es)) i part ds = serve E i part ds.
Proof.
  intros E xs k es i part ds Gap Other. apply scheduled_copy. unfold combined.
  rewrite arrange_gap by exact Gap. now rewrite leaves_outside by exact Other.
Qed.

Local Opaque wp.

Definition same_schedule E h cap xs start stop count (Use : schedule -> Prop) es :=
  let f := combined xs (S h) es in
  layer_events E 0 cap count start stop es /\
  reused E f (S h) 0 cap count es /\ Use f.

Definition continued E l h q V ts cap xs (Use : schedule -> Prop) s :=
  let p := input_slot 4 in
  wp (source_layers E ts p)
    (fun t _ => exists es, same_schedule E h cap xs (next s) (next t) (length ts) Use es /\
      wp (checker_layers E (combined xs (S h) es) l ts q)
        (fun u _ => next u = S h + length es /\ stacks_at E t u l h (scope_after ts []) [] cap 0)
        (fun _ _ => False) (State V (S h)))
    (fun t d => exists pre T rest es, ts = pre ++ T :: rest /\
      same_schedule E h cap xs (next s) (next t) (S (length pre)) Use es /\
      wp (checker_layers E (combined xs (S h) es) l ts q)
        (fun _ _ => False)
        (fun u x => same_allocation (Some d) (Some x) /\ next u = S h + length es /\
          stacks_at E t u l h (scope_after pre []) [] cap 0)
        (State V (S h))) s.

Lemma continue_at : forall E l h q V ts cap xs start a m (Use : schedule -> Prop) M n Q,
  sparse E start n a m xs -> m <= S h ->
  (forall f, assigned f xs -> Use f) ->
  fits_storage E binders cap -> length ts <= cap -> every ty_fits ts ->
  below n M -> stacks_at E (State M n) (State V (S h)) l h [] [] cap 0 ->
  rooted_object M (input_slot 4) -> root q <> l -> root q <> h ->
  fetch M (input_slot 4) = Some (enc_of_prop (quantified ts Q)) ->
  fetch V q = Some (enc_of_prop (quantified ts Q)) ->
  continued E l h q V ts cap xs Use (State M n).
Proof.
  intros E l h q V ts cap xs start a m Use M n Q Plan Time Valid Space Size Fit B Live Obj L H Src Read.
  eapply wp_mono; [exact (descend E l h ts [] 0 Q Fit [] cap M n V (S h) _ q B Live Obj L H Src Read)| |].
  - intros t r (_ & _ & _ & es & W & Trace & _ & _ & Both & Push).
    destruct (combined_covers _ _ _ _ _ _ _ es Plan Time) as [First Second].
    exists es. split.
    + split; [exact Trace|]. split; [exact (retained_slots _ _ _ _ _ _ _ Trace Space Size _ _ Second)|].
      exact (Valid _ First).
    + eapply wp_mono; [exact (Push _ Second)| |auto]. intros u _ ->. split; [reflexivity|].
      rewrite (prefix_room _ _ Size) in Both. exact Both.
  - intros t d (_ & pre & T & rest & es & W & Cut & Trace & _ & _ & _ & Both & Push).
    destruct (combined_covers _ _ _ _ _ _ _ es Plan Time) as [First Second].
    assert (Room : S (length pre) <= cap) by (rewrite Cut, length_app in Size; cbn in Size; lia).
    exists pre, T, rest, es. split; [exact Cut|]. split.
    + split; [exact Trace|]. split; [exact (retained_slots _ _ _ _ _ _ _ Trace Space Room _ _ Second)|].
      exact (Valid _ First).
    + eapply wp_mono; [exact (Push _ Second)|auto|]. intros u x [-> Same].
      split; [exact Same|]. split; [reflexivity|].
      rewrite (prefix_room pre cap ltac:(lia)) in Both. exact Both.
Qed.

(* Rerun check_under at its actual entry state. In particular a
   substitution exception cannot replace a return under a different
   allocator. Only storage failure can interrupt the rescheduled call. *)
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
  NativeKernelPublicBindings NativeKernelPublicTrace NativeKernelPublicExecution NativeKernelPublicSpace NativeKernelPublicFrames NativeCxxAllocationAgreement.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.

Lemma allocator_interruption : forall E f i args s t a u x,
  ends (kernel E i args) s (Returned t a) ->
  ends (kernel (scheduled E f) i args) s (Raised u x) ->
  only_allocation x /\ failure_of (scheduled E f) x.
Proof.
  intros E f i args s t a u x [d Run] [k Stop].
  pose proof (allocator_agreement E (scheduled E f) (fun _ => eq_refl) i args (d+k) s) as Pair.
  specialize (Stop (d+k) ltac:(lia)). rewrite (Run (d+k) ltac:(lia)), Stop in Pair.
  destruct Pair as [Eq|[No|Storage]]; [discriminate|contradiction|].
  split; [exact Storage|exact (failure_caused _ _ _ _ _ _ _ Stop Storage)].
Qed.

Definition under_args ctx l h q k lim :=
  [RLoc ctx; RLoc (at_cell l); RLoc (at_cell h); RLoc q; RLoc k; RLoc lim; RVal (VInt (KI 32) 0)].

Definition rescheduled_under E ctx l h q k lim V t a f :=
  wp (kernel (scheduled E f) (check_function "check_under" 0) (under_args ctx l h q k lim))
    (fun u b => u = t /\ b = a /\ passed b)
    (fun u x => S h <= next u /\ disturbed V l h u /\
      only_allocation x /\ failure_of (scheduled E f) x)
    (State V (S h)).

Lemma repeat_under : forall (under_ok : forall E, check_under_at E)
  E ds L ctx q k lim P e N l g h t a,
  inputs_live E ds L ctx q k lim P e N l g h ->
  prop_fits P -> fits_evid e ->
  ends (kernel E (check_function "check_under" 0) (under_args ctx l h q k lim))
    (State (evidence_frame N l g h 0) (S h)) (Returned t a) ->
  passed a ->
  forall f, rescheduled_under E ctx l h q k lim (evidence_frame N l g h 0) t a f.
Proof.
  intros under_ok E ds L ctx q k lim P e N l g h t a [Start [AQ [AK [Read [ProofRead _]]]]]
    Fit Ready Run Yes f.
  set (policy := scheduled E f).
  pose proof (under_ok policy ds L [] [] (RLoc ctx) l h (RLoc q) (RLoc k) (RLoc lim)
    0 P e _ _ Start Read Fit AQ ProofRead Ready AK ltac:(cbn; lia)) as Checked.
  destruct (wp_alike policy _ _ _ _ _ _
    (under_from_zero type_of_ok describe_kind_holds under_ok policy ctx (at_cell l) (at_cell h) q k lim)
    Checked) as [o [Stop Verdict]].
  exists o. split; [exact Stop|]. destruct o as [u b|u x| |]; try contradiction.
  - destruct (allocator_returns E policy _ _ _ _ _ _ _ (fun _ => eq_refl) Run Stop) as [<- <-].
    now repeat split.
  - destruct Verdict as [Time [Frame _]]. split; [exact Time|]. split; [exact Frame|].
    exact (allocator_interruption E f _ _ _ _ _ _ _ Run Stop).
Qed.

Local Opaque wp.

Definition reused_prefix E ds L ctx l h q k lim V ts Q e :=
  let P := quantified ts Q in
  let cap := binder_peak (native_of_prop P) in
  let p := input_slot 4 in
  wp (source_layers E ts p)
    (fun s _ =>
      nested_run E ds L [] [] (RLoc ctx) (RLoc lim) l h V (S h) ts cap 0 p q k Q e 0 5 s /\
      exists es, layer_events E 0 cap (length ts) 5 (next s) es /\
        reused E (prefix_schedule (S h) es) (S h) 0 cap (length ts) es /\
        wp (checker_layers E (prefix_schedule (S h) es) l ts q)
          (fun u _ => stacks_at E s u l h (scope_after ts []) [] cap 0) (fun _ _ => False) (State V (S h)))
    (fun s x =>
      stopped_at E l h ts [] [] cap 0 p q Q 5 V (S h) s x /\
      exists before T rest es, ts = before ++ T :: rest /\
        layer_events E 0 cap (S (length before)) 5 (next s) es /\
        reused E (prefix_schedule (S h) es) (S h) 0 cap (S (length before)) es /\
        wp (checker_layers E (prefix_schedule (S h) es) l ts q)
          (fun _ _ => False) (fun u y => same_allocation (Some x) (Some y) /\
            stacks_at E s u l h (scope_after before []) [] cap 0)
          (State V (S h)))
    (State (spare_heap cap P) 5).

Lemma prefix_room : forall ts cap, length ts <= cap -> capacity_after ts [] cap = cap.
Proof.
  intros ts cap Bound. unfold capacity_after, scope_after.
  rewrite app_nil_r, length_rev. now apply Nat.max_l.
Qed.

Lemma reuse_from_entry : forall E ds L ctx q k lim ts Q e N l g h,
  inputs_live E ds L ctx q k lim (quantified ts Q) (introductions ts e) N l g h ->
  prop_fits (quantified ts Q) -> fits_evid (introductions ts e) ->
  length ts <= S (max_term_depth L) ->
  reused_prefix E ds L ctx l h q k lim (evidence_frame N l g h 0) ts Q e.
Proof.
  intros E ds L ctx q k lim ts Q e N l g h [Start [AQ [AK [Read [ProofRead Live]]]]] Fit Ready Depth.
  set (P := quantified ts Q) in *. set (cap := binder_peak (native_of_prop P)) in *.
  assert (Size : length ts <= cap) by (unfold cap, P; rewrite prefix_peak; lia).
  assert (Space : fits_storage E binders cap).
  { exact (proj1 (proj1 Live 0 (Buffer l binders (types_of []) cap) eq_refl)). }
  destruct (spare_object cap P) as [Obj Parent].
  unfold reused_prefix.
  eapply wp_mono; [exact (nested_check E ds L [] [] (RLoc ctx) (RLoc lim) l h _ _ ts cap 0
    (input_slot 4) q k Q e 0 _ 5 Start (spare_below cap P) Live Obj AQ AK Parent Read ProofRead Fit Ready Depth)| |].
  - intros s r Run. split; [exact Run|]. destruct Run as [_ [_ [es [Trace Push]]]].
    exists es. split; [exact Trace|].
    split; [exact (retained_slots _ _ _ _ _ _ _ Trace Space Size _ _ (prefix_covers _ _))|].
    eapply wp_mono; [exact Push| |auto]. intros u _ [_ [Both _]].
    rewrite (prefix_room _ _ Size) in Both. exact Both.
  - intros s x Stop. split; [exact Stop|].
    destruct Stop as [_ (before & T & rest & es & W & Cut & Trace & _ & _ & _ & Both & Push)].
    assert (Room : S (length before) <= cap) by (rewrite Cut, length_app in Size; cbn in Size; lia).
    exists before, T, rest, es. split; [exact Cut|]. split; [exact Trace|].
    split; [exact (retained_slots _ _ _ _ _ _ _ Trace Space Room _ _ (prefix_covers _ _))|].
    eapply wp_mono; [exact (Push _ (prefix_covers _ _))|auto|].
    intros u y [-> Same]. split; [exact Same|].
    rewrite (prefix_room before cap ltac:(lia)) in Both. exact Both.
Qed.

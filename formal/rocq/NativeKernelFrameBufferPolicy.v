(* The validation call runs under the same schedule as both push
   sequences. A new allocation failure stops that execution. A return
   must be at the exact state used to place the second window, even
   when a speculative operand has read beyond the validation clock. *)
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
  NativeKernelFrameBufferJoined NativeKernelAllocationAgreement NativeKernelFrameBufferChoice.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.

Lemma schedule_validation : forall E ts old u
  (P : schedule -> state -> rv -> Prop) R X,
  (forall f, wp (validate_inner (scheduled E f) ts) R X u) ->
  (forall t a, R t a -> exists f, covers f 6 old /\ P f t a) ->
  exists f, covers f 6 old /\ wp (validate_inner (scheduled E f) ts) (P f) X u.
Proof.
  intros E ts old u P R X Total Pick.
  destruct (Total (prefix_schedule 6 old)) as [o [Initial H]].
  destruct o as [t a|t x| |]; try contradiction.
  - destruct (Pick t a H) as [f [Plan Continue]].
    exists f. split; [exact Plan|].
    destruct (Total f) as [o [Run Answer]]. exists o. split; [exact Run|].
    destruct o as [v b| | |]; try contradiction; [|exact Answer].
    unfold validate_inner in Initial, Run.
    destruct (allocator_returns (scheduled E (prefix_schedule 6 old)) (scheduled E f)
      _ _ _ _ _ _ _ (fun _ => eq_refl) Initial Run) as [<- <-].
    exact Continue.
  - exists (prefix_schedule 6 old). split; [apply prefix_covers|].
    exists (Raised t x). now split.
Qed.

Local Opaque wp.

Definition one_policy E ds rev L ts Q e :=
  let P := quantified ts Q in
  let V := fresh_checker ds rev L P (introductions ts e) in
  wp (source_layers E ts (input_slot 4))
    (fun s _ =>
      exists old f, layer_events E 0 0 (length ts) 5 (next s) old /\ covers f 6 old /\
        wp (checker_layers E f 0 ts (input_slot 4))
          (fun u _ => next u = 6 + length old /\
            stacks_at E s u 0 1 (scope_after ts []) [] (length ts) 0 /\
            wp (validate_inner (scheduled E f) ts)
              (fun t a => after_validation E ds rev L ts Q e old s t a f)
              (fun t x => next u <= next t /\ disturbed (memory u) 0 1 t /\ only_allocation x) u)
          (fun _ _ => False) (State V 6))
    (stopped_at E 0 1 ts [] [] 0 0 (input_slot 4) (input_slot 4) Q 5 V 6)
    (State (fresh_source P) 5).

Lemma replay_policy : forall (validate_ok : forall E, validate_at E) (under_ok : forall E, check_under_at E)
  E ds rev L ts Q e,
  context_fits ds -> limits_fit L -> (Z.of_nat (max_term_depth L) < 4294967295)%Z ->
  prop_fits (quantified ts Q) -> fits_evid (introductions ts e) ->
  admissible ts -> length ts <= S (max_term_depth L) ->
  one_policy E ds rev L ts Q e.
Proof.
  intros validate_ok under_ok E ds rev L ts Q e C D Limit Fit Ready Types Depth.
  destruct (inner_fits ts Q e Fit Ready) as [TG [FitQ _]].
  destruct (fresh_inputs ds rev L (quantified ts Q) (introductions ts e) C D Limit) as [B [Obj Start]].
  pose proof (fresh_stacks E ds rev L (quantified ts Q) (introductions ts e)) as Live.
  assert (Ctx : every ty_fits (scope_after ts [])).
  { unfold scope_after. rewrite app_nil_r. apply every_forall, Forall_rev, every_forall. exact TG. }
  assert (Away : away (RLoc (innermost ts (input_slot 4))) 0 1).
  { cbn [away]. rewrite inner_root. split; discriminate. }
  unfold one_policy.
  eapply wp_mono; [exact (descend E 0 1 ts [] 0 Q TG [] 0 _ 5 _ 6 (input_slot 4) (input_slot 4)
    B Live Obj ltac:(discriminate) ltac:(discriminate) eq_refl eq_refl)| |auto].
  intros s _ [Bound [_ [Original [old [W [Trace [Keep [Read [Both Run]]]]]]]]].
  pose proof (resume_state E ds L [] [] _ _ 0 1 _ 6 s W (6 + length old)
    (scope_after ts []) [] _ 0 Start ltac:(lia) (apart_preserved 0 1 [] [] _ _ Keep) Both Ctx I) as Inner.
  assert (Pick : exists f, covers f 6 old /\
    wp (validate_inner (scheduled E f) ts)
      (fun t a => after_validation E ds rev L ts Q e old s t a f)
      (fun t x => 6 + length old <= next t /\ disturbed W 0 1 t /\ only_allocation x)
      (State W (6 + length old))).
  { eapply schedule_validation.
    - intros f. exact (validate_ok (scheduled E f) ds L (scope_after ts []) [] (input_ref 2) 0 1
        (RLoc (innermost ts (input_slot 4))) (input_ref 3) (length ts) (native_of_prop Q) W (6 + length old)
        Inner Read (proj2 (prop_fits_iff Q) FitQ) Away ltac:(lia)).
    - intros t a [Later [Frame Verdict]].
      eapply choose_after_validation.
      eapply follow_validation; [exact under_ok|exact Run|exact Fit|exact Ready|exact Depth|exact Later|].
      eapply pop_validation; [exact Types|exact Original|exact Verdict|].
      eapply finish_calls; [exact Start|exact Bound| |exact Later|exact Keep|exact Both|exact Frame]. lia. }
  destruct Pick as [f [Plan Valid]].
  exists old, f. split; [exact Trace|]. split; [exact Plan|].
  eapply wp_mono; [exact (Run _ Plan)| |auto]. intros u _ ->. split; [reflexivity|].
  split; [rewrite (proj1 (prefix_capacity ts)) in Both; exact Both|exact Valid].
Qed.

(* The depth, the exact prefix and its admissibility come from the
   publication. The caller supplies no capacity or allocation trace. *)
Theorem published_policy : forall c after r v,
  callable c -> run c = Some (Returned after r) -> verdict_of r = Publishes v ->
  exists P ts Q e,
    v = enc_of_prop P /\ goal c = native_of_prop P /\
    peel P (evidence c) (S (max_term_depth (limits c))) = (ts, Q, e) /\
    P = quantified ts Q /\ evidence c = introductions ts e /\
    one_policy (machine c) (definitions c) (revision c) (limits c) ts Q e /\
    sound_goal c P.
Proof.
  intros c after r v Call Run Result.
  destruct (published_inputs check_under_holds c after r v Call Run Result)
    as (P & k & Value & Goal & (Ctx & Lim & Max & Fit & ProofTerm) & Decode & Good & Checked).
  destruct (peel P (evidence c) (S (max_term_depth (limits c)))) as [[ts Q] e] eqn:Prefix.
  destruct (peel_exact _ _ _ _ _ _ Prefix) as [Eq [Ev [Types Depth]]].
  exists P, ts, Q, e. split; [exact Value|]. split; [exact Goal|]. split; [exact Prefix|].
  split; [exact Eq|]. split; [exact Ev|]. split.
  - rewrite Eq in Fit. rewrite Ev in ProofTerm.
    exact (replay_policy (validate_spec type_of_ok describe_kind_holds) check_under_holds
      (machine c) _ (revision c) _ ts Q e Ctx Lim Max Fit ProofTerm Types Depth).
  - exact (checked_sound _ _ _ Call Goal Good Decode Checked).
Qed.

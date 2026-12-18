(* Carry the original operation numbers across a successful validation,
   its pops and clear. The proof checker starts at the counter returned
   by the validator. A refused or throwing validation cannot start it. *)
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
  NativeKernelFrameBufferPublication NativeKernelFrameBufferPasses NativeKernelFrameBufferReuse NativeKernelFrameBufferSecond.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel wp next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of repeat_pass.

Definition continue_validation E ds rev L ts Q e old W s t a :=
  let V := fresh_checker ds rev L (quantified ts Q) (introductions ts e) in
  let policy := scheduled E (prefix_schedule 6 old) in
  wp (pops (pop_source E) (length ts))
    (fun s' _ => next s' = next s /\
      wp (pops (pop_checker policy 0) (length ts))
        (fun t' _ => next t' = next t /\
          (refused a \/ (passed a /\
            wp (clear_source E)
              (fun v _ => v = s' /\ wp (clear_checker policy 0)
                (fun u _ => next u = next t' /\
                  ready_goal E ds rev L (quantified ts Q) (introductions ts e) (capacity_after ts [] 0) v u /\
                  repeat_pass E ds L V ts old W Q e v u)
                (fun _ _ => False) t')
              (fun _ _ => False) s')))
        (fun _ _ => False) t)
    (fun _ _ => False) s.

Lemma follow_validation : forall (under_ok : forall E, check_under_at E)
  E ds rev L ts Q e old W s t a,
  initial_checks E (fresh_checker ds rev L (quantified ts Q) (introductions ts e)) ts old W ->
  prop_fits (quantified ts Q) -> fits_evid (introductions ts e) -> length ts <= S (max_term_depth L) ->
  6 + length old <= next t ->
  validation_return E (scheduled E (prefix_schedule 6 old)) ds rev L ts Q (introductions ts e) s t a ->
  continue_validation E ds rev L ts Q e old W s t a.
Proof.
  intros under_ok E ds rev L ts Q e old W s t a First Fit Ready Depth Later Pop.
  unfold continue_validation. eapply wp_mono; [exact Pop| |auto].
  intros s' _ [Count Pops]. split; [exact Count|].
  eapply wp_mono; [exact Pops| |auto]. intros t' _ [Clock [_ Exit]].
  split; [exact Clock|]. destruct Exit as [No|[Yes Clear]]; [now left|].
  right. split; [exact Yes|]. eapply wp_mono; [exact Clear| |auto].
  intros v _ [Eq Reset]. split; [exact Eq|]. eapply wp_mono; [exact Reset| |auto].
  intros u _ [Time Start]. split; [exact Time|]. split; [exact Start|].
  eapply repeat_after_clear; [exact under_ok|exact First| |exact Fit|exact Ready|exact Depth|exact Start].
  now rewrite Time, Clock.
Qed.

Definition joined_passes E ds rev L ts Q e :=
  let P := quantified ts Q in
  let V := fresh_checker ds rev L P (introductions ts e) in
  wp (source_layers E ts (input_slot 4))
    (fun s _ =>
      exists old W, layer_events E 0 0 (length ts) 5 (next s) old /\
        initial_checks E V ts old W /\
        let f := prefix_schedule 6 old in
        let policy := scheduled E f in
        let u := State W (6 + length old) in
        stacks_at E s u 0 1 (scope_after ts []) [] (length ts) 0 /\
        wp (validate_inner policy ts)
          (continue_validation E ds rev L ts Q e old W s)
          (fun t x => next u <= next t /\ disturbed W 0 1 t /\ only_allocation x) u)
    (stopped_at E 0 1 ts [] [] 0 0 (input_slot 4) (input_slot 4) Q 5 V 6)
    (State (fresh_source P) 5).

Lemma replay_joined : forall (validate_ok : forall E, validate_at E) (under_ok : forall E, check_under_at E)
  E ds rev L ts Q e,
  context_fits ds -> limits_fit L -> (Z.of_nat (max_term_depth L) < 4294967295)%Z ->
  prop_fits (quantified ts Q) -> fits_evid (introductions ts e) ->
  admissible ts -> length ts <= S (max_term_depth L) ->
  joined_passes E ds rev L ts Q e.
Proof.
  intros validate_ok under_ok E ds rev L ts Q e C D Limit Fit Ready Types Depth.
  destruct (inner_fits ts Q e Fit Ready) as [TG [FitQ _]].
  destruct (fresh_inputs ds rev L (quantified ts Q) (introductions ts e) C D Limit) as [B [Obj Start]].
  pose proof (fresh_stacks E ds rev L (quantified ts Q) (introductions ts e)) as Live.
  assert (Ctx : every ty_fits (scope_after ts [])).
  { unfold scope_after. rewrite app_nil_r. apply every_forall, Forall_rev, every_forall. exact TG. }
  assert (Away : away (RLoc (innermost ts (input_slot 4))) 0 1).
  { cbn [away]. rewrite inner_root. split; discriminate. }
  unfold joined_passes.
  eapply wp_mono; [exact (descend E 0 1 ts [] 0 Q TG [] 0 _ 5 _ 6 (input_slot 4) (input_slot 4)
    B Live Obj ltac:(discriminate) ltac:(discriminate) eq_refl eq_refl)| |auto].
  intros s _ [Bound [_ [Original [old [W [Trace [Keep [Read [Both Run]]]]]]]]].
  exists old, W. split; [exact Trace|]. split; [exact Run|].
  split; [rewrite (proj1 (prefix_capacity ts)) in Both; exact Both|].
  pose proof (resume_state E ds L [] [] _ _ 0 1 _ 6 s W (6 + length old)
    (scope_after ts []) [] _ 0 Start ltac:(lia) (apart_preserved 0 1 [] [] _ _ Keep) Both Ctx I) as Inner.
  unfold validate_inner.
  eapply wp_mono; [exact (validate_ok _ ds L (scope_after ts []) [] (input_ref 2) 0 1
    (RLoc (innermost ts (input_slot 4))) (input_ref 3) (length ts) (native_of_prop Q) W (6 + length old)
    Inner Read (proj2 (prop_fits_iff Q) FitQ) Away ltac:(lia))| |auto].
  intros t a [Later [Frame Verdict]].
  eapply follow_validation; [exact under_ok|exact Run|exact Fit|exact Ready|exact Depth|exact Later|].
  eapply pop_validation; [exact Types|exact Original|exact Verdict|].
  eapply finish_calls; [exact Start|exact Bound| |exact Later|exact Keep|exact Both|exact Frame]. lia.
Qed.

(* The depth, the exact prefix and its admissibility come from the
   publication. The caller supplies no capacity or allocation trace. *)
Theorem published_history : forall c after r v,
  callable c -> run c = Some (Returned after r) -> verdict_of r = Publishes v ->
  exists P ts Q e,
    v = enc_of_prop P /\ goal c = native_of_prop P /\
    peel P (evidence c) (S (max_term_depth (limits c))) = (ts, Q, e) /\
    P = quantified ts Q /\ evidence c = introductions ts e /\
    joined_passes (machine c) (definitions c) (revision c) (limits c) ts Q e /\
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
    exact (replay_joined (validate_spec type_of_ok describe_kind_holds) check_under_holds
      (machine c) _ (revision c) _ ts Q e Ctx Lim Max Fit ProofTerm Types Depth).
  - exact (checked_sound _ _ _ Call Goal Good Decode Checked).
Qed.

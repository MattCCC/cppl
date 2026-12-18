(* A completed validation leaves an interval on the checker clock.
   Extend its schedule at the state reached by clear. The same schedule
   reproduces the first sequence of pushes and drives the second one. *)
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
  NativeKernelFrameBufferPublication NativeKernelFrameBufferPasses NativeKernelFrameBufferReuse.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel wp next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.

Definition initial_checks E V ts old W :=
  forall f, covers f 6 old ->
    wp (checker_layers E f 0 ts (input_slot 4))
      (fun u _ => u = State W (6 + length old)) (fun _ _ => False) (State V 6).

Definition joined_checks E V ts old W m k fresh :=
  let past := prefix_schedule 6 old in
  let f := extend_schedule past m fresh in
  two_windows E past 6 old m fresh /\
  wp (checker_layers E f 0 ts (input_slot 4))
    (fun u _ => u = State W (6 + length old)) (fun _ _ => False) (State V 6) /\
  reused E f m 0 (length ts) k fresh.

Lemma join_passes : forall E V ts old W m k fresh start stop,
  initial_checks E V ts old W -> 6 + length old <= m ->
  fits_storage E binders (length ts) -> k <= length ts ->
  layer_events E 0 (length ts) k start stop fresh ->
  joined_checks E V ts old W m k fresh.
Proof.
  intros E V ts old W m k fresh start stop First Later Fit Size Trace.
  pose proof (preserve_window E _ _ _ _ fresh (prefix_covers 6 old) Later) as Pair.
  split; [exact Pair|]. destruct Pair as [_ [Before [After _]]].
  split; [exact (First _ Before)|exact (retained_slots _ _ _ _ _ _ _ Trace Fit Size _ _ After)].
Qed.

Definition repeated_failure E V ts old W Q s t last x :=
  let p := input_slot 4 in
  let m := next t in
  exists before T rest es,
    ts = before ++ T :: rest /\
    layer_events E 0 (length ts) (S (length before)) (next s) (next last) es /\
    joined_checks E V ts old W m (S (length before)) es /\
    fetch (memory last) (innermost before p) = Some (enc_of_prop (PAll T (quantified rest Q))) /\
    let f := extend_schedule (prefix_schedule 6 old) m es in
    wp (checker_layers E f 0 ts p) (fun _ _ => False)
      (fun u e => next u = m + length es /\ same_allocation (Some x) (Some e) /\
        stacks_at E last u 0 1 (scope_after before []) [] (capacity_after before [] (length ts)) 0)
      t.

Definition repeated_success E ds L V ts old W Q e s t last :=
  let p := input_slot 4 in
  let m := next t in
  let G := scope_after ts [] in
  exists es, layer_events E 0 (length ts) (length ts) (next s) (next last) es /\
    joined_checks E V ts old W m (length ts) es /\
    let f := extend_schedule (prefix_schedule 6 old) m es in
    let policy := scheduled E f in
    wp (checker_layers E f 0 ts p)
      (fun u _ => next u = m + length es /\
        stacks_at E last u 0 1 G [] (length ts) 0 /\
        wp (next_check policy (input_ref 2) 0 1 (RLoc (innermost ts p)) (RLoc (innermost ts (input_slot 5)))
            (input_ref 3) (length ts))
          (fun v a => checked_under ds L [] [] (quantified ts Q) (introductions ts e) a /\
            resume_calls E policy ds L [] [] (input_ref 2) (input_ref 3) 0 1 (memory t) m ts (length ts) 0 last v)
          (fun v x => next u <= next v /\ disturbed (memory u) 0 1 v /\ substitution_fails x) u)
      (fun _ _ => False) t.

Definition repeat_pass E ds L V ts old W Q e s t :=
  wp (source_layers E ts (input_slot 4))
    (fun last _ => repeated_success E ds L V ts old W Q e s t last)
    (repeated_failure E V ts old W Q s t) s.

Lemma repeat_after_clear : forall (under_ok : forall E, check_under_at E)
  E ds rev L V ts old W Q e s t,
  initial_checks E V ts old W -> 6 + length old <= next t ->
  prop_fits (quantified ts Q) -> fits_evid (introductions ts e) ->
  length ts <= S (max_term_depth L) ->
  ready_goal E ds rev L (quantified ts Q) (introductions ts e) (capacity_after ts [] 0) s t ->
  repeat_pass E ds L V ts old W Q e s t.
Proof.
  intros under_ok E ds rev L V ts old W Q e [M n] [N m] First Later Fit ProofTerm Depth Ready.
  destruct (cleared_arguments _ _ _ _ _ _ _ _ _ Ready) as [Obj [Source [Goal ProofRead]]].
  destruct Ready as [_ [_ [Bound [Live [_ [_ Start]]]]]].
  rewrite (proj1 (prefix_capacity ts)) in Live.
  assert (Size : fits_storage E binders (length ts)).
  { exact (proj1 (proj1 Live 0 (Buffer 0 binders (types_of []) (length ts)) eq_refl)). }
  destruct (inner_fits ts Q e Fit ProofTerm) as [Types [FitQ FitE]].
  assert (Ctx : every ty_fits (scope_after ts [])).
  { unfold scope_after. rewrite app_nil_r. apply every_forall, Forall_rev, every_forall. exact Types. }
  assert (Safe : (Z.of_nat (length ts) < 4294967296)%Z).
  { pose proof Start as [_ [_ [_ [Limit _]]]]. lia. }
  assert (Away : forall z, z <> 0 -> z <> 1 -> away (RLoc (innermost ts (input_slot z))) 0 1).
  { intros z A B. cbn [away]. rewrite inner_root. now split. }
  unfold repeat_pass.
  eapply wp_mono; [exact (descend E 0 1 ts [] 0 Q Types [] (length ts) M n N m
    (input_slot 4) (input_slot 4) Bound Live Obj ltac:(discriminate) ltac:(discriminate) Source Goal)| |].
  - intros last _ [B [_ [_ [es [U [Trace [Keep [Read [Both Run]]]]]]]]].
    exists es. split; [exact Trace|].
    split; [exact (join_passes _ _ _ _ _ _ _ _ _ _ First Later Size (le_n _) Trace)|].
    eapply wp_mono; [exact (Run _ (extend_covers (prefix_schedule 6 old) m es))| |auto].
    intros u _ ->. split; [reflexivity|]. split; [rewrite (proj2 (prefix_capacity ts)) in Both; exact Both|].
    pose proof (apart_preserved 0 1 [] [] _ _ Keep) as K.
    pose proof (resume_state E ds L [] [] _ _ 0 1 N m last U (m + length es)
      (scope_after ts []) [] _ 0 Start ltac:(lia) K Both Ctx I) as Inner.
    pose proof (Away 5 ltac:(discriminate) ltac:(discriminate)) as EvidenceAway.
    pose proof (still_given _ _ _ _ _ _ K _ _ EvidenceAway (inner_proof ts _ _ _ ProofRead)) as Ev.
    eapply wp_mono; [exact (under_ok _ ds L (scope_after ts []) [] (input_ref 2) 0 1
      (RLoc (innermost ts (input_slot 4))) (RLoc (innermost ts (input_slot 5))) (input_ref 3)
      (length ts) Q e U (m + length es) Inner Read FitQ
      (Away 4 ltac:(discriminate) ltac:(discriminate)) Ev FitE EvidenceAway Safe)| |auto].
    intros v a [Clock [Frame Verdict]]. split; [exact (lift_checked ds L ts [] [] Q e a Verdict)|].
    eapply finish_calls; [exact Start|exact B| |exact Clock|exact Keep|exact Both|exact Frame]. apply Nat.le_add_r.
  - intros last x [_ [before [T [rest [es [U [Cut [Trace [_ [Read [_ [Both Run]]]]]]]]]]]].
    exists before, T, rest, es. split; [exact Cut|]. split; [exact Trace|].
    assert (Le : S (length before) <= length ts) by (rewrite Cut, length_app; cbn; lia).
    split; [exact (join_passes _ _ _ _ _ _ _ _ _ _ First Later Size Le Trace)|]. split; [exact Read|].
    eapply wp_mono; [exact (Run _ (extend_covers (prefix_schedule 6 old) m es))|auto|].
    intros u d [-> Same]. split; [reflexivity|now split].
Qed.

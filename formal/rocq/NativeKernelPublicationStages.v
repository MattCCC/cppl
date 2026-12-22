(* The successful guards, stack storage, schedule and constructor all use
   one tuple of parameter places, counters and generations. Neither the
   logical context nor the depth field of the request enters this proof. *)
From Stdlib Require Import String List Arith ZArith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxLogic NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelTrees NativeKernelInterface NativeKernelChecker
  NativeKernelCheckRefinement NativeKernelValidationSpace NativeKernelFrameBufferContext
  NativeKernelFrameBufferLayers NativeKernelFrameBufferNested NativeKernelFrameBufferPrefix
  NativeKernelFrameBufferPublication KernelEntry NativeObligations NativeKernelSoundness
  NativeKernelPublicTrace NativeKernelPublicExecution NativeKernelPublicSpace
  NativeKernelPublicFrames NativeKernelPublicReuse NativeKernelPublicTicks
  NativeKernelPublicValidator NativeKernelBinderTraversal NativeKernelCombinedBindings
  NativeKernelEvidenceClock NativeKernelEvidenceIntervals NativeKernelEvidenceRequests
  NativeKernelEvidencePasses NativeKernelStackCheckpoint NativeKernelStackReused
  NativeKernelAllocationReplay NativeKernelStackGuards NativeKernelStackTruth
  NativeKernelUniversalPublication NativeKernelArgumentOwners NativeKernelMemoryEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque kernel enc_of_prop enc_evid.

Definition construction c ctx q V last :=
  exists stop, S last <= stop /\
    ends (kernel (machine c) (acceptance_function "Acceptance::constructor" 1) [RLoc ctx; RLoc q])
      (State V (S last)) (Returned (State V stop)
        (RVal (VObj C_Acceptance [(F_proposition_, enc_prop (goal c));
          (F_revision, VShared (revision c)); (F_valid, VBool true)]))).

Definition stages c after r ts Q e :=
  let E := machine c in
  let P := quantified ts Q in
  let g := length (traversal P []) in
  let cap := binder_peak (goal c) in
  exists N l ctx q k lim m result gl ga last a,
    let h := S m in
    let V := evidence_frame N (S l) (S g) h 0 in
    let W := evidence_frame N (S l) gl h ga in
    let t := State W last in
    parameters (memory (before c)) (next (before c))
      (context_argument c) (goal_argument c) (evidence_argument c) (limits_argument c)
      (definitions c) (revision c) (goal c) (evidence c) (limits c) N l ctx q k lim /\
    S (S l) <= m /\ S h + 2 * length ts <= last /\
    validation_call E N (S l) ctx q lim g m result /\ passed result /\
    validation_projection E P N (S l) q g m /\
    (forall pick types, ends (evaluate_validation E pick types ctx (at_cell (S l)) q k lim)
      (State (local_frame N (S l) 0) (S (S l))) (Returned (State (local_frame N (S l) g) m) result)) /\
    inputs_live E (definitions c) (limits c) ctx q k lim P (introductions ts e) N (S l) (S g) h /\
    stack_checkpoint E (State (spare_heap cap P) 5) (State V (S h)) (S l) h [] [] cap 0 /\
    physical_reuse E (definitions c) (limits c) ctx (S l) h q k lim V ts Q e /\
    ends (kernel E (check_function "check_under" 0) (under_args ctx (S l) h q k lim))
      (State V (S h)) (Returned t a) /\ passed a /\
    (forall pick types, ends (evaluate_evidence E pick types ctx (at_cell (S l)) (at_cell h) q k lim)
      (State V (S h)) (Returned t a)) /\
    introduction_ticks E ts 0 (S h) last /\
    construction c ctx q W last /\
    counter_replay E N (S l) q g m last ts Q
      (fun f => replay_execution c after r f /\
        rescheduled_validation E N (S l) ctx q lim P g m result f /\
        rescheduled_under E ctx (S l) h q k lim V t a f).

Lemma trace_stages : forall c after r ts Q e,
  public_execution c -> (forall f, replay_execution c after r f) ->
  goal c = native_of_prop (quantified ts Q) -> evidence c = introductions ts e ->
  supported_call c (quantified ts Q) -> length ts <= S (max_term_depth (limits c)) ->
  stages c after r ts Q e.
Proof.
  intros c after r ts Q e Trace Repeat Goal Ev Supported Depth.
  pose proof (public_peak check_under_holds _ _ Trace Goal Supported) as Space.
  destruct Trace as (N & l & ctx & q & k & lim & Params &
    g & m & gl & ga & last & result & a & Time & Later & Validate & Good & Check & Pass & Build).
  pose proof (project_inputs check_under_holds _ _ Goal Supported _ _ _ _ _ _ _ _ _
    Params Validate Good) as Timing.
  pose proof (proj1 Timing) as Gen. subst g.
  set (g := length (traversal (quantified ts Q) [])) in *.
  exists N,l,ctx,q,k,lim,m,result,gl,ga,last,a.
  split;[exact Params|]. split;[exact Time|].
  destruct Params as (M0 & n0 & M1 & n1 & M2 & n2 & _ & _ & _ & _ & B & _ & A & G & K & H).
  destruct Supported as (C & D & Limit & Fit & Ready).
  rewrite Goal in G,Space. rewrite Ev in K,Ready.
  pose proof (live_arguments (machine c) _ _ _ _ _ _ _ (quantified ts Q) (introductions ts e)
    N (S l) (S g) (S m) (below_later _ _ _ B (Nat.le_succ_diag_r l)) ltac:(lia) C D Limit A G K H Space) as Live.
  pose proof (accepted_introductions check_under_holds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Live Fit Ready Check Pass) as Paid.
  split;[exact (ticks_bound _ _ _ _ _ Paid)|].
  split;[exact Validate|]. split;[exact Good|]. split;[exact Timing|]. split.
  { intros pick types. eapply interleaved_validation;[|discriminate|exact Validate].
    cbn [next memory]. apply below_cons;[eapply below_later;[exact B|lia]|lia]. }
  split;[exact Live|]. split.
  { rewrite Goal. apply checkpoint_live. exact (proj2 (proj2 (proj2 (proj2 (proj2 Live))))). }
  split.
  { apply reused_storage. exact (reuse_from_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live Fit Ready Depth). }
  split;[exact Check|]. split;[exact Pass|]. split.
  { intros pick types. eapply interleaved_evidence;[|discriminate|exact Check].
    exact (proj2 (evidence_extends (S l) N (S g) (S m) 0 (below_later _ _ _ B (Nat.le_succ_diag_r l)) ltac:(lia))). }
  split;[exact Paid|]. split;[exact Build|].
  eapply assign_both_passes;[exact (below_later _ _ _ B (Nat.le_succ_diag_r l))|exact G|exact Fit|exact Ready|exact Timing|exact Live|exact Paid|].
  intro f. split;[exact (Repeat f)|]. split.
  - exact (repeat_validator check_under_holds _ _ _ _ _ _ _ _ _ _ _ _ _ (below_later _ _ _ B (Nat.le_succ_diag_r l)) C D Limit A G H Fit Validate Good f).
  - exact (repeat_under check_under_holds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live Fit Ready Check Pass f).
Qed.

Definition staged_publication c t r v :=
  r = acceptance_value c /\ v = enc_prop (goal c) /\
  fits_storage (machine c) binders (binder_peak (goal c)) /\
  exists P k ts Q e, v = enc_of_prop P /\ goal c = native_of_prop P /\
    evidence c = native_of_evid k /\ replay_truth c P k /\
    peel P (evidence c) (S (max_term_depth (limits c))) = (ts,Q,e) /\
    P = quantified ts Q /\ evidence c = introductions ts e /\
    length ts <= S (max_term_depth (limits c)) /\
    length ts <= binder_peak (goal c) /\ stages c t r ts Q e.

Theorem returned_stages : forall c t r v,
  supplied c -> ends (public_entry c) (before c) (Returned t r) ->
  verdict_of r = Publishes v -> staged_publication c t r v.
Proof.
  intros c t r v Ready Done Pub.
  destruct (returned_guards _ _ _ _ Ready Done Pub) as [Trace Inputs].
  destruct (guards_to_truth _ _ Trace Inputs)
    as (_ & Space & P & k & ts & Q & e & Val & Goal & Evidence & Peel & Eq & Ev & _ & _ & Truth).
  destruct Inputs as (A & _ & _ & Input & Supported & _).
  assert (A = P) by (apply native_prop_injective;congruence). subst A.
  destruct (peel_exact _ _ _ _ _ _ Peel) as (_ & _ & _ & Depth).
  destruct Done as [d Hit].
  destruct (run_publication _ _ _ _ Ready (SourceDepth _ _ d (Hit d (le_n d))) Pub)
    as (_ & Result & Value & _).
  split;[exact Result|]. split;[exact Value|]. split;[exact Space|].
  exists P,k,ts,Q,e. split;[exact Val|]. split;[exact Goal|]. split;[exact Evidence|].
  split;[exact Truth|]. split;[exact Peel|]. split;[exact Eq|]. split;[exact Ev|].
  split;[exact Depth|]. split;[rewrite Goal,Eq,prefix_peak;lia|].
  rewrite Eq in Goal,Supported.
  exact (trace_stages c t r ts Q e Trace
    (resupplied_execution _ _ _ _ Ready (ex_intro _ d Hit) Pub) Goal Ev Supported Depth).
Qed.

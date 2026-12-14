(* Finite source-statement traces and the local-container lifetime at the
   check.cpp public boundary. The source parser and each statement operation
   are the existing NativePublicSource definitions. This is a represented
   object-lifetime proof, not correspondence to a particular standard library
   binary or a proof of arbitrary C++ source execution. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import Syntax Semantics Checker Certificate Linear NativeExecution
  NativeBudget NativeContainers NativeCheckerFrames NativeConfiguredCheck NativeAcceptance
  NativeLayoutInjectivity NativeRecursiveValue NativeRecursiveLifetime NativePublicSource NativeFrameSafety.
Import ListNotations.
Local Open Scope nat_scope.

Definition public_stops (r : option (outcome checker_stacks bool)) : Prop :=
  forall s, r <> Some (Returned s true).

Section PublicTrace.
Variable C : context.
Variable L : configured_limits.
Variable system_allowed : system -> bool.
Variable policy : frame_policy.
Variable P : prop.
Variable e : evid certificate.
Local Abbreviation instruction := (public_instruction C L system_allowed policy P e).
Local Abbreviation execute := (public_execute C L system_allowed policy P e).

(* Each constructor records an actual executed instruction. A rejection,
   exception, UB, termination or evaluator exhaustion stops the list. *)
Inductive public_trace : list public_stmt -> checker_stacks ->
    option (outcome checker_stacks bool) -> Prop :=
| TraceEnd : forall s, public_trace [] s (Some (Returned s true))
| TraceNext : forall stmt rest before middle result,
    instruction stmt before = Some (Returned middle true) ->
    public_trace rest middle result -> public_trace (stmt::rest) before result
| TraceStop : forall stmt rest before result,
    instruction stmt before = result -> public_stops result ->
    public_trace (stmt::rest) before result.

Theorem public_trace_sound : forall ss before result,
  public_trace ss before result -> execute ss before = result.
Proof.
  intros ss before result H. induction H as [s|stmt rest before middle result E T IH|stmt rest before result E Stop].
  - reflexivity.
  - cbn [public_execute]. unfold frame_then. now rewrite E.
  - cbn [public_execute]. unfold frame_then. rewrite E.
    destruct result as [[s [|]|s ex| |]|]; try reflexivity.
    exfalso. exact (Stop s eq_refl).
Qed.
Theorem public_trace_complete : forall ss before,
  public_trace ss before (execute ss before).
Proof.
  induction ss as [|stmt rest IH]; intros before.
  - constructor.
  - cbn [public_execute]. unfold frame_then.
    destruct (instruction stmt before) as [[middle [|]|middle ex| |]|] eqn:E.
    + eapply TraceNext; [exact E|apply IH].
    + eapply TraceStop; [exact E|intros s N; discriminate N].
    + eapply TraceStop; [exact E|intros s N; discriminate N].
    + eapply TraceStop; [exact E|intros s N; discriminate N].
    + eapply TraceStop; [exact E|intros s N; discriminate N].
    + eapply TraceStop; [exact E|intros s N; discriminate N].
Qed.
Theorem public_trace_exact : forall ss before result,
  public_trace ss before result <-> execute ss before = result.
Proof.
  split; [apply public_trace_sound|]. intros E. rewrite <- E. apply public_trace_complete.
Qed.
Theorem public_trace_deterministic : forall ss before r1 r2,
  public_trace ss before r1 -> public_trace ss before r2 -> r1 = r2.
Proof.
  intros ss before r1 r2 A B. apply public_trace_sound in A,B. congruence.
Qed.
Theorem public_trace_configured : forall result,
  public_trace public_statements empty_frames result <->
    configured_frame_check C L system_allowed policy P e = result.
Proof. intros. rewrite public_trace_exact, public_execute_configured. reflexivity. Qed.
End PublicTrace.

(* Destroy a vector object, including its backing buffer. The resulting
   retired record is only a witness of released storage, not a C++ object
   which can be used after destruction. The epoch changes even for an empty
   buffer. References and old end iterators cannot survive object lifetime. *)
Definition retired_vector {A} (v : vector_state A) : vector_state A :=
  {| vector_identity := vector_identity v;
     vector_epoch := S (vector_epoch v);
     vector_capacity := 0;
     vector_next_stamp := vector_next_stamp v;
     vector_entries := [] |}.
Lemma retired_vector_wf : forall A (v : vector_state A), vector_wf (retired_vector v).
Proof. intros. split; [apply Nat.le_refl|]. split; constructor. Qed.
Lemma retired_vector_values : forall A (v : vector_state A), vector_values (retired_vector v) = [].
Proof. reflexivity. Qed.
Lemma retired_vector_capacity : forall A (v : vector_state A), vector_capacity (retired_vector v) = 0.
Proof. reflexivity. Qed.
Theorem retired_vector_reference_invalid : forall A (v : vector_state A) r,
  vector_read_reference r (retired_vector v) = Undefined.
Proof.
  intros A v r. unfold vector_read_reference, retired_vector. simpl.
  destruct ((reference_vector r =? vector_identity v) && (reference_epoch r =? S (vector_epoch v)));
    [destruct (reference_index r)|]; reflexivity.
Qed.
Definition release_public_frames s := mkStacks
  (retired_vector (frame_locals s)) (retired_vector (frame_assumptions s)).
Theorem release_public_frames_empty : forall s,
  frames_wf (release_public_frames s) /\ local_values (release_public_frames s) = [] /\
  assumption_values (release_public_frames s) = [] /\
  vector_capacity (frame_locals (release_public_frames s)) = 0 /\
  vector_capacity (frame_assumptions (release_public_frames s)) = 0.
Proof.
  intros s. split; [split; apply retired_vector_wf|]. repeat split; reflexivity.
Qed.
Theorem release_public_frames_invalidates : forall s r,
  vector_read_reference r (frame_locals (release_public_frames s)) = Undefined /\
  vector_read_reference r (frame_assumptions (release_public_frames s)) = Undefined.
Proof. intros. split; apply retired_vector_reference_invalid. Qed.

(* Publish the returned value before the local vectors' scope ends. A thrown
   copy still unwinds these vectors. A substitution failure is caught at the
   function boundary only after the release; exhaustion and UB cannot be
   turned into a successful scope exit. This records the local-buffer effect,
   separately from the already-modeled caller heap and recursive value copy. *)
Definition public_release_witness (raw : option (outcome checker_stacks bool))
    (result : acceptance_result) : option checker_stacks :=
  match raw,result with
  | Some (Returned frames _), Some (Returned _ _)
  | Some (Returned frames _), Some (Raised _ _)
  | Some (Raised frames _), Some (Returned _ _)
  | Some (Raised frames _), Some (Raised _ _) => Some (release_public_frames frames)
  | _,_ => None end.
Definition public_scope_finish budget goal h raw :=
  let result := publish_acceptance budget goal h raw in
  (result, public_release_witness raw result).
Theorem public_scope_finish_result : forall budget goal h raw,
  fst (public_scope_finish budget goal h raw) = publish_acceptance budget goal h raw.
Proof. reflexivity. Qed.
Theorem public_scope_finish_release : forall budget goal h raw retired,
  snd (public_scope_finish budget goal h raw) = Some retired ->
  frames_wf retired /\ local_values retired = [] /\ assumption_values retired = [] /\
  vector_capacity (frame_locals retired) = 0 /\ vector_capacity (frame_assumptions retired) = 0.
Proof.
  intros budget goal h raw retired E. unfold public_scope_finish in E. cbn [snd] in E.
  destruct raw as [[frames b|frames ex| |]|]; try discriminate.
  - destruct (publish_acceptance budget goal h (Some (Returned frames b))) as [[after v|after ex| |]|];
      try discriminate; inversion E; subst; apply release_public_frames_empty.
  - destruct (publish_acceptance budget goal h (Some (Raised frames ex))) as [[after v|after ex'| |]|];
      try discriminate; inversion E; subst; apply release_public_frames_empty.
Qed.
Theorem public_scope_unwinds_substitution : forall budget goal h frames,
  public_scope_finish budget goal h (Some (Raised frames SubstitutionFailure)) =
    (Some (Returned h None), Some (release_public_frames frames)).
Proof. reflexivity. Qed.
Theorem public_scope_unwinds_allocation : forall budget goal h frames,
  public_scope_finish budget goal h (Some (Raised frames AllocationFailure)) =
    (Some (Raised h AllocationFailure), Some (release_public_frames frames)).
Proof. reflexivity. Qed.
Theorem public_scope_unwinds_copy_failure : forall budget goal h frames after ex,
  checked_recursive_copy budget goal h = Raised after ex ->
  public_scope_finish budget goal h (Some (Returned frames true)) =
    (Some (Raised after ex), Some (release_public_frames frames)).
Proof. intros. unfold public_scope_finish. rewrite (publication_copy_failure _ _ _ _ _ _ H). reflexivity. Qed.
Theorem public_scope_exhaustion : forall budget goal h,
  public_scope_finish budget goal h None = (None,None).
Proof. reflexivity. Qed.
Theorem public_scope_undefined : forall budget goal h,
  public_scope_finish budget goal h (Some Undefined) = (Some Undefined,None).
Proof. reflexivity. Qed.

(* Compose the recognized source trace, scope release and checked copy. The
   source and representation premises are explicit; no native-C++ execution
   refinement is assumed. The proof does not identify real STL allocations
   with these mathematical buffers. *)
Theorem public_trace_scope_acceptance : forall src (C : context) (M : model C)
    L system_allowed policy budget h goal evidence P e raw after copy retired accepted,
  compile_public_source src = Some public_statements ->
  public_trace C L system_allowed policy P e public_statements empty_frames raw ->
  configured_depth_admitted L = true ->
  (0 <= configured_steps L <= uint64_max)%Z -> recursive_heap_wf h ->
  read_live_tree h goal = Some (prop_layout P) -> read_live_tree h evidence = Some (evid_layout e) ->
  public_scope_finish budget goal h raw = (Some (Returned after (Some copy)),Some retired) ->
  read_live_tree after copy = Some (prop_layout accepted) ->
  accepted = P /\ holds (m_carrier C M) (m_interp C M) [] accepted /\
  frames_wf retired /\ local_values retired = [] /\ assumption_values retired = [].
Proof.
  intros src C M L system_allowed policy budget h goal evidence P e raw after copy retired accepted
    Source Trace Depth Budget Heap Goal Evidence Finish Read.
  apply public_trace_configured in Trace.
  assert (Pub : publish_acceptance budget goal h raw = Some (Returned after (Some copy))).
  { pose proof (f_equal fst Finish) as E. exact E. }
  assert (Run : execute_public_source src C L system_allowed policy budget h goal evidence P e =
      PublicExecuted (Some (Returned after (Some copy)))).
  { unfold execute_public_source. rewrite Source, Depth.
    apply live_matches_exact in Goal,Evidence. rewrite Goal,Evidence. cbn [andb].
    rewrite public_execute_configured, Trace, Pub. reflexivity. }
  pose proof (public_source_acceptance_sound src C M L system_allowed policy budget h goal evidence P e
    after copy accepted Budget Heap Run Read) as [Equal Sound].
  pose proof (f_equal snd Finish) as Release.
  change (snd (public_scope_finish budget goal h raw) = Some retired) in Release.
  apply public_scope_finish_release in Release as [W [LV [HV _]]]. auto.
Qed.

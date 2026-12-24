(* Recover the schedule from the validator invoked by check. Its
   projection must agree on both the final clock and the exact stack
   generation subsequently used by the clear operation. *)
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
  NativeKernelDepth KernelEntry NativeObligations NativeKernelSoundness NativeKernelGuardEntry NativeKernelAcceptance
  NativeKernelFrameBufferPublication NativeKernelFrameBufferPasses NativeKernelFrameBufferReuse NativeKernelFrameBufferSecond
  NativeKernelFrameBufferJoined NativeKernelAllocationAgreement NativeKernelFrameBufferChoice NativeKernelFrameBufferPolicy
  NativeKernelLogic NativeKernelValidation NativeKernelValidationSpace NativeKernelValidationPeak
  NativeKernelPublicBindings NativeKernelPublicTrace NativeKernelPublicExecution NativeKernelPublicSpace NativeKernelPublicFrames NativeCxxAllocationAgreement NativeKernelPublicReuse NativeKernelPublicCapacity
  NativeKernelBinderTraversal NativeKernelBinderWindows NativeKernelBinderHistory NativeKernelBinderBuffers NativeKernelBinderPublication
  NativeKernelValidationClock NativeKernelValidationTicks NativeKernelBinderTimed.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.

Definition validation_call E N l ctx q lim g m r :=
  ends (kernel E (check_function "validate_proposition" 0)
    [RLoc ctx; RLoc (at_cell l); RLoc q; RLoc lim; RVal (VInt (KI 32) 0)])
    (State (local_frame N l 0) (S l)) (Returned (State (local_frame N l g) m) r).

Definition validation_projection E P N l q g m :=
  g = length (traversal P []) /\
  issued E (native_of_prop P) 0 (S l) m /\
  timed E l q (traversal P []) (State (local_frame N l 0) (S l))
    (State (local_frame N l g) m).

Lemma validation_ticks : forall (under_ok : forall E, check_under_at E)
  E N l ctx q lim rev P ds L g m r,
  below l N -> context_fits ds -> limits_fit L ->
  (Z.of_nat (max_term_depth L) < 4294967295)%Z ->
  fetch N ctx = Some (enc_context ds rev) -> fetch N q = Some (enc_of_prop P) ->
  fetch N lim = Some (enc_limits L) -> prop_fits P ->
  validation_call E N l ctx q lim g m r -> passed r ->
  validation_projection E P N l q g m.
Proof.
  intros under_ok E N l ctx q lim rev P ds L g m r B C D Limit A G H Fit Run Passed.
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
  pose proof (validate_ticks type_of_ok describe_kind_holds E (native_of_prop P) ds L [] ctx l
    q lim 0 _ _ 0 Start Old (fetch_extends _ _ _ _ G Ext) (proj2 (prop_fits_iff P) Fit)
    Away ltac:(cbn; lia)) as Checked.
  destruct (wp_alike E _ _ _ _ _ _
    (validate_from_zero type_of_ok describe_kind_holds under_ok E ctx (at_cell l) q lim) Checked)
    as [o [[d Result] Verdict]].
  destruct Run as [j Run]. pose proof (Run (j+d) ltac:(lia)) as Eq.
  rewrite (Result (j+d) ltac:(lia)) in Eq. injection Eq as ->.
  destruct Verdict as [_ [gl [Frame [[_ [Gen Paid]]|[v [Refusal _]]]]]].
  2: destruct Passed as [w Yes]; congruence.
  cbn [memory local_frame update] in Frame. rewrite Nat.eqb_refl in Frame. injection Frame as ->.
  cbn [Nat.add] in Gen. split; [now rewrite change_count|]. split; [exact Paid|].
  pose proof (timed_traversal E P [] (enc_of_prop P) q l _ [] 0 (S l) m eq_refl
    (fetch_extends _ _ _ _ G Ext) ltac:(lia) Old Paid) as Timed.
  cbn [Nat.add local_frame update] in Timed. rewrite Nat.eqb_refl in Timed.
  now rewrite Gen.
Qed.

Definition projected c P :=
  forall N l w ctx q k lim g m r,
    parameters (memory (before c)) (next (before c))
      (context_argument c) (goal_argument c) (evidence_argument c) (limits_argument c)
      (definitions c) (revision c) (goal c) (evidence c) (limits c) N l ctx q k lim ->
    inspected (machine c) N (S l) w ctx q k lim ->
    validation_call (machine c) N w ctx q lim g m r -> passed r ->
    validation_projection (machine c) P N w q g m.

Lemma project_inputs : forall (under_ok : forall E, check_under_at E) c P,
  goal c = native_of_prop P -> supported_call c P -> projected c P.
Proof.
  intros under_ok c P Goal (C & D & Limit & Fit & _) N l w ctx q k lim g m r
    (M0 & n0 & M1 & n1 & M2 & n2 & _ & _ & _ & _ & B & _ & A & G & _ & H) Inspected Validate Good.
  rewrite Goal in G.
  exact (validation_ticks under_ok _ _ _ _ _ _ _ _ _ _ _ _ _ (below_later _ _ _ B (Nat.lt_le_incl _ _ (proj1 Inspected)))
    C D Limit A G H Fit Validate Good).
Qed.

Definition guard_timing c P :=
  exists N l w ctx q k lim m r gl ga last a,
    let g := length (traversal P []) in
    parameters (memory (before c)) (next (before c))
      (context_argument c) (goal_argument c) (evidence_argument c) (limits_argument c)
      (definitions c) (revision c) (goal c) (evidence c) (limits c) N l ctx q k lim /\
    inspected (machine c) N (S l) w ctx q k lim /\
    validation_call (machine c) N w ctx q lim g m r /\ passed r /\
    validation_projection (machine c) P N w q g m /\
    ends (kernel (machine c) (check_function "check_under" 0) (under_args ctx w (S m) q k lim))
      (State (evidence_frame N w (S g) (S m) 0) (S (S m)))
      (Returned (State (evidence_frame N w gl (S m) ga) last) a) /\ passed a.

Lemma projection_issued : forall c P ts Q e, projected c P -> buffer_execution c ts Q e ->
  guard_timing c P.
Proof.
  intros c P ts Q e Project
    (N & l & w & ctx & q & k & lim & g & m & r & gl & ga & last & a &
     Params & Inspected & Validate & Good & Check & Pass & _).
  pose proof (Project _ _ _ _ _ _ _ _ _ _ Params Inspected Validate Good) as Timing.
  pose proof (proj1 Timing) as Eq. subst g. exists N, l, w, ctx, q, k, lim, m, r, gl, ga, last, a.
  exact (conj Params (conj Inspected (conj Validate (conj Good (conj Timing (conj Check Pass)))))).
Qed.

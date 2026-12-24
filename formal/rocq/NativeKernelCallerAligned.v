From Stdlib Require Import String List ZArith Lia.
From CppL Require Import Syntax Typing Certificate Checker Linear LinearCanonical CheckedSubstitution
  NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelValues NativeKernelTrees NativeKernelInterface NativeKernelFrameBuffer
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory NativeKernelFrameBufferIsolation
  NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence NativeKernelFrameBufferShared
  NativeKernelFrameBufferContext NativeKernelFrameBufferExternal NativeKernelFrameBufferViews
  NativeKernelFactObjects NativeKernelFactActions NativeKernelFactSequence NativeKernelFactHistory
  NativeKernelFactRange NativeKernelFactReplay NativeKernelEvidence NativeKernelChecker NativeKernelCheckLin
  NativeKernelFactEvidence NativeKernelFactSystem NativeKernelLinearSystemMain
  NativeKernelFactLifetime NativeKernelFactConsumption NativeKernelFrameBufferCheck
  NativeKernelFactProjection NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend NativeKernelFactLayout
  NativeKernelFactTeardown NativeKernelFactScope NativeKernelPropositions NativeKernelLogic.
From CppL Require NativeKernelContainerFailures.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


From CppL Require Import NativeKernelFactFrames NativeKernelFactChecks.

From CppL Require Import NativeKernelCallerStorage NativeKernelFactLoop.

From CppL Require Import NativeKernelCallerSteps.

From CppL Require Import NativeKernelCallerLoop NativeKernelFactBranch.

From CppL Require Import NativeKernelCallerFinish.

From CppL Require Import NativeKernelCallerScope NativeKernelFactRoot NativeKernelGuardEntry
  NativeKernelAcceptance NativeKernelPublicBindings NativeKernelPublicTrace
  NativeKernelValidation NativeKernelRepresentation NativeKernelRefutes
  KernelEntry NativeObligations NativeKernelSoundness NativeKernelFrameBufferPublication.

From CppL Require Import NativeKernelCheckRefinement NativeKernelPublicExecution NativeKernelDepth.

From CppL Require Import NativeKernelCallerEntry.

From CppL Require Import NativeKernelCallerPublic NativeKernelCallerTrace.

(* Both guards run from exactly the same state, including the
   generation after clear() and the allocation index after validation.
   The cell of the locals is w, where the block of the guard ended.
   The projection may still hit a storage exception or refuse. *)
Definition fixed_guard c N l w ctx q proof lim g m v t result :=
  let E := machine c in
  let a := context_argument c in let b := goal_argument c in
  let u := evidence_argument c in let d := limits_argument c in
  let M := memory (before c) in let n := next (before c) in
    parameters M n a b u d (definitions c) (revision c) (goal c) (evidence c)
      (limits c) N l ctx q proof lim /\
    inspected E N (S l) w ctx q proof lim /\
    S w <= m /\
    ends (kernel E (check_function "validate_proposition" 0)
      [RLoc ctx; RLoc (at_cell w); RLoc q; RLoc lim; RVal (VInt (KI 32) 0)])
      (State (local_frame N w 0) (S w))
      (Returned (State (local_frame N w g) m) (RVal (VExp RUnit (RClass C_Rejection) true v))) /\
    ends (kernel E (check_function "check_under" 0)
      [RLoc ctx; RLoc (at_cell w); RLoc (at_cell (S m)); RLoc q; RLoc proof; RLoc lim; RVal (VInt (KI 32) 0)])
      (guard_state N w g m) (Returned t result) /\ passed result /\
    pure (linear_arguments E a b u d) M n
      (guard_return E N w ctx q proof lim g m) (guard_raise E N w ctx q proof lim g m).

Definition common_guard c := exists N l w ctx q proof lim g m v t result,
  fixed_guard c N l w ctx q proof lim g m v t result.

Lemma replay_linear_guard : forall c P fs k,
  callable c -> public_execution c -> supported_call c P ->
  goal c = native_of_prop P -> evidence c = NELin fs k ->
  validate_at (machine c) -> check_under_at (machine c) ->
  arithmetic_with_empty -> refutes_refines ->
  common_guard c.
Proof.
  intros c P fs k (B & _ & A & G & K & D & _)
    (N & l & w & ctx & q & proof & lim & Params & Inspected &
     g & m & gl & ga & last & r & result & Later & _ & Valid & [v ->] & Check & Pass & _)
    (C & L & Bound & FP & Fit) Goal Evidence Validate Under System Refute.
  pose proof Params as (M0 & n0 & M1 & n1 & M2 & n2 & _ & _ & _ & _ & Below & _ &
    Context & ReadG & ReadE & Limits).
  apply (below_later _ w) in Below; [|exact (Nat.lt_le_incl _ _ (proj1 Inspected))].
  unfold common_guard. exists N,l,w,ctx,q,proof,lim,g,m,v,
    (State (evidence_frame N w gl (S m) ga) last),result.
  unfold fixed_guard. split; [exact Params|]. split; [exact Inspected|]. split; [exact Later|]. split; [exact Valid|].
  split; [exact Check|]. split; [exact Pass|].
  destruct (before c) as [M n] eqn:Initial. cbn [memory next] in B, Params |- *.
  eapply replay_bindings; [exact B|exact A|exact G|exact K|exact D|exact Params|].
  rewrite Goal in ReadG. rewrite Evidence in ReadE, Fit.
  destruct (public_place _ _ _ _ g _ Below Later ReadG) as [Q AQ].
  destruct (public_place _ _ _ _ g _ Below Later ReadE) as [Ev AE].
  eapply after_validation with (ds := definitions c) (P := P) (fs := fs) (k := k);
    [exact Limits|exact Bound|exact Inspected|exact Later|exact Valid|].
  exact (linear_at_caller (machine c) Validate Under System Refute (definitions c)
    (limits c) [] [] (RLoc ctx) w (S m) P fs k _ (S (S m)) q proof lim 0
    (public_stacks _ _ _ _ _ _ _ g _ Below C L Bound Context Limits Later)
    Fit FP Q AQ Ev AE).
Qed.

Theorem published_linear_guard : forall c after r v fs k,
  callable c -> evidence c = NELin fs k -> run c = Some (Returned after r) ->
  verdict_of r = Publishes v -> common_guard c.
Proof.
  intros c after r v fs k Call Ev Run Verdict.
  destruct (published_inputs check_under_holds c after r v Call Run Verdict)
    as (P & a & _ & Goal & Support & _).
  assert (Trace : public_execution c).
  { eapply extract_execution; [exact check_under_holds|exact Call| |exact Verdict].
    exists (depth c). intros d Le. exact (kernel_deeper _ _ _ _ _ d _ Le Run). }
  exact (replay_linear_guard c P fs k Call Trace Support Goal Ev
    (validate_spec type_of_ok describe_kind_holds _) (check_under_holds _)
    (arithmetic_system_ranges type_of_ok normalizer values_at_all_levels truth_holds) refutes_spec).
Qed.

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

From CppL Require Import NativeKernelCallerScope NativeKernelFactRoot NativeKernelGuardWalks NativeKernelGuardEntry
  NativeKernelAcceptance NativeKernelPublicBindings NativeKernelPublicTrace
  NativeKernelValidation NativeKernelRepresentation NativeKernelRefutes
  KernelEntry NativeObligations NativeKernelSoundness NativeKernelFrameBufferPublication.

From CppL Require Import NativeKernelCheckRefinement NativeKernelPublicExecution NativeKernelDepth.

From CppL Require Import NativeKernelCallerEntry.

From CppL Require Import NativeKernelCallerPublic NativeKernelCallerTrace NativeKernelCallerAligned
  NativeKernelAllocationAgreement NativeKernelAllocationReplay.
From CppL Require NativeCxxAllocationAgreement NativeCxxAllocationProgram.

Lemma same_parameters : forall M n a b c d ds rev P e L N l ctx q k lim V j cx u v h,
  parameters M n a b c d ds rev P e L N l ctx q k lim ->
  parameters M n a b c d ds rev P e L V j cx u v h ->
  V = N /\ j = l /\ cx = ctx /\ u = q /\ v = k /\ h = lim.
Proof.
  intros * (M0 & n0 & M1 & n1 & M2 & n2 & A & G & K & D & _)
    (V0 & j0 & V1 & j1 & V2 & j2 & A' & G' & K' & D' & _).
  destruct (same_binding _ _ _ _ _ _ _ _ _ _ A A') as [-> [-> ->]].
  destruct (same_binding _ _ _ _ _ _ _ _ _ _ G G') as [-> [-> ->]].
  destruct (same_binding _ _ _ _ _ _ _ _ _ _ K K') as [-> [-> ->]].
  destruct (same_binding _ _ _ _ _ _ _ _ _ _ D D') as [-> [-> ->]]. now repeat split.
Qed.

(* The block of the guard asks for the same storage under every allocator:
   where it ends, it ends at one number. *)
Lemma guard_escapes : NativeCxxAllocationProgram.escapes_stmt guard_block = true.
Proof. vm_compute. reflexivity. Qed.

Lemma same_inspection : forall E F M n w w' c p e l,
  (forall i, turn F i = turn E i) ->
  inspected E M n w c p e l -> inspected F M n w' c p e l -> w' = w.
Proof.
  intros E F M n w w' c p e l Turns [_ Run] [_ Run'].
  assert (Names : forall d, NativeCxxAllocationProgram.same_names d (arguments c p e l) (arguments c p e l)).
  { intro d. unfold arguments. repeat constructor. }
  destruct (NativeCxxAllocationAgreement.successful_agreement _ _ _ _ _ _ _ _
    (fun d => NativeCxxAllocationProgram.execution_agreement E F Turns d kernel_names kernel_global kernel_layout kernel_tables
      (kernel E) (kernel F) (fun i args => allocator_agreement E F Turns i args d)
      guard_block check_scope check_kind _ _ guard_escapes (Names d)) Run Run') as [Same _].
  now injection Same.
Qed.

(* Rescheduling storage can interrupt an execution. Whenever the
   public entry returns, it reaches the same two calls with the same
   bindings, clock, generations, final objects and results. *)
Lemma same_guard : forall c N l w ctx q proof lim g m v t result f,
  fixed_guard c N l w ctx q proof lim g m v t result ->
  common_guard (scheduled_call c f) ->
  fixed_guard (scheduled_call c f) N l w ctx q proof lim g m v t result.
Proof.
  intros * (Params & Inspected & Le & Valid & Check & Pass & Tail)
    (V & j & w' & cx & u & k & h & g' & m' & v' & t' & r' & Other).
  pose proof Other as (Params' & Inspected' & Le' & Valid' & Check' & Pass' & Tail').
  destruct (same_parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Params Params') as [-> [-> [-> [-> [-> ->]]]]].
  pose proof (same_inspection (machine c) (scheduled (machine c) f)
    _ _ _ _ _ _ _ _ (fun _ => eq_refl) Inspected Inspected') as ->.
  destruct (allocator_returns (machine c) (scheduled (machine c) f)
    _ _ _ _ _ _ _ (fun _ => eq_refl) Valid Valid') as [Time Value].
  unfold local_frame in Time. injection Time as Gen Clock. injection Value as Result.
  subst g' m' v'.
  destruct (allocator_returns (machine c) (scheduled (machine c) f)
    _ _ _ _ _ _ _ (fun _ => eq_refl) Check Check') as [-> ->].
  exact Other.
Qed.

Definition stable_guard c after r :=
  exists N l w ctx q proof lim g m v t result,
    fixed_guard c N l w ctx q proof lim g m v t result /\
    forall f, wp (entry_on c f)
      (fun s a => s = after /\ a = r /\ caller_intact c s /\
        fixed_guard (scheduled_call c f) N l w ctx q proof lim g m v t result)
      (fun s x => caller_intact c s /\ only_allocation x /\ failure_of (scheduled (machine c) f) x)
      (before c).

Theorem published_linear_policies : forall c after r v fs k,
  callable c -> evidence c = NELin fs k -> run c = Some (Returned after r) ->
  verdict_of r = Publishes v -> stable_guard c after r.
Proof.
  intros c after r v fs k Call Ev Run Verdict.
  destruct (published_linear_guard c after r v fs k Call Ev Run Verdict)
    as (N & l & w & ctx & q & proof & lim & g & m & x & t & result & Fix).
  exists N,l,w,ctx,q,proof,lim,g,m,x,t,result. split; [exact Fix|].
  destruct (published_inputs check_under_holds c after r v Call Run Verdict)
    as (P & a & _ & Goal & Support & _).
  intros f. eapply wp_mono;
    [exact (replay_passed check_under_holds c after r v f Call Run Verdict)| |auto].
  intros s b [-> [-> [Keep Trace]]]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact Keep|]. apply same_guard; [exact Fix|].
  exact (replay_linear_guard (scheduled_call c f) P fs k (scheduled_callable _ _ Call) Trace
    Support Goal Ev (validate_spec type_of_ok describe_kind_holds _) (check_under_holds _)
    (arithmetic_system_ranges type_of_ok normalizer values_at_all_levels truth_holds) refutes_spec).
Qed.

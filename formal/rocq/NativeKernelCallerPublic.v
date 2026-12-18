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

From CppL Require Import NativeKernelCallerScope NativeKernelFactRoot
  NativeKernelAcceptance NativeKernelPublicBindings NativeKernelPublicTrace
  NativeKernelValidation NativeKernelRepresentation NativeKernelRefutes
  KernelEntry NativeObligations NativeKernelSoundness NativeKernelFrameBufferPublication.

From CppL Require Import NativeKernelCheckRefinement NativeKernelPublicExecution NativeKernelDepth.

From CppL Require Import NativeKernelCallerEntry.

Definition linear_arguments E a b c d :=
  bind_reference E kernel_layout (RClass C_Context) a (fun ctx =>
  bind_reference E kernel_layout (RClass C_Proposition) b (fun goal =>
  bind_reference E kernel_layout (RClass C_ProofTerm) c (fun proof =>
  bind_reference E kernel_layout (RClass C_CoreLimits) d (fun lim =>
    bound_linear E ctx goal proof lim)))).

Definition linear_public c :=
  catching (linear_arguments (machine c) (context_argument c) (goal_argument c)
    (evidence_argument c) (limits_argument c))
    (fun e => match e with
      | SubstitutionFailure | InvalidBoxFailure => Some (ret false)
      | _ => None
      end).

Lemma linear_parameters : forall E ds rev L P fs k a b c d M n,
  below n M -> context_fits ds -> limits_fit L -> fits_prop P -> fits_evid (NELin fs k) ->
  argument_is (State M n) (enc_context ds rev) a ->
  argument_is (State M n) (enc_prop P) b ->
  argument_is (State M n) (enc_evid (NELin fs k)) c ->
  argument_is (State M n) (enc_limits L) d ->
  pure (linear_arguments E a b c d) M n (justified ds L P fs k) linear_exception.
Proof.
  intros * B C D FP Fit Ga Gb Gc Gd.
  unfold linear_arguments. eapply public_binding;
    [exact B|exact Ga|reflexivity|right; reflexivity|]. intros M0 p0 n0 B0 L0 X0 F0 Bind0.
  eapply public_binding;
    [exact B0|eapply argument_later; [exact Gb|exact X0]|reflexivity|right; reflexivity|].
  intros M1 p1 n1 B1 L1 X1 F1 Bind1.
  eapply public_binding;
    [exact B1|eapply argument_later; [exact Gc|extends_tac]|reflexivity|right; reflexivity|].
  intros M2 p2 n2 B2 L2 X2 F2 Bind2.
  eapply public_binding;
    [exact B2|eapply argument_later; [exact Gd|extends_tac]|reflexivity|right; reflexivity|].
  intros M3 p3 n3 B3 L3 X3 F3 Bind3.
  eapply (run_bound_linear E (validate_spec type_of_ok describe_kind_holds _) (check_under_holds _)
    (validate_alone type_of_ok describe_kind_holds _)
    (validate_from_zero type_of_ok describe_kind_holds check_under_holds _)
    (arithmetic_system_ranges type_of_ok normalizer values_at_all_levels truth_holds) refutes_spec
    ds rev L P fs k M3 n3 p0 p1 p2 p3 B3 C D FP Fit).
  - eapply fetch_extends; [exact F0|extends_tac].
  - eapply fetch_extends; [exact F1|extends_tac].
  - eapply fetch_extends; [exact F2|exact X3].
  - exact F3.
Qed.

(* No publication, decoded goal, validated facts, empty initial heap or
   separation of caller arguments is assumed. The only fresh cells
   are the ones allocated by this execution. *)
Theorem linear_public_sound : forall c fs k,
  callable c -> evidence c = NELin fs k ->
  wp (linear_public c)
    (returns (memory (before c)) (next (before c))
      (fun ok => ok = true -> exists P, goal c = native_of_prop P /\ sound_goal c P))
    (returns (memory (before c)) (next (before c)) only_allocation) (before c).
Proof.
  intros c fs k Call Ev. pose proof Call as (B & _ & A & G & K & D & R1 & R2 & R3 & R4).
  apply lies_representable, context_member_fits in R1. apply lies_representable, prop_fits' in R2.
  apply lies_representable, evidence_fits in R3. apply lies_representable, limits_member_fit in R4.
  rewrite Ev in R3, K. unfold linear_public. apply wp_catching.
  destruct (before c) as [M n] eqn:Initial. cbn [memory next] in *.
  eapply wp_mono;
    [exact (linear_parameters (machine c) _ _ _ _ _ _ _ _ _ _ M n B R1 R4 R2 R3 A G K D)| |].
  - intros s ok [Mem [Time Answer]]. split; [exact Mem|]. split; [exact Time|].
    intros Yes. destruct (Answer Yes) as (P & ev & Goal & Good & Decode & Check).
    exists P. split; [exact Goal|]. eapply checked_sound;
      [exact Call|exact Goal|exact Good|rewrite Ev; exact Decode|exact Check].
  - intros s e [Mem [Time [Alloc| ->]]].
    + destruct e; try discriminate Alloc; exact (conj Mem (conj Time Alloc)).
    + apply wp_ret. split; [exact Mem|]. split; [exact Time|intros Bad; discriminate].
Qed.

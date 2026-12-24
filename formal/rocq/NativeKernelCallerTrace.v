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

From CppL Require Import NativeKernelCallerEntry NativeKernelCallerPublic.

(* The bindings recovered from a successful public check are unique.
   Consequently a continuation about those exact places also holds
   of the execution that binds the four arguments again. *)
Lemma same_binding : forall r v M n N l p V j q,
  binding_at r v M n N l p -> binding_at r v M n V j q ->
  V = N /\ j = l /\ q = p.
Proof. intros [w|a|a] *; cbn [binding_at]; intuition congruence. Qed.

Lemma replay_bindings : forall E ds rev L P e a b c d M n N l ctx goal proof lim Good Bad,
  below n M ->
  argument_is (State M n) (enc_context ds rev) a ->
  argument_is (State M n) (enc_prop P) b ->
  argument_is (State M n) (enc_evid e) c ->
  argument_is (State M n) (enc_limits L) d ->
  parameters M n a b c d ds rev P e L N l ctx goal proof lim ->
  pure (bound_linear E ctx goal proof lim) N l Good Bad ->
  pure (linear_arguments E a b c d) M n Good Bad.
Proof.
  intros * B Ga Gb Gc Gd (M0 & n0 & M1 & n1 & M2 & n2 & A & G & K & D & _) Tail.
  unfold linear_arguments. eapply public_binding;
    [exact B|exact Ga|reflexivity|right; reflexivity|]. intros V q j B0 L0 X0 F0 Bind.
  destruct (same_binding _ _ _ _ _ _ _ _ _ _ A Bind) as [-> [-> ->]]. clear Bind.
  eapply public_binding;
    [exact B0|eapply argument_later; [exact Gb|exact X0]|reflexivity|right; reflexivity|].
  intros V q j B1 L1 X1 F1 Bind.
  destruct (same_binding _ _ _ _ _ _ _ _ _ _ G Bind) as [-> [-> ->]]. clear Bind.
  eapply public_binding;
    [exact B1|eapply argument_later; [exact Gc|extends_tac]|reflexivity|right; reflexivity|].
  intros V q j B2 L2 X2 F2 Bind.
  destruct (same_binding _ _ _ _ _ _ _ _ _ _ K Bind) as [-> [-> ->]]. clear Bind.
  eapply public_binding;
    [exact B2|eapply argument_later; [exact Gd|extends_tac]|reflexivity|right; reflexivity|].
  intros V q j B3 L3 X3 F3 Bind.
  destruct (same_binding _ _ _ _ _ _ _ _ _ _ D Bind) as [-> [-> ->]]. exact Tail.
Qed.

(* The same run of validate_proposition fixes the actual counter m
   and locals generation g. The scoped result consumes one cell,
   then clear advances g, and the empty assumptions start at S m. *)
Definition guard_state N l g m :=
  State (evidence_frame N l (S g) (S m) 0) (S (S m)).

Definition from_guard E l ctx goal proof lim m :=
  run_linear_at E (RLoc ctx) l (S m) goal proof lim 0.

Definition guard_return E N l ctx goal proof lim g m bit :=
  exists V, ends (from_guard E l ctx goal proof lim m) (guard_state N l g m)
    (Returned V bit) /\ framed (evidence_frame N l (S g) (S m) 0) l (S m) (locals_value []) (premises_value []) V.

Definition guard_raise E N l ctx goal proof lim g m x :=
  exists V, ends (from_guard E l ctx goal proof lim m) (guard_state N l g m)
    (Raised V x) /\ linear_exception x.

Lemma after_validation : forall E ds L P fs k N l w ctx goal proof lim g m v,
  fetch N lim = Some (enc_limits L) -> (Z.of_nat (max_term_depth L) < 4294967295)%Z ->
  inspected E N (S l) w ctx goal proof lim -> S w <= m ->
  ends (kernel E (check_function "validate_proposition" 0)
     [RLoc ctx; RLoc (at_cell w); RLoc goal; RLoc lim; RVal (VInt (KI 32) 0)])
    (State (local_frame N w 0) (S w))
    (Returned (State (local_frame N w g) m) (RVal (VExp RUnit (RClass C_Rejection) true v))) ->
  wp (from_guard E w ctx goal proof lim m)
    (framed_post (evidence_frame N w (S g) (S m) 0) (S (S m)) w (S m)
      (locals_value []) (premises_value []) (confirmed ds L [] [] P fs k))
    (disturbed_post (evidence_frame N w (S g) (S m) 0) (S (S m)) w (S m) linear_exception)
    (guard_state N w g m) ->
  pure (bound_linear E ctx goal proof lim) N l
    (guard_return E N w ctx goal proof lim g m) (guard_raise E N w ctx goal proof lim g m).
Proof.
  intros * Read Bound [Lw Passes] Le Valid [o [Run Answer]].
  unfold bound_linear. apply pure_group_tick.
  unfold pure. apply wp_chain. eapply wp_load;
    [exact (fetch_member _ _ F_max_term_depth _ (V_index (max_term_depth L)) Read eq_refl)|reflexivity|].
  cbv beta iota. rewrite (proj2 (Z.ltb_lt _ _) Bound). apply wp_chain.
  eexists. split; [exact Passes|]. cbv beta iota. unfold bound_rest. apply wp_cell. apply wp_chain.
  eexists. split; [exact Valid|]. cbv beta iota.
  apply wp_chain. eapply wp_mono; [exact (local_result_spec _ _ _ _ _ _)| |intros ? ? []].
  intros t ok [-> ->]. apply wp_chain. eapply wp_mono;
    [exact (vector_clear_spec E kernel_layout (local_frame N w g) (S m) w g (RClass C_Type) []
      (lookup_cons_eq _ _ _))| |intros ? ? []].
  intros s r [_ ->]. unfold local_frame. cbn [update]. rewrite Nat.eqb_refl. apply wp_cell.
  exists o. split; [exact Run|]. destruct o as [[V j] bit|[V j] x| |]; try contradiction.
  - destruct Answer as [Time [(gl & ga & Eq) Check]].
    assert (Fr : framed (evidence_frame N w (S g) (S m) 0) w (S m) (locals_value [])
      (premises_value []) (State V j)) by now exists gl,ga.
    cbn [memory next] in Eq, Time. subst V.
    unfold evidence_frame, local_frame. cbn [update].
    rewrite ?Nat.eqb_refl, update_cons by lia. cbn [update]. rewrite ?Nat.eqb_refl.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [cbn [next]; lia|]. eexists. exact (conj Run Fr).
  - destruct Answer as [Time [(gl & vl & ga & va & Eq) Bad]].
    cbn [memory next] in Eq, Time. subst V. unfold evidence_frame, local_frame.
    cbn [update]. rewrite ?Nat.eqb_refl, update_cons by lia. cbn [update]. rewrite ?Nat.eqb_refl.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [cbn [next]; lia|]. eexists. exact (conj Run Bad).
Qed.

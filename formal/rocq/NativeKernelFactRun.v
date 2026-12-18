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

From CppL Require Import NativeKernelFactFrames NativeKernelFactChecks NativeKernelFactPush NativeKernelFactLoop.

Definition checked_range E ds rev L G H depth :=
  with_cell (locals_value G) (fun pl =>
    with_cell (premises_value H) (fun _ =>
      ps <- NativeCxxMachine.elements (RLoc fact_vector) ;
      for_each ps (verified_push E ds rev L (root pl) depth))).

Definition held_prefix E ds L G H fs k n s :=
  S (S n) <= next s /\ exists i,
    i < length fs /\ Forall (fact_ok ds L G H) (firstn i fs) /\
    reserved E fs k n (memory s) (statements (firstn i fs)).

Definition checked_exit E ds L G H fs k n s r :=
  match r with
  | CNext => S (S n) <= next s /\ Forall (fact_ok ds L G H) fs /\
      reserved E fs k n (memory s) (statements fs)
  | CReturn (RVal (VInt KBool 0%Z)) => held_prefix E ds L G H fs k n s
  | _ => False
  end.

Lemma drop_stacks : forall A n l a M j (Q : state -> A -> Prop) x,
  Q (State M j) x -> popping (S n) (popping n Q) (State (on_top n l a M) j) x.
Proof. intros. split; [reflexivity|]. now split. Qed.

Theorem run_checked_range : forall E, validate_at E -> check_under_at E ->
  forall ds rev L G H depth fs k n M,
  row_context ds L G H depth -> fits_evid (NELin fs k) -> reserved E fs k n M [] ->
  wp (checked_range E ds rev L G H depth)
    (checked_exit E ds L G H fs k n)
    (fun s e => held_prefix E ds L G H fs k n s /\ linear_exception e) (State M n).
Proof.
  intros E Validate Under ds rev L G H depth fs k n M Ctx Fit Res.
  pose proof Res as [_ [u [B [_ [Inp _]]]]]. cbn [memory next] in B, Inp.
  apply wp_cell. apply wp_cell. apply wp_chain. eapply wp_mono;
    [exact (proj2 (facts_range _ (S (S n)) _ _ (stacked_input _ _ _ 0 0 G H _ Inp B)))| |intros ? ? []].
  intros t ps [-> ->].
  assert (Start : live_rows E ds L G H fs k n 0 (State (stacks_for n 0 0 G H M) (S (S n)))).
  { split; [reflexivity|]. split; [constructor|]. now exists 0,0,M. }
  eapply wp_mono; [exact (run_verified_rows E Validate Under ds rev L G H depth fs k n _ Ctx Fit Start)| |].
  - intros [V j] r Exit.
    assert (Cases : r = CNext \/ r = CReturn (RVal (VBool false))).
    { destruct r as [| | |[v| |]]; try contradiction; [now left|].
      destruct v; try contradiction. match goal with kind : ikind |- _ => destruct kind end; try contradiction.
      match goal with num : Z |- _ => destruct num end; try contradiction. now right. }
    destruct Cases as [->| ->].
    + destruct Exit as [Le [Done (gl & ga & N & Eq & Live)]].
      cbn [memory next] in Le, Eq. subst V. apply drop_stacks.
      rewrite firstn_all in Done, Live. exact (conj Le (conj Done Live)).
    + destruct Exit as [Le (l & a & N & i & Eq & Rest)].
      cbn [memory next] in Le, Eq. subst V. apply drop_stacks. split; [exact Le|now exists i].
  - intros [V j] e [[Le (l & a & N & i & Eq & Rest)] Bad].
    cbn [memory next] in Le, Eq. subst V. apply drop_stacks.
    split; [split; [exact Le|now exists i]|exact Bad].
Qed.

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

Definition row_cleanup {A} E a (Q : state -> A -> Prop) s x :=
  wp (free_rows E a) (fun u _ => popping a Q u x) (fun _ _ => False) s.

Lemma cleanup_result : forall A E a d xs cap N j (Q : state -> A -> Prop) x,
  row_layout E a d xs cap N j -> Q (State N j) x ->
  row_cleanup E a Q (State (row_heap a d xs cap N) j) x.
Proof.
  intros * R Post. eapply wp_mono; [exact (release_rows _ _ _ _ _ _ _ R)| |intros ? ? []].
  intros [[|[i c] T] m] y Out; [contradiction|].
  destruct Out as [Eq Same]. cbn [next] in Same. injection Same as -> ->. now split.
Qed.

Lemma cleanup_failure : forall E ds L G H fs M a pl pa s e,
  rows_raise E ds L G H fs M a pl pa s e ->
  row_cleanup E a (disturbed_post M a pl pa linear_exception) s e.
Proof.
  intros * [Bad (i & N & d & Lt & Done & Eq & R & Fr)].
  destruct s as [V j]. cbn [memory next] in Eq, R, Fr. subst V.
  apply cleanup_result; [exact R|]. split; [apply Nat.lt_le_incl; exact (after_header _ _ _ _ _ _ _ R)|].
  now split.
Qed.

Definition finish_at E pc goal pd pl cert a r :=
  match r with
  | CNext =>
      view <- source_view E propositions a ;
      match view with
      | RVal y => with_fact_arguments E pc (RLoc goal) pd (RLoc (at_cell pl)) (RLoc cert) y
      | _ => undefined
      end
  | CReturn (RVal (VInt KBool 0%Z)) => ret false
  | _ => undefined
  end.

Theorem finish_rows : arithmetic_with_empty -> refutes_refines ->
  forall E ds L G H pc pd pl pa P fs k M a goal cert s r,
  proof_state ds L G H pc pd pl pa M a -> fits_evid (NELin fs k) ->
  prop_fits P -> is_eq_or_false P = true ->
  fetch M goal = Some (enc_of_prop P) -> away (RLoc goal) pl pa ->
  fetch M cert = Some (enc_certificate k) -> away (RLoc cert) pl pa ->
  rows_return E ds L G H fs M a pl pa s r ->
  wp (finish_at E pc goal pd pl cert a r)
    (row_cleanup E a (framed_post M a pl pa (locals_value G) (premises_value H)
      (confirmed ds L G H P fs k)))
    (row_cleanup E a (disturbed_post M a pl pa linear_exception)) s.
Proof.
  intros System Refute E ds L G H pc pd pl pa P fs k M a goal cert [V j] r Start
    Fit FP Shape ReadG AG ReadK AK Out.
  destruct r as [| | |y]; try contradiction.
  2: { destruct y as [v| |]; try contradiction. destruct v; try contradiction.
       match goal with t : ikind |- _ => destruct t; try contradiction end.
       match goal with z : Z |- _ => destruct z; try contradiction end.
       destruct Out as (i & Lt & Done & N & d & Eq & R & Fr).
       cbn [memory next] in Eq, R, Fr. subst V.
       apply wp_ret. apply cleanup_result; [exact R|].
       split; [apply Nat.lt_le_incl; exact (after_header _ _ _ _ _ _ _ R)|].
       split; [exact Fr|intros Bad; discriminate]. }
  destruct Out as (Done & N & d & Eq & R & Fr).
  rewrite firstn_all in Done, Eq, R. cbn [memory next] in Eq, R, Fr. subst V.
  pose proof (nested_checker _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Start Fr R)
    as (B & C & D & _ & _ & [l Loc] & _ & Types & Size & _).
  assert (Locals : locals_at (row_heap a d (statements fs) (length fs) N) (RLoc (at_cell pl)) G).
  { split; [exact Size|]. split; [exact Types|]. left. exists (RClass C_Type).
    exact (fetch_cell _ _ _ _ Loc). }
  pose proof (caller_extends a d (statements fs) (length fs) N (old_cells _ _ _ _ _ _ _ R)) as X.
  pose proof (fetch_extends _ _ _ _ (fresh_read _ _ _ _ _ _ _ _ Fr AG ReadG) X) as Goal.
  pose proof (fetch_extends _ _ _ _ (fresh_read _ _ _ _ _ _ _ _ Fr AK ReadK) X) as Cert.
  pose proof (after_header _ _ _ _ _ _ _ R) as Later.
  unfold finish_at. apply wp_chain. eapply wp_mono;
    [exact (span_argument_at E _ j _ _ _ _ (caller_holds _ _ _ _ _ _ _ R))| |intros ? ? []].
  intros t v [-> (y & -> & _ & Arg)]. eapply wp_pure;
    [exact (run_system_at System Refute E ds L G H P fs k _ j pc (RLoc goal) pd
      (RLoc (at_cell pl)) (RLoc cert) y B C Goal D Locals Cert FP Shape Fit Done Arg)| |].
  - intros m result Le Ans. apply cleanup_result; [exact (caller_later _ _ _ _ _ _ _ _ R Le)|].
    split; [cbn [next]; lia|]. exact (conj Fr Ans).
  - intros m e Le Bad. apply cleanup_result; [exact (caller_later _ _ _ _ _ _ _ _ R Le)|].
    split; [cbn [next]; lia|]. split; [|exact Bad].
    destruct Fr as [gl [ga Eq]]. exists gl,(locals_value G),ga,(premises_value H). exact Eq.
Qed.

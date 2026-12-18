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

(* The caller survives reserve and every copy. The fresh frame and
   array can be removed even when the recursive checker raises. *)
Lemma enter_rows : forall E M a cap, below a M -> word cap ->
  wp (source_reserve E propositions a cap)
    (fun s _ => exists d, memory s = row_heap a d [] cap M /\
       row_layout E a d [] cap M (next s))
    (fun s e => memory s = row_heap a None [] 0 M /\ S a <= next s /\ only_allocation e)
    (State (row_heap a None [] 0 M) (S a)).
Proof.
  intros * B W.
  pose proof (frame_empty_holds propositions _ (row_heap a None [] 0 M) a 0
    (element_width E propositions) (lookup_cons_eq _ _ _)) as Empty.
  assert (Fresh : below (S a) (row_heap a None [] 0 M)).
  { apply below_cons; [eapply below_later; [exact B|lia]|lia]. }
  eapply wp_mono; [exact (frame_reserve_spec E propositions _ _ _ _ _ _ _ (RVal (VSize cap))
    cap (element_width _ _) Empty Fresh eq_refl W)| |].
  - intros s r [_ [Le [[Small Eq]|[Pos [Max [b [New Eq]]]]]]].
    + assert (cap = 0) by lia. subst cap. exists None. split; [exact Eq|].
      constructor; [exact B|exact Le|reflexivity|apply Nat.le_0_l|apply max_frame_nonneg, element_width|constructor].
    + exists (Some b). split.
      * rewrite Eq. unfold moved_to, row_heap. cbn [put]. now rewrite Nat.eqb_refl.
      * constructor; [exact B|exact Le|lia|apply Nat.le_0_l|exact Max|constructor].
  - intros t x [Le [Same Bad]]. auto.
Qed.

Lemma nested_checker : forall ds L G H pc pd pl pa M a E d xs cap N j,
  proof_state ds L G H pc pd pl pa M a ->
  framed M pl pa (locals_value G) (premises_value H) (State N j) ->
  row_layout E a d xs cap N j ->
  proof_state ds L G H pc pd pl pa (row_heap a d xs cap N) j.
Proof.
  intros * Start Fr R.
  pose proof (after_header _ _ _ _ _ _ _ R) as Later.
  pose proof (refreshed_state _ _ _ _ _ _ _ _ _ _ (State N j) Start (Nat.lt_le_incl _ _ Later) Fr)
    as (_ & [Ctx [rev C]] & [Lim D] & Size & Ne & [l Loc] & [h Pre] & Rest).
  pose proof (caller_extends a d xs cap N (old_cells _ _ _ _ _ _ _ R)) as X.
  split; [exact (caller_below _ _ _ _ _ _ _ R)|]. split.
  - split; [exact Ctx|]. exists rev. eapply gives_extends; [exact C|exact X].
  - split; [split; [exact Lim|eapply gives_extends; [exact D|exact X]]|].
    split; [exact Size|]. split; [exact Ne|]. split; [exists l; now apply X|].
    split; [exists h; now apply X|exact Rest].
Qed.

Lemma nested_changes : forall ds L G H pc pd pl pa M a E d xs cap N j t v w,
  proof_state ds L G H pc pd pl pa M a ->
  framed M pl pa (locals_value G) (premises_value H) (State N j) ->
  row_layout E a d xs cap N j -> j <= next t ->
  framed (row_heap a d xs cap N) pl pa v w t ->
  exists V, memory t = row_heap a d xs cap V /\ row_layout E a d xs cap V (next t) /\
    framed M pl pa v w (State V (next t)).
Proof.
  intros * Start Fr R Le (gl & ga & Eq).
  pose proof (after_header _ _ _ _ _ _ _ R) as Later.
  pose proof (refreshed_state _ _ _ _ _ _ _ _ _ _ (State N j) Start (Nat.lt_le_incl _ _ Later) Fr)
    as (_ & _ & _ & _ & Ne & [l Loc] & [h Pre] & _).
  rewrite (caller_updates _ _ _ _ _ _ _ _ _ _ _ (old_cells _ _ _ _ _ _ _ R) Ne Loc Pre) in Eq.
  eexists. split; [exact Eq|]. split; [exact (caller_changed _ _ _ _ _ _ _ _ _ _ _ _ R Le)|].
  eapply compose_frame; [exact Ne|exact Fr|]. exists gl,ga. reflexivity.
Qed.

Lemma caller_copy : forall E a d xs fs k M j q x i,
  row_layout E a d xs (length fs) M j -> length xs < length fs ->
  fits_evid (NELin fs k) -> nth_error (statements fs) i = Some x ->
  fetch M q = Some x ->
  wp (external_source E propositions a q)
    (fun s _ => memory s = row_heap a d (xs ++ [x]) (length fs) M /\
      row_layout E a d (xs ++ [x]) (length fs) M (next s))
    (fun s e => memory s = row_heap a d xs (length fs) M /\
      row_layout E a d xs (length fs) M (next s) /\ only_allocation e)
    (State (row_heap a d xs (length fs) M) j).
Proof.
  intros * R Space Fit At Read.
  destruct (copyable_fact _ _ _ _ Fit At) as [Ok Good].
  pose proof (caller_extends a d xs (length fs) M (old_cells _ _ _ _ _ _ _ R)) as X.
  eapply wp_mono; [exact (frame_push_copy_indexed E propositions _ _ j a d xs (length fs)
    q x (element_width _ _) (caller_holds _ _ _ _ _ _ _ R) (caller_below _ _ _ _ _ _ _ R)
    (fetch_extends _ _ _ _ Read X) Ok Good)| |].
  - intros s r [_ [_ [Le [[_ Eq]|[Full _]]]]]; [|lia].
    destruct (caller_later _ _ _ _ _ _ _ _ R Le) as [B Head Pos Room Max All].
    split.
    + rewrite Eq. apply caller_store; [exact B|destruct d; [lia|trivial]].
    + constructor; try assumption; [rewrite length_app; cbn; lia|].
      apply Forall_app. split; [exact All|now constructor].
  - intros s e [_ [Le [Eq Bad]]]. split; [exact Eq|].
    split; [eapply caller_later; eassumption|].
    destruct Bad as [A|[Bad _]]; [exact A|].
    rewrite (reads_copyable _ _ _ _ Fit At) in Bad. discriminate.
Qed.

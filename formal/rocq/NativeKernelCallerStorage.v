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

(* The header is the local at entry time a. If reserve allocates
   an array, it is appended after the caller's cells. Neither the
   caller's cell numbers nor their order are fixed. *)
Definition row_heap a d xs cap (M : heap) :=
  (a, Cell 0 (frame d (length xs) cap)) ::
  match d with
  | None => M
  | Some b => M ++ [(b, Cell 0 (slots propositions xs cap))]
  end.

Record row_layout E a d xs cap M j : Prop := {
  old_cells : below a M;
  after_header : a < j;
  after_array : match d with None => cap = 0 | Some b => a < b < j end;
  prefix_space : length xs <= cap;
  valid_capacity : (Z.of_nat cap <= max_frame (object_size E propositions))%Z;
  valid_prefix : Forall (settled kernel_layout propositions) xs
}.

Lemma caller_extends : forall a d xs cap M, below a M ->
  extends M (row_heap a d xs cap M).
Proof.
  intros * B. unfold row_heap. eapply extends_cons; [|exact B|reflexivity].
  destruct d; [intros i c L; now apply lookup_app_old|apply extends_refl].
Qed.

Lemma caller_holds : forall E a d xs cap M j,
  row_layout E a d xs cap M j ->
  holds propositions (object_size E propositions) (row_heap a d xs cap M) a d xs cap.
Proof.
  intros * [B Header Array Room Max Good]. constructor.
  - exists 0. apply lookup_cons_eq.
  - exact Room.
  - exact Max.
  - exact Good.
  - destruct d as [b|]; [|exact Array]. split; [lia|]. exists 0.
    apply lookup_there; [|lia]. rewrite lookup_app_new; [apply lookup_cons_eq|].
    apply below_lookup. eapply below_later; [exact B|lia].
Qed.

Lemma caller_below : forall E a d xs cap M j, row_layout E a d xs cap M j ->
  below j (row_heap a d xs cap M).
Proof.
  intros * [B Header Array Room Max Good]. unfold row_heap.
  apply below_cons; [|exact Header]. destruct d; [apply below_app; [|lia]|];
    (eapply below_later; [exact B|lia]).
Qed.

Lemma caller_later : forall E a d xs cap M j k, row_layout E a d xs cap M j -> j <= k ->
  row_layout E a d xs cap M k.
Proof.
  intros * [B Header Array Room Max Good] Le. constructor; try assumption; [lia|].
  destruct d; [lia|exact Array].
Qed.

Lemma caller_store : forall a d xs ys cap M, below a M ->
  (match d with Some b => a < b | None => True end) ->
  stored propositions (row_heap a d xs cap M) a d ys cap = row_heap a d ys cap M.
Proof.
  intros a [b|] xs ys cap M B Fresh; unfold row_heap, stored; cbn [put];
    rewrite Nat.eqb_refl; [|reflexivity].
  rewrite put_cons_ne by lia. rewrite put_app_new; [reflexivity|].
  apply below_lookup. eapply below_later; [exact B|lia].
Qed.

Lemma caller_update : forall a d xs cap M i c old, below a M -> lookup i M = Some old ->
  update i c (row_heap a d xs cap M) = row_heap a d xs cap (update i c M).
Proof.
  intros * B L. pose proof (B _ _ L). unfold row_heap. rewrite update_cons by lia.
  destruct d; [now rewrite (update_app_old _ _ _ _ _ L)|reflexivity].
Qed.

Lemma caller_updates : forall a d xs cap M pl pa cl ca l h, below a M -> pl <> pa ->
  lookup pl M = Some l -> lookup pa M = Some h ->
  update pl cl (update pa ca (row_heap a d xs cap M)) =
  row_heap a d xs cap (update pl cl (update pa ca M)).
Proof.
  intros * B Ne Ll La. rewrite (caller_update _ _ _ _ _ _ _ _ B La).
  eapply caller_update with (old := l); [now apply below_update|now rewrite lookup_update_away].
Qed.

Lemma caller_changed : forall E a d xs cap M j pl pa cl ca k,
  row_layout E a d xs cap M j -> j <= k ->
  row_layout E a d xs cap (update pl cl (update pa ca M)) k.
Proof.
  intros * R Le. destruct (caller_later _ _ _ _ _ _ _ _ R Le).
  constructor; try assumption. now repeat apply below_update.
Qed.

Definition free_rows E a :=
  frame_run E propositions (object_size E propositions) fb_destructor [RLoc (at_cell a)] ;;
  ret tt.

Theorem release_rows : forall E a d xs cap M j, row_layout E a d xs cap M j ->
  wp (free_rows E a)
    (popping a (fun s _ => s = State M j)) (fun _ _ => False)
    (State (row_heap a d xs cap M) j).
Proof.
  intros * R. unfold free_rows. apply wp_chain. eapply wp_mono;
    [exact (frame_destructor_counted E propositions _ _ j _ _ _ _ (element_width _ _)
      (caller_holds _ _ _ _ _ _ _ R))| |intros ? ? []].
  intros [V m] r [_ [Time Out]]. cbn [next memory] in Time, Out. subst m V.
  apply wp_ret. destruct R as [B Header Array Room Max Good].
  destruct d as [b|]; [|now split].
  unfold row_heap. cbn [put]. rewrite Nat.eqb_refl, drop_cons_ne by lia.
  rewrite drop_app_new; [now split|]. apply below_lookup. eapply below_later; [exact B|lia].
Qed.

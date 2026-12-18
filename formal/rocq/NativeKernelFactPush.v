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

(* The stack cells are newer than every cell of the reserved buffer.
   A successful push updates the prefix without growing this array. *)
Definition reserved E fs k n M xs :=
  exact_layout fs k M xs (length fs) /\
  exists u, collected E fs k (State M n) u xs (length fs).

Lemma reserved_next : forall E fs k n M xs x b,
  reserved E fs k n M xs ->
  holds propositions (object_size E propositions) M 0 (Some b) xs (length fs) ->
  length xs < length fs -> settled kernel_layout propositions x ->
  reserved E fs k n (stored propositions M 0 (Some b) (xs ++ [x]) (length fs)) (xs ++ [x]).
Proof.
  intros E fs k n M xs x b [Layout [u [B [_ [Inp [_ [Bound _]]]]]]] Live Lt Ok.
  cbn [memory next] in B, Inp.
  pose proof (holds_storage _ _ _ _ _ _ _ Live) as [_ [g Store]].
  assert (Ne : b <> 1).
  { intros ->. unfold input_proof in Inp. rewrite Inp in Store. discriminate. }
  split.
  - inversion Layout as [|c ys size Fresh Pos]; subst; [lia|].
    assert (D : Some b = Some c).
    { eapply points_unique; [exact (owner _ _ _ _ _ _ _ Live)|].
      exists 0, (length xs), (length fs). reflexivity. }
    injection D as ->. rewrite stored_facts by exact Fresh. now constructor.
  - exists (State [(0,Cell 0 (VVec propositions (xs ++ [x])));(1,Cell 0 (enc_evid (NELin fs k)))] 2).
    split; [now apply stored_below|]. split.
    + cbn [next memory]. apply below_cons; [apply below_cons; [apply below_nil|lia]|lia].
    + split.
      * unfold input_proof, stored. cbn [memory]. rewrite !lookup_put_other by congruence. exact Inp.
      * split; [reflexivity|]. split; [exact Bound|]. split; [|now exists 0].
        exists (Some b). eapply stored_holds; [exact Live|rewrite length_app; cbn; lia|].
        apply Forall_app. split; [exact (holds_elements _ _ _ _ _ _ _ Live)|now constructor].
Qed.

Lemma push_under_stacks : forall E fs k n M xs x G H gl ga j,
  fits_evid (NELin fs k) -> reserved E fs k n M xs ->
  nth_error (statements fs) (length xs) = Some x -> S (S n) <= j ->
  wp (external_source E propositions 0 (proposition_at (length xs)))
    (fun s r => j <= next s /\ exists N, memory s = stacks_for n gl ga G H N /\
        reserved E fs k n N (xs ++ [x]))
    (fun s e => j <= next s /\ memory s = stacks_for n gl ga G H M /\ only_allocation e)
    (State (stacks_for n gl ga G H M) j).
Proof.
  intros E fs k n M xs x G H gl ga j Fit Res At Time.
  pose proof Res as [_ [u [B [_ [Inp [_ [_ [[data Live] _]]]]]]]].
  cbn [memory next] in B, Inp, Live.
  assert (Lt : length xs < length fs).
  { assert (Le : length xs < length (statements fs)) by (apply nth_error_Some; congruence).
    unfold statements in Le. now rewrite !length_map in Le. }
  destruct data as [b|]; [|pose proof (holds_storage _ _ _ _ _ _ _ Live) as Zero; change (length fs = 0) in Zero; lia].
  destruct (holds_storage _ _ _ _ _ _ _ Live) as [Diff [g Store]].
  pose proof (B _ _ Store) as Old. pose proof (B _ _ Inp) as Fresh.
  assert (Lift : holds propositions (object_size E propositions) (stacks_for n gl ga G H M)
      0 (Some b) xs (length fs)).
  { eapply holds_moved; [exact Live| |].
    - unfold stacks_for, on_top. now rewrite !lookup_cons_ne by lia.
    - intros z D. injection D as <-. unfold stacks_for, on_top. now rewrite !lookup_cons_ne by lia. }
  assert (Bound : below j (stacks_for n gl ga G H M)).
  { apply below_cons; [apply below_cons; [eapply below_later; [exact B|lia]|lia]|lia]. }
  destruct (copyable_fact _ _ _ _ Fit At) as [Ok Good].
  eapply wp_mono; [exact (frame_push_copy_indexed E propositions _ _ j 0 (Some b) xs (length fs)
    _ x (element_width _ _) Lift Bound
    (read_fact _ _ _ _ _ (stacked_input _ _ _ _ _ _ _ _ Inp B) At) Ok Good)| |].
  - intros s r [_ [_ [Le [[_ Eq]|[Impossible _]]]]]; [|lia].
    split; [exact Le|]. eexists. split; [|exact (reserved_next _ _ _ _ _ _ _ _ Res Live Lt Good)].
    rewrite Eq. unfold stored, stacks_for, on_top. now rewrite !put_cons_ne by lia.
  - intros s e [_ [Le [Same Failure]]]. split; [exact Le|]. split; [exact Same|].
    destruct Failure as [Alloc|[Bad _]]; [exact Alloc|].
    rewrite (reads_copyable _ _ _ _ Fit At) in Bad. discriminate.
Qed.

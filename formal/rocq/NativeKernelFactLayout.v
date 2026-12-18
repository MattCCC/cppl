From Stdlib Require Import List ZArith Lia.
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
  NativeKernelFactProjection NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend.
From CppL Require NativeKernelContainerFailures.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition proof_storage fs k := [(1, Cell 0 (enc_evid (NELin fs k)))].
Definition allocated_facts fs k b xs cap :=
  (0, Cell 0 (frame (Some b) (length xs) cap)) ::
  proof_storage fs k ++ [(b, Cell 0 (slots propositions xs cap))].

(* After the initial reservation no other allocation can become a
   backing array. There is no unobserved suffix of the heap. *)
Inductive exact_layout fs k : heap -> list value -> nat -> Prop :=
| no_array : exact_layout fs k (source_locals fs k) [] 0
| one_array b xs cap : 2 <= b -> 0 < cap ->
    exact_layout fs k (allocated_facts fs k b xs cap) xs cap.

Lemma reserve_layout : forall E fs k s u,
  fits_evid (NELin fs k) -> collected E fs k s u [] 0 ->
  exact_layout fs k (memory s) [] 0 ->
  wp (source_action E (length fs) ReserveFacts)
    (fun t _ => exact_layout fs k (memory t) [] (length fs))
    (fun t e => memory t = memory s /\ only_allocation e) s.
Proof.
  intros E fs k [M n] u [Len _] [B [_ [Inp _]]] Lay.
  cbn [memory next] in *. inversion Lay; subst; [|lia].
  pose proof (B _ _ Inp) as P.
  assert (W : word (length fs)) by (unfold fits_size, word in *; lia).
  pose proof (frame_empty_holds propositions _ (source_locals fs k) 0 0
    (element_width E propositions) eq_refl) as H.
  eapply wp_mono; [exact (frame_reserve_recorded E propositions _ _ n 0 None [] 0
    (RVal (VSize (length fs))) _ (element_width E _) H B eq_refl W)| |].
  - intros t r [_ [_ [_ [[Le ->]|[Lt [_ [b [Range ->]]]]]]]].
    + replace (length fs) with 0 by lia. constructor.
    + apply (one_array _ _ b); lia.
  - intros t e [_ [_ Result]]. exact Result.
Qed.

Lemma stored_facts : forall fs k b xs cap ys, 2 <= b ->
  stored propositions (allocated_facts fs k b xs cap) 0 (Some b) ys cap =
  allocated_facts fs k b ys cap.
Proof.
  intros fs k [|[|b]] xs cap ys B; try lia.
  unfold stored, allocated_facts, proof_storage. cbn [app put Nat.eqb].
  rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma reads_copyable : forall fs k i x, fits_evid (NELin fs k) ->
  nth_error (statements fs) i = Some x -> copying x = CopyOk.
Proof.
  intros fs k i x [_ [Fits _]] At. unfold statements in At. rewrite !nth_error_map in At.
  destruct (nth_error fs i) as [[p e]|] eqn:N; [|discriminate]. injection At as <-.
  apply prop_copies. exact (proj1 (every_nth _ _ _ _ _ Fits N)).
Qed.

Lemma copy_layout : forall E fs k s u xs x,
  fits_evid (NELin fs k) -> collected E fs k s u xs (length fs) ->
  exact_layout fs k (memory s) xs (length fs) ->
  nth_error (statements fs) (length xs) = Some x ->
  wp (source_action E (length fs) (CopyFact (length xs)))
    (fun t _ => exact_layout fs k (memory t) (xs ++ [x]) (length fs))
    (fun t e => memory t = memory s /\ only_allocation e) s.
Proof.
  intros E fs k [M n] u xs x Fit [B [_ [Inp [_ [_ [[data H] _]]]]]] Lay At.
  cbn [memory next] in *.
  assert (Lt : length xs < length fs).
  { assert (Le : length xs < length (statements fs)) by (apply nth_error_Some; congruence).
    unfold statements in Le. now rewrite !length_map in Le. }
  destruct (copyable_fact _ _ _ _ Fit At) as [Ok Good].
  eapply wp_mono; [exact (frame_push_copy_indexed E propositions _ M n 0 data xs (length fs)
    _ x (element_width _ _) H B (read_fact _ _ _ _ _ Inp At) Ok Good)| |].
  - intros t r [_ [_ [_ [[_ ->]|[Eq _]]]]]; [|lia].
    inversion Lay as [|b ys cap Fresh Pos]; subst; [lia|].
    assert (D : data = Some b).
    { eapply points_unique; [exact (owner _ _ _ _ _ _ _ H)|].
      exists 0, (length xs), (length fs). reflexivity. }
    subst data. rewrite stored_facts by exact Fresh. now constructor.
  - intros t e [_ [_ [Same Failure]]]. split; [exact Same|].
    destruct Failure as [Alloc|[Bad _]]; [exact Alloc|].
    rewrite (reads_copyable _ _ _ _ Fit At) in Bad. discriminate.
Qed.

Lemma layout_step : forall E fs k s u xs cap a ys size,
  fits_evid (NELin fs k) -> collected E fs k s u xs cap ->
  exact_layout fs k (memory s) xs cap -> fact_change fs xs cap a ys size ->
  wp (source_action E (length fs) a)
    (fun t _ => exact_layout fs k (memory t) ys size)
    (fun t e => memory t = memory s /\ only_allocation e) s.
Proof.
  intros E fs k s u xs cap a ys size Fit All Lay Step. destruct Step.
  - eapply reserve_layout; eassumption.
  - eapply copy_layout; eassumption.
Qed.

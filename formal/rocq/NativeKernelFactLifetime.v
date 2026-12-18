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
  NativeKernelFactEvidence NativeKernelFactSystem NativeKernelLinearSystemMain.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition destroy_facts E :=
  frame_run E propositions (object_size E propositions) fb_destructor [RLoc (at_cell 0)].

Definition cleanup E fs k s :=
  wp (destroy_facts E)
    (fun t r => r = RVal VUnit /\ input_proof (memory t) fs k /\
       forall d size cap g, lookup 0 (memory s) = Some (Cell g (frame d size cap)) ->
         memory t = match d with
           | Some b => drop b (put 0 (frame d 0 cap) (memory s))
           | None => memory s end)
    (fun _ _ => False) s.

Lemma release_facts : forall E fs k s v xs cap,
  collected E fs k s v xs cap -> cleanup E fs k s.
Proof.
  intros E fs k [M n] v xs cap [_ [_ [Inp [_ [_ [[d H] _]]]]]].
  cbn [memory] in Inp, H. destruct (holds_object _ _ _ _ _ _ _ H) as [g L].
  eapply wp_mono; [exact (frame_destructor_spec E propositions _ M n 0 d xs cap
    (element_width _ _) H)| |intros ? ? []].
  intros t r [-> Last]. split; [reflexivity|]. split.
  - rewrite Last. destruct d as [b|]; [|exact Inp].
    destruct (holds_storage _ _ _ _ _ _ _ H) as [_ [h Data]].
    unfold input_proof in *. assert (Diff : 1 <> b) by (intros <-; rewrite Inp in Data; discriminate).
    rewrite lookup_drop_other by exact Diff. rewrite lookup_put_other by discriminate. exact Inp.
  - intros z len size h Look. cbn [memory] in Look. rewrite L in Look.
    assert (D : d = z).
    { eapply points_unique; [exact (owner _ _ _ _ _ _ _ H)|].
      exists h, len, size. rewrite L. exact Look. }
    subst z. unfold frame, VSize in Look. injection Look as Gen Sz Room.
    assert (cap = size) by (apply Nat2Z.inj; congruence).
    now subst size.
Qed.

(* For nonempty facts the actual FrameBuffer array is a backing vector
   for the span consumed by arithmetic_system. The extra slots are outside
   the window. An unallocated empty buffer has no such backing object. *)
Lemma span_argument_at : forall E M n a d xs cap,
  holds propositions (object_size E propositions) M a d xs cap ->
  wp (source_view E propositions a)
    (fun s r => s = State M n /\ exists y, r = RVal y /\
      reads_range s r xs /\ fact_argument True M (RVal y) xs) (fun _ _ => False) (State M n).
Proof.
  intros E M n a d xs cap H.
  pose proof (holds_storage _ _ _ _ _ _ _ H) as Storage.
  destruct d as [b|].
  2: {
    pose proof (holds_size _ _ _ _ _ _ _ H). destruct xs; [|cbn [length] in *; lia].
    eapply wp_mono; [exact (frame_span_spec E propositions _ M n a _ [] cap H)| |intros ? ? []].
    intros s r [-> ->]. split; [reflexivity|]. eexists. split; [reflexivity|].
    split.
    - apply null_range.
    - right. now repeat split.
  }
  destruct Storage as [_ [g L]].
  eapply wp_mono; [exact (frame_span_spec E propositions _ M n a _ xs cap H)| |intros ? ? []].
  intros s r [-> ->]. split; [reflexivity|]. eexists. split; [reflexivity|]. split.
  - eapply (prefix_range M n b None g propositions xs (List.repeat vacant (cap - length xs)));
      [exact L|reflexivity|exact (holds_elements _ _ _ _ _ _ _ H)].
  - left. right. exists (at_cell b), 0, propositions, [], (List.repeat vacant (cap - length xs)).
    split; [reflexivity|]. split; [reflexivity|]. exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ L).
Qed.

Lemma source_span_input : forall E M n d xs cap,
  holds propositions (object_size E propositions) M 0 d xs cap ->
  wp (source_view E propositions 0)
    (fun s r => s = State M n /\ exists y, r = RVal y /\
      reads_range s r xs /\ fact_argument True M (RVal y) xs) (fun _ _ => False) (State M n).
Proof. intros. eapply span_argument_at; eassumption. Qed.

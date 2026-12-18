From Stdlib Require Import List ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeCxxDepth NativeCxxMaps NativeKernelProgram
  NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence
  NativeKernelFrameBufferShared NativeKernelOrderedTable NativeKernelOrderedTableRotate
  NativeKernelOrderedTableRemovePure NativeKernelOrderedTableRemoveErase NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableStorage NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory
  NativeKernelPlatforms NativeKernelOrderedTableKeys NativeKernelOrderedTableOutside
  NativeKernelOrderedTableSurvivors NativeKernelOrderedTableBorrow
  NativeKernelContainerSeparation NativeKernelContainerOperations
  NativeKernelContainerHistory NativeKernelOrderedTableBorrowCases NativeKernelFrameBufferGrowth NativeKernelContainerCases.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

(* Classify the actual reserve in between two erasures.
   The denial policy consults neither the counter nor the old table. *)
Lemma reserve_answer : forall deny out,
  reserve_result (mixed_platform deny) key_ty (object_size (mixed_platform deny) key_ty) 0 1 out ->
  out = if deny then Some AllocationFailure else None.
Proof.
  intros deny out H. destruct deny; destruct H as [i <-]; reflexivity.
Qed.

Lemma sample_reservation : forall deny f g t s u,
  live (sample deny f) (one_buffer 0) g t s u ->
  wp (source_operation (sample deny f) (ChangeBuffer grow_buffer))
    (fun _ _ => deny = false)
    (fun _ x => deny = true /\ x = AllocationFailure) s.
Proof.
  intros deny f g t [M n] v Live.
  pose proof (live_bound _ _ _ _ _ _ Live) as B.
  destruct Live as [[Rep _] _].
  destruct (Rep 4 (Buffer 2 key_ty [] 0) eq_refl) as [_ [[data H] _]].
  apply wp_chain. eapply wp_mono;
    [exact (frame_reserve_recorded (mixed_platform deny) key_ty _ M n 4 data [] 0
      (RVal (VSize 1)) 1 (element_width _ _) H B eq_refl eq_refl)| |].
  - intros s r [Ok _]. apply wp_ret. apply reserve_answer in Ok.
    destruct deny; [discriminate|reflexivity].
  - intros s e [Bad _]. apply reserve_answer in Bad.
    destruct deny; [now injection Bad as ->|discriminate].
Qed.

Lemma simultaneous : forall A (op : exec A) P X Q Y s, wp op P X s -> wp op Q Y s ->
  wp op (fun t r => P t r /\ Q t r) (fun t e => X t e /\ Y t e) s.
Proof.
  intros A op P X Q Y s [o [[n End] Left]] [u [[m Run] Right]].
  pose proof (End (n + m) ltac:(lia)) as Eq. rewrite Run in Eq by lia. injection Eq as ->.
  exists o. split; [now exists n|]. destruct o; auto.
Qed.

Lemma sample_outcome : forall deny f,
  live (sample deny f) (one_buffer 0) 0 target source_start model_start ->
  wp (execute_operations (source_operation (sample deny f)) mixed_ops)
    (fun _ _ => deny = false)
    (fun _ e => deny = true /\ e = AllocationFailure) source_start.
Proof.
  intros deny f Live.
  pose proof (sample_order deny f) as Order.
  apply wp_chain. eapply wp_mono;
    [exact (mixed_step _ _ _ _ _ _ _ _ _ _ Order Live (sample_remove _ _ _))| |].
  2: intros s e (cmd & Bad & _); discriminate.
  intros [M n] xs (es & W & ys & i & t & _ & _ & Next & _).
  apply wp_chain. apply wp_chain. eapply wp_mono;
    [eapply simultaneous;
      [exact (mixed_step _ _ _ _ _ _ _ _ _ _ Order Next (buffer_op _ _ _ _ sample_grow))
      |exact (sample_reservation _ _ _ _ _ _ Next)]| |].
  2: intros s e [_ Bad]; exact Bad.
  intros [N j] rs [(events & U & zs & k & v & _ & _ & Last & _) Good].
  apply wp_chain. apply wp_chain. eapply wp_mono;
    [exact (mixed_step _ _ _ _ _ _ _ _ _ _ Order Last (sample_remove _ _ _))| |].
  - intros s us _. repeat first [apply wp_chain_ret | apply wp_ret]. exact Good.
  - intros s e (cmd & Bad & _); discriminate.
Qed.

Example erase_grow_erase : exists f,
  wp (execute_operations (source_operation (sample false f)) mixed_ops)
    (completed (sample false f) mixed_ops grown_buffers 0 target 5 (memory model_start) 3)
    (fun _ _ => False) source_start.
Proof.
  destruct (sample_heap false) as [f H]. exists f.
  eapply wp_mono; [eapply simultaneous;
    [exact (mixed_history _ _ _ _ (sample_order _ _) (sample_sequence _ _) _ _ _ _ _ _ H)
    |exact (sample_outcome _ _ H)]| |].
  - intros s xs [Done _]. exact Done.
  - intros s e [_ [Bad _]]. discriminate.
Qed.

Example erase_then_denied : exists f,
  wp (execute_operations (source_operation (sample true f)) mixed_ops)
    (fun _ _ => False)
    (fun s e => e = AllocationFailure /\
      interrupted (sample true f) (one_buffer 0) mixed_ops grown_buffers 0 target
        (memory source_start) 5 (memory model_start) 3 s e) source_start.
Proof.
  destruct (sample_heap true) as [f H]. exists f.
  eapply wp_mono; [eapply simultaneous;
    [exact (mixed_history _ _ _ _ (sample_order _ _) (sample_sequence _ _) _ _ _ _ _ _ H)
    |exact (sample_outcome _ _ H)]| |].
  - intros s xs [_ Bad]. discriminate.
  - intros s e [Cut [_ D]]. auto.
Qed.

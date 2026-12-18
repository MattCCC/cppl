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
  NativeKernelContainerSeparation NativeKernelContainerOperations NativeKernelContainerHistory.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

(* Select an actual allocator schedule for the full execution. The
   table comparator is steady. Erasures therefore consume no checker
   allocation events. Source counters can still advance in those calls. *)
Definition still_borrowed p s t :=
  Forall (external_key (key_type p) (domain p) (memory s) (target_object p) t)
    (borrowed_keys (lender_tree p)).

Theorem container_replay : forall p bs ops last,
  valid_order p -> sequence_ok p bs ops last ->
  forall g t M n V m, live p bs g t (State M n) (State V m) ->
  wp (execute_operations (source_operation p) ops)
    (fun s results =>
      exists es, chronological n (next s) es /\
      wp (execute_operations (checker_operation p (replay m es)) ops)
        (fun v answers =>
          next v = m + length es /\ replies ops results answers /\
          exists j u, advances g t j u /\ live p last j u s v /\ still_borrowed p s u)
        (fun _ _ => False) (State V m))
    (fun s e =>
      exists es prefix cmd rest before after,
        ops = prefix ++ ChangeBuffer cmd :: rest /\ sequence_ok p bs prefix before /\
        dispatch before cmd after /\ sequence_ok p after rest last /\
        can_throw (action cmd) /\ 0 < length es /\ chronological n (next s) es /\
        wp (execute_operations (checker_operation p (replay m es)) ops)
          (fun _ _ => False)
          (fun v x =>
            next v = m + length es /\ same_allocation (Some e) (Some x) /\
            fault_at p (replay m es) prefix cmd (State M n) (State V m) s e v x /\
            exists j u, advances g t j u /\ live p before j u s v /\ still_borrowed p s u)
          (State V m))
    (State M n).
Proof.
  intros p bs ops last Order Path g t M n V m Live.
  eapply wp_mono; [exact (mixed_history p bs ops last Order Path _ _ _ _ _ _ Live)| |].
  - intros s results (es & W & answers & j & u & Time & Progress & Final & Replies & Run).
    exists es. split; [exact Time|].
    eapply wp_mono; [exact (Run _ (replay_covers m es))| |intros ? ? []].
    intros v xs [-> ->]. split; [reflexivity|]. split; [exact Replies|].
    exists j, u. split; [exact Progress|]. split; [exact Final|].
    eapply borrowed_alive; eassumption.
  - intros s e (pre & cmd & rest & before & after & es & W & j & u &
      Cut & Prefix & Bad & Suffix & Throws & Count & Time & Progress & Final & Run).
    exists es, pre, cmd, rest, before, after.
    split; [exact Cut|]. split; [exact Prefix|]. split; [exact Bad|]. split; [exact Suffix|].
    split; [exact Throws|]. split; [exact Count|]. split; [exact Time|].
    eapply wp_mono; [exact (Run _ (replay_covers m es))|intros ? ? []|].
    intros v x [-> [Same Trace]]. split; [reflexivity|]. split; [exact Same|].
    split; [exact Trace|]. exists j, u. split; [exact Progress|]. split; [exact Final|].
    eapply borrowed_alive; eassumption.
Qed.

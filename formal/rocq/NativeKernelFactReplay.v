From Stdlib Require Import List ZArith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelValues NativeKernelTrees NativeKernelInterface NativeKernelFrameBuffer
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory NativeKernelFrameBufferIsolation
  NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence NativeKernelFrameBufferShared
  NativeKernelFrameBufferContext NativeKernelFrameBufferExternal NativeKernelFrameBufferViews
  NativeKernelFactObjects NativeKernelFactActions NativeKernelFactSequence NativeKernelFactHistory
  NativeKernelFactRange.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition fact_views E s u xs :=
  wp (source_view E propositions 0)
    (fun t r => t = s /\ reads_range t r xs /\
      wp (checker_view E 0)
        (fun v y => v = u /\ reads_range v (RVal y) xs /\ shows (memory u) (RVal y) xs)
        (fun _ _ => False) u)
    (fun _ _ => False) s.

Lemma collected_views : forall E fs k s u xs cap,
  collected E fs k s u xs cap -> fact_views E s u xs.
Proof.
  intros E fs k [M n] [V m] xs cap [_ [_ [_ [_ R]]]].
  eapply (matching_views E propositions 0 0 M n V m xs cap); [exact R|].
  destruct R as [_ [[d H] _]]. destruct (holds_object _ _ _ _ _ _ _ H) as [g L].
  eexists. exact L.
Qed.

Definition gathered E fs k n V m s :=
  exists es, fact_times E (length fs) (actions (length fs)) n (next s) es /\
    wp (gather_checker E (length fs) (replay m es))
      (fun v _ => next v = m + length es /\
        collected E fs k s v (statements fs) (length fs) /\ fact_views E s v (statements fs))
      (fun _ _ => False) (State V m).

Definition gather_failure E fs k M n V m s e :=
  exists pre bad rest before room after limit es,
    actions (length fs) = pre ++ bad :: rest /\ fact_steps fs [] 0 pre before room /\
    fact_change fs before room bad after limit /\
    fact_steps fs after limit rest (statements fs) (length fs) /\
    fact_times E (length fs) (pre ++ [bad]) n (next s) es /\
    wp (gather_checker E (length fs) (replay m es)) (fun _ _ => False)
      (fun v d => next v = m + length es /\ same_allocation (Some e) (Some d) /\
        fact_fault E (length fs) (replay m es) pre bad (State M n) (State V m) s e v d /\
        collected E fs k s v before room)
      (State V m).

Theorem replay_gather : forall E fs k M n V m,
  fits_evid (NELin fs k) -> collected E fs k (State M n) (State V m) [] 0 ->
  wp (gather_source E (length fs))
    (fun s _ => gathered E fs k n V m s)
    (gather_failure E fs k M n V m) (State M n).
Proof.
  intros E fs k M n V m Fit All.
  eapply wp_mono; [exact (gather_history E fs k M n V m Fit All)| |].
  - intros s _ (es & W & Time & Last & Run). exists es. split; [exact Time|].
    eapply checker_projection; [exact Fit|exact All|].
    eapply wp_mono; [exact (Run _ (replay_covers m es))| |intros ? ? []].
    intros u _ ->. split; [reflexivity|]. split; [exact Last|]. eapply collected_views; eassumption.
  - intros s e (pre & bad & rest & before & room & after & limit & es & W &
      Cut & Prefix & Failure & Suffix & Time & Last & Run).
    exists pre, bad, rest, before, room, after, limit, es.
    split; [exact Cut|]. split; [exact Prefix|]. split; [exact Failure|].
    split; [exact Suffix|]. split; [exact Time|].
    eapply checker_projection; [exact Fit|exact All|].
    eapply wp_mono; [exact (Run _ (replay_covers m es))|intros ? ? []|].
    intros u d [-> [Same Trace]]. split; [reflexivity|]. auto.
Qed.

Definition source_locals fs k :=
  [(0, Cell 0 (frame None 0 0)); (1, Cell 0 (enc_evid (NELin fs k)))].
Definition checker_locals fs k :=
  [(0, Cell 0 (VVec propositions [])); (1, Cell 0 (enc_evid (NELin fs k)))].

Lemma begin_gather : forall E fs k,
  collected E fs k (State (source_locals fs k) 2) (State (checker_locals fs k) 2) [] 0.
Proof.
  intros E fs k. unfold collected. cbn [memory next]. split.
  - apply below_cons; [apply below_cons; [apply below_nil|lia]|lia].
  - split; [apply below_cons; [apply below_cons; [apply below_nil|lia]|lia]|].
    split; [reflexivity|]. split; [reflexivity|].
    eapply empty_buffer with (g := 0) (h := 0); reflexivity.
Qed.

Theorem gather_facts : forall E fs k, fits_evid (NELin fs k) ->
  wp (gather_source E (length fs))
    (fun s _ => gathered E fs k 2 (checker_locals fs k) 2 s)
    (gather_failure E fs k (source_locals fs k) 2 (checker_locals fs k) 2)
    (State (source_locals fs k) 2).
Proof. intros. eapply replay_gather; [assumption|apply begin_gather]. Qed.

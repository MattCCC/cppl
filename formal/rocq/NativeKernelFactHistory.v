From Stdlib Require Import List ZArith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelValues NativeKernelTrees NativeKernelInterface NativeKernelFrameBuffer
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory NativeKernelFrameBufferIsolation
  NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence NativeKernelFrameBufferShared
  NativeKernelFrameBufferContext NativeKernelFrameBufferExternal NativeKernelFrameBufferViews
  NativeKernelFactObjects NativeKernelFactActions NativeKernelFactSequence.
From CppL Require NativeKernelContainerHistory.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma after_failed_copy : forall E fs k M n V m i j xs cap,
  collected E fs k (State M n) (State V m) xs cap -> n <= i -> m <= j ->
  collected E fs k (State M i) (State V j) xs cap.
Proof.
  intros E fs k M n V m i j xs cap [B [C Rest]] L H.
  split; [eapply below_later; eassumption|].
  split; [eapply below_later; eassumption|exact Rest].
Qed.

Theorem fact_history : forall E fs k xs cap ops ys size, fits_evid (NELin fs k) ->
  fact_steps fs xs cap ops ys size -> forall M n V m,
  collected E fs k (State M n) (State V m) xs cap ->
  wp (run_edits (source_action E (length fs)) ops)
    (fun s _ => complete_collection E fs k ops ys size n V m s)
    (short_collection E fs k xs cap ops ys size M n V m) (State M n).
Proof.
  intros E fs k xs cap ops ys size Fit Path.
  induction Path as [xs cap|xs cap a ys size ops zs last Step Rest IH];
    intros M n V m All.
  - apply wp_ret. exists [], V. rewrite Nat.add_0_r.
    split; [constructor|]. split; [exact All|]. intros f _. now apply wp_ret.
  - cbn [run_edits]. apply wp_chain. eapply wp_mono;
      [apply NativeKernelContainerHistory.observe_step;
       exact (fact_step E fs k M n V m xs cap a ys size Fit All Step)| |].
    + intros [N i] r [Out [-> (es & W & Time & Next & Run)]].
      eapply wp_mono; [exact (IH N i W _ Next)| |].
      * intros s _ (more & U & Later & Final & Check).
        exists (es ++ more), U. rewrite length_app, Nat.add_assoc.
        split; [eapply ticks; eassumption|]. split; [exact Final|].
        intros f Cov. destruct (covers_app _ _ _ _ Cov) as [First Tail].
        apply wp_chain. eapply wp_mono; [exact (Run f First)| |intros ? ? []].
        intros v w [-> _]. exact (Check f Tail).
      * intros s e (pre & bad & rest & before & room & after & limit & more & U &
          Cut & Start & Bad & End & Later & Final & Check).
        exists (a :: pre), bad, rest, before, room, after, limit, (es ++ more), U.
        split; [cbn [app]; now rewrite Cut|]. split; [eapply with_fact; eassumption|].
        split; [exact Bad|]. split; [exact End|]. split; [eapply ticks; eassumption|].
        rewrite length_app, Nat.add_assoc. split; [exact Final|].
        intros f Cov. destruct (covers_app _ _ _ _ Cov) as [First Tail].
        apply wp_chain. eapply wp_mono; [apply NativeKernelContainerHistory.observe_step;
          exact (Run f First)| |intros ? ? [_ []]].
        intros v w [Seen [-> ->]]. eapply wp_mono; [exact (Check f Tail)|intros ? ? []|].
        intros u d [Eq [Same Trace]]. split; [exact Eq|]. split; [exact Same|].
        eapply failure_later; eassumption.
    + intros [N i] e [Out [Same (es & Time & Check)]].
      cbn [memory next] in Same, Time. subst N.
      exists [], a, ops, xs, cap, ys, size, es, V.
      split; [reflexivity|]. split; [constructor|]. split; [exact Step|]. split; [exact Rest|].
      split.
      * replace es with (es ++ []) by apply app_nil_r. eapply ticks; [exact Time|constructor].
      * split.
        -- eapply after_failed_copy; [exact All|eapply action_bound; exact Time|lia].
        -- intros f Cov. apply wp_chain.
           eapply wp_mono; [apply NativeKernelContainerHistory.observe_step;
             exact (Check f Cov)|intros ? ? [_ []]|].
           intros v d [Seen [-> Match]]. split; [reflexivity|]. split; [exact Match|].
           now constructor.
Qed.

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
  NativeKernelContainerSeparation NativeKernelContainerOperations.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

(* An arbitrary sequence of edits to any live buffer and erasures
   from the receiving table. The admissibility test runs once against
   the logical buffers and the original lender. No intermediate heap
   representation or allocator choices are inputs to the theorem. *)
Inductive sequence_ok p : buffers -> list operation -> buffers -> Prop :=
| no_more bs : sequence_ok p bs [] bs
| more bs op ds ops last : allowed p bs op ds -> sequence_ok p ds ops last ->
    sequence_ok p bs (op :: ops) last.

Fixpoint execute_operations (run : operation -> exec (list rv)) ops :=
  match ops with
  | [] => NativeCxxMachine.ret []
  | op :: rest =>
    xs <- run op ; xss <- execute_operations run rest ; NativeCxxMachine.ret (xs :: xss)
  end.

Inductive replies : list operation -> list (list rv) -> list (list rv) -> Prop :=
| no_replies : replies [] [] []
| reply op ops xs ys xss yss : agrees op xs ys -> replies ops xss yss ->
    replies (op :: ops) (xs :: xss) (ys :: yss).

Lemma advance_refl : forall g t, advances g t g t.
Proof. unfold advances. auto using incl_refl. Qed.

Lemma advance_trans : forall g t i u j v,
  advances g t i u -> advances i u j v -> advances g t j v.
Proof.
  intros g t i u j v [First A] [Rest B]. split; [eapply incl_tran; eassumption|lia].
Qed.

Definition completed p ops last g t n V m s results :=
  exists es W answers j tree,
    chronological n (next s) es /\ advances g t j tree /\
    live p last j tree s (State W (m + length es)) /\ replies ops results answers /\
    forall f, covers f m es ->
      wp (execute_operations (checker_operation p f) ops)
        (fun v reply_values => v = State W (m + length es) /\ reply_values = answers)
        (fun _ _ => False) (State V m).

(* Record the same first failing operation on both heaps. All earlier
   calls return matching replies. Neither run consults a later command. *)
Inductive fault_at p f : list operation -> command -> state -> state ->
    state -> exception_kind -> state -> exception_kind -> Prop :=
| failing_edit cmd s v s' e v' x :
    ends (source_operation p (ChangeBuffer cmd)) s (Raised s' e) ->
    ends (checker_operation p f (ChangeBuffer cmd)) v (Raised v' x) ->
    fault_at p f [] cmd s v s' e v' x
| earlier_call op prefix cmd s v s1 v1 xs ys s' e v' x :
    ends (source_operation p op) s (Returned s1 xs) ->
    ends (checker_operation p f op) v (Returned v1 ys) -> agrees op xs ys ->
    fault_at p f prefix cmd s1 v1 s' e v' x ->
    fault_at p f (op :: prefix) cmd s v s' e v' x.

Lemma observe_step : forall A (op : exec A) Q X s, wp op Q X s ->
  wp op (fun t r => ends op s (Returned t r) /\ Q t r)
    (fun t e => ends op s (Raised t e) /\ X t e) s.
Proof.
  intros A op Q X s [o [Run Good]]. exists o. split; [exact Run|]. destruct o; auto.
Qed.

Definition interrupted p bs ops last g t M n V m s e :=
  exists prefix cmd rest before after es W j tree,
    ops = prefix ++ ChangeBuffer cmd :: rest /\ sequence_ok p bs prefix before /\
    dispatch before cmd after /\ sequence_ok p after rest last /\ can_throw (action cmd) /\
    0 < length es /\ chronological n (next s) es /\ advances g t j tree /\
    live p before j tree s (State W (m + length es)) /\
    forall f, covers f m es ->
      wp (execute_operations (checker_operation p f) ops)
        (fun _ _ => False)
        (fun v x => v = State W (m + length es) /\ same_allocation (Some e) (Some x) /\
          fault_at p f prefix cmd (State M n) (State V m) s e v x) (State V m).

Theorem mixed_history : forall p bs ops last, valid_order p -> sequence_ok p bs ops last ->
  forall g t M n V m, live p bs g t (State M n) (State V m) ->
  wp (execute_operations (source_operation p) ops)
    (completed p ops last g t n V m)
    (interrupted p bs ops last g t M n V m) (State M n).
Proof.
  intros p bs ops last Order Path. induction Path as [bs|bs op ds ops last Legal Tail IH];
    intros g t M n V m Live.
  - apply wp_ret. exists [], V, [], g, t. rewrite Nat.add_0_r.
    split; [apply Nat.le_refl|]. split; [apply advance_refl|]. split; [exact Live|].
    split; [constructor|]. intros f _. now apply wp_ret.
  - cbn [execute_operations]. apply wp_chain.
    eapply wp_mono; [apply observe_step; exact (mixed_step p bs op ds g t M n V m Order Live Legal)| |].
    + intros [N i] xs [Out (es & W & ys & h & u & Time & First & Next & Match & Check)].
      apply wp_chain. eapply wp_mono; [exact (IH h u N i W _ Next)| |].
      * intros s results (fs & U & answers & j & tree & Later & Rest & Final & All & Run).
        apply wp_ret. exists (es ++ fs), U, (ys :: answers), j, tree.
        rewrite length_app, Nat.add_assoc.
        split; [eapply chronological_app; eauto|].
        split; [eapply advance_trans; eassumption|]. split; [exact Final|].
        split; [now constructor|]. intros f Cov. destruct (covers_app _ _ _ _ Cov) as [Start End].
        apply wp_chain. eapply wp_mono; [exact (Check f Start)| |intros ? ? []].
        intros v rs [-> ->]. apply wp_chain.
        eapply wp_mono; [exact (Run f End)| |intros ? ? []].
        intros z zs [-> ->]. now apply wp_ret.
      * intros s e (pre & cmd & rest & before & after & fs & U & j & tree &
          Cut & Prefix & Bad & Suffix & Throws & Count & Later & Rest & Final & Run).
        exists (op :: pre), cmd, rest, before, after, (es ++ fs), U, j, tree.
        split; [cbn [app]; now rewrite Cut|]. split; [eapply more; eassumption|].
        split; [exact Bad|]. split; [exact Suffix|]. split; [exact Throws|].
        split; [rewrite length_app; lia|]. split; [eapply chronological_app; eauto|].
        split; [eapply advance_trans; eassumption|]. rewrite length_app, Nat.add_assoc.
        split; [exact Final|]. intros f Cov. destruct (covers_app _ _ _ _ Cov) as [Start End].
        apply wp_chain. eapply wp_mono; [apply observe_step; exact (Check f Start)| |intros ? ? [_ []]].
        intros v rs [Seen [-> ->]]. apply wp_chain.
        eapply wp_mono; [exact (Run f End)|intros ? ? []|].
        intros z x [Eq [Same Trace]]. split; [exact Eq|]. split; [exact Same|].
        eapply earlier_call; eassumption.
    + intros [N i] e [Out (cmd & -> & Throws & Same & es & Count & Time & Check)].
      cbn [memory next] in Same, Time. subst N.
      inversion Legal as [bs' cmd' ds' Step|]; subst.
      exists [], cmd, ops, bs, ds, es, V, g, t.
      split; [reflexivity|]. split; [constructor|]. split; [exact Step|].
      split; [exact Tail|]. split; [exact Throws|]. split; [exact Count|]. split; [exact Time|].
      split; [apply advance_refl|]. split.
      * destruct Live as [Buffers [AB [CD [Placed [[T Bound D L] [U _ F K]]]]]].
        assert (B : below i M) by (eapply below_later; [exact Bound|eapply chronological_bounds; exact Time]).
        split.
        -- destruct Buffers as [Rep Apart]. split; [intros; eapply Rep; eassumption|exact Apart].
        -- split; [exact AB|]. split; [exact CD|]. split; [exact Placed|].
           split; constructor; assumption.
      * intros f Cov. apply wp_chain.
        assert (Fail : wp (checker_operation p f (ChangeBuffer cmd))
          (fun _ _ => False)
          (fun v x => v = State V (m + length es) /\ same_allocation (Some e) (Some x)) (State V m)).
        { apply wp_chain. eapply wp_mono; [exact (Check f Cov)|intros ? ? []|auto]. }
        eapply wp_mono; [apply observe_step; exact Fail|intros ? ? [_ []]|].
        intros v x [Seen [Eq Same]]. split; [exact Eq|]. split; [exact Same|].
        now constructor.
Qed.

(* Freshness for the interpreted Builder depends on the addresses in the
   heap. It does not require reconstructing the caller's lifetime history. *)
From Stdlib Require Import List Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeKernelOrderedTableInsert NativeKernelMemoryEntry NativeKernelExpressionRead
  NativeKernelExpressionExit NativeKernelExpressionScan NativeKernelScannedSubtraction
  NativeKernelSubtractAgreement NativeKernelSubtractWords NativeKernelDepth
  NativeKernelPredictDiagnostic NativeKernelWalkDecision NativeKernelWalkAttempts.
Import ListNotations.
Local Open Scope nat_scope.

Fixpoint first_fresh_clock (V : heap) :=
  match V with
  | [] => 0
  | (a,_) :: tail => Nat.max (S a) (first_fresh_clock tail)
  end.

Lemma fresh_clock_exact : forall V n, first_fresh_clock V <= n <-> below n V.
Proof.
  induction V as [|[a c] V IH];intro n.
  - split;[intros _;apply below_nil|intros _;apply Nat.le_0_l].
  - cbn [first_fresh_clock]. rewrite Nat.max_lub_iff,IH. split.
    + intros [Bound Rest]. exact (below_cons _ _ _ _ Rest Bound).
    + intro Bound. split.
      * apply (Bound a c). cbn [lookup]. now rewrite Nat.eqb_refl.
      * exact (below_tail _ _ _ _ Bound).
Qed.

Local Opaque builder_subtract scan_operands.

Lemma fresh_execution : forall E low under image left right x D y visits last V n,
  row_decision D x y visits last ->
  scan_operands E low under image V left right = Some (([],x),(D,y)) ->
  first_fresh_clock V <= n ->
  let s := State V n in
  exists o, ends (builder_subtract E left right) s o /\
    (forall d z, builder_subtract E left right d s = Some z -> z = o) /\
    source_matches E D x y last o /\
    memory (exit_state s o) = V /\ n <= next (exit_state s o).
Proof.
  intros * Decision Scan Fresh s.
  apply fresh_clock_exact in Fresh.
  destruct (scan_operands_sound _ _ _ _ _ _ _ _ _ _ _ Scan)
    as [[L [FR [I X]]] [[H [FD [J Y]]] _]].
  apply inspect_expression_exact in L,H.
  destruct (word_subtraction E left right [] x D y V n Fresh L H FR I X FD J Y)
    as [o [[k Finish] Post]].
  exists o. split;[now exists k|]. split.
  - intros d z Done. destruct (completed_subtraction _ _ _ _ _ _ Done) as [j More].
    specialize (More (j+k) ltac:(lia)). unfold s in More.
    rewrite Finish in More by lia. now injection More.
  - destruct o as [t result|t e| |];try contradiction.
    + pose proof (word_prediction _ _ _ _ _ I FR FD X Y (proj2 (proj2 Post))) as Eq.
      split;[exact (conj Eq (decision_reply _ _ _ _ _ _ Decision Eq))|].
      exact (conj (proj1 Post) (proj1 (proj2 Post))).
    + pose proof (proj2 (proj2 Post)) as Bad.
      pose proof (kernel_refused _ _ _ _ _ _ _ (Finish k (le_n k)) Bad) as Service.
      exact (conj (conj Bad Service) (conj (proj1 Post) (proj1 (proj2 Post)))).
Qed.

Definition clock_replay E V left right D x y last :=
  forall n, (first_fresh_clock V <= n <-> below n V) /\
  (first_fresh_clock V <= n ->
    let s := State V n in
    (exists o, ends (builder_subtract E left right) s o /\
      (forall d z, builder_subtract E left right d s = Some z -> z = o) /\
      source_matches E D x y last o /\ memory (exit_state s o) = V /\
      n <= next (exit_state s o)) /\
    (forall count, exists os t, attempts E left right s os t /\ length os = count) /\
    forall os t, attempts E left right s os t ->
      Forall (source_matches E D x y last) os /\ memory t = V /\ n <= next t).

Theorem replay_from_clock : forall E low under image left right x D y visits last V,
  row_decision D x y visits last ->
  scan_operands E low under image V left right = Some (([],x),(D,y)) ->
  clock_replay E V left right D x y last.
Proof.
  intros * Decision Scan n. split;[apply fresh_clock_exact|].
  intros Fresh s. unfold s. clear s.
  split;[exact (fresh_execution _ _ _ _ _ _ _ _ _ _ _ _ _ Decision Scan Fresh)|].
  split.
  - intro count. revert n Fresh. induction count as [|count IH];intros n Fresh.
    + exists [],(State V n). split;[constructor|reflexivity].
    + destruct (fresh_execution _ _ _ _ _ _ _ _ _ _ _ _ _ Decision Scan Fresh)
        as (o & [d Done] & _ & _ & Keep & Time).
      destruct (exit_state (State V n) o) as [W m] eqn:Exit.
      cbn [memory next] in Keep,Time. subst W.
      destruct (IH m (Nat.le_trans _ _ _ Fresh Time)) as (os & t & Tail & Size).
      exists (o::os),t. split;[|cbn;now rewrite Size].
      eapply NextAttempt;[exact (Done d (le_n d))|now rewrite Exit].
  - intros os. revert n Fresh. induction os as [|o os IH];intros n Fresh t Run.
    + inversion Run;subst. split;[constructor|]. split;reflexivity.
    + inversion Run as [|? d ? ? ? Done Tail];subst.
      destruct (fresh_execution _ _ _ _ _ _ _ _ _ _ _ _ _ Decision Scan Fresh)
        as (u & _ & Unique & Match & Keep & Time).
      specialize (Unique _ _ Done). subst u.
      destruct (exit_state (State V n) o) as [W m].
      cbn [memory next] in Keep,Time. subst W.
      destruct (IH m (Nat.le_trans _ _ _ Fresh Time) t Tail) as (Rest & Same & Later).
      split;[now constructor|]. exact (conj Same (Nat.le_trans _ _ _ Time Later)).
Qed.

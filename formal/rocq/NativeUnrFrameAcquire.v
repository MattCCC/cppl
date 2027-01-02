(* The caller makes the request on its own clock. A missing copy
   source cannot be reported as a refusal by the allocator. *)
From Stdlib Require Import List Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrPlatforms NativeUnrScope NativeUnrAnswering NativeUnrBufferMachine
  NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableProjection NativeUnrTableLoan
  NativeUnrTableRouting NativeUnrKernelMembers.
From CppL Require NativeUnrFrameHost NativeUnrFrameAddresses NativeUnrFrameHistory
  NativeUnrTableSorted NativeUnrBufferReply NativeUnrIntegratedExecution.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Module T := NativeUnrTableSorted.
Module Q := NativeUnrTableRouting.
Module X := NativeUnrIntegratedExecution.
Local Abbreviation G := T.sorted_table.
Local Abbreviation launch i init pi := (Calling Q.point i init pi).
Local Abbreviation path s es y := (NativeUnrTarget.path G s es (Within Q.point y)).
Local Abbreviation project := NativeUnrFrameAddresses.project.
Local Abbreviation request E tau ds k K own h :=
  ((E,(tau,H.PRunning (Acquire ds k) K own h)) : B.point).

Local Abbreviation aligned i := (shadow drawing reply event count (stepping i)
  Q.point event Q.stepP (Q.observes i) Q.clock Q.policy Q.below Q.reflects).

(* Keep the original label on every interval, including intervals inside
   cleanup where the caller and the member need not take the same steps. *)
Lemma suffix : forall y es v, walk Q.point event Q.stepP y es v ->
  forall i pi d tail gs z w, Q.observes i y d -> aligned i pi y d (es ++ tail) gs z w ->
  exists at_source fs, Q.observes i v at_source /\ aligned i pi v at_source tail fs z w.
Proof.
  intros y es v Run. induction Run as [y|y a x es v Step Run IH];
    intros i pi d tail gs z w Obs Trace; cbn [app] in Trace.
  - exists d,gs. auto.
  - inversion Trace as [|? ? ? u ? ? ? ? Move [Next _] Rest
      |? ? ? u ? ? ? ? ? ? Move _ _ Next _ _ Rest]; subst;
      rewrite Step in Move; injection Move as <-; eapply IH; eassumption.
Qed.

Definition resume E tau ds k K own h : B.point :=
  (E,(tau,match serve E (next (client h)) 0 ds with
    | None => H.PRunning k K own (ticked h)
    | Some e => H.PUnwound e K own (ticked h) end)).

Local Lemma direct : forall y i d E tau ds k K own h,
  NativeUnrFrameHost.linked (snd y) -> Q.observes i y d ->
  project y = request E tau ds k K own h ->
  let n := next (client h) in
  E = allocator (environment i) /\ Q.clock y = n /\ Q.policy y = reply_at E /\
  Q.exitP y = None /\
  match Q.prepare (fst y) (snd y) with
  | None => Q.stepP y = None
  | Some _ => exists z, Q.stepP y = Some (RequestAt n 0 ds,z) /\
      project z = resume E tau ds k K own h /\ Q.clock z = S n
  end.
Proof.
  intros [r [[[b [s x|P0 m ctx st|s x]] c rs u] n]] i d E tau ds k K own h Link View Eq;
    [contradiction| |].
  all: change (c = request E tau ds k K own h) in Eq.
  - destruct Link as [Off _]. change (at_table c = true) in Off. rewrite Eq in Off. discriminate.
  - change (c = x) in Link. subst c x. destruct n as [|n].
    2: { destruct View as [View _]. cbn [snd P.observes A.active] in View.
         destruct (P.pending_tick _ _ _ _ (proj2 View)) as (q & Step & _).
         discriminate. }
    split; [exact (proj1 (T.observed_client _ _ _ _ View))|].
    split; [unfold Q.clock,P.clock; now rewrite Nat.add_0_r|].
    split; [reflexivity|]. split; [reflexivity|].
    cbn [fst snd]. unfold Q.stepP.
    destruct b; destruct (Q.prepare _ _); try reflexivity.
    all: eexists; split; [reflexivity|]; split; [reflexivity|];
      unfold Q.clock,P.clock; rewrite Nat.add_0_r;
      change (B.clock (resume E tau ds k K own h) = S (next (client h)));
      unfold resume; destruct (serve E (next (client h)) 0 ds); reflexivity.
Qed.

Definition serviced i init pi es y tau ds k K own h :=
  let E := allocator (environment i) in let n := next (client h) in
  pi n = reply_at E n /\
  serve (environment (NativeUnrEveryPlatform.answered i pi)) n 0 ds = serve E n 0 ds /\
  X.paid (environment i) n 0 ds /\
  exists z, Q.stepP y = Some (RequestAt n 0 ds,z) /\
    path (launch i init pi) (es ++ [RequestAt n 0 ds]) z /\
    project z = resume E tau ds k K own h /\ Q.clock z = S n.

Definition reflects_request sym i init pi es y tau ds k K own h :=
  match Q.prepare (fst y) (snd y) with
  | None => Q.stepP y = None /\ ~ Q.supplied_copy (fst y) (snd y) /\
      ~ at_entry G sym (launch i init pi)
  | Some _ => serviced i init pi es y tau ds k K own h
  end.

Theorem issue : forall sym i init pi es y E tau ds k K own h,
  start G source_octets sym (launch i init pi) ->
  path (launch i init pi) es y -> project y = request E tau ds k K own h ->
  E = allocator (environment i) /\ reflects_request sym i init pi es y tau ds k K own h.
Proof.
  intros sym i init pi es [r v] E tau ds k K own h Start Path Eq.
  pose proof (proj1 (T.same_table_paths _ _ Start _ _) Path) as Run.
  destruct (T.table_prefix _ _ _ _ Start Run)
    as (a & sigma & policy & rest & d & Entry & _ & _ & _ & _ & [_ Match] & Walk & View & _).
  injection Entry as <- <- <-.
  destruct (NativeUnrFrameHost.prefix _ _ _ _ _ Start Path) as [[Link _] _].
  destruct (direct (r,v) _ _ _ _ _ _ _ _ _ Link View Eq) as (-> & Time & Label & Exit & Next).
  split; [reflexivity|]. unfold reflects_request.
  destruct (Q.prepare (fst (r,v)) (snd (r,v))) eqn:Prep.
  - destruct Next as (z & Step & At & Tick).
    pose proof (NativeUnrFrameHistory.extend_walk Q.point Q.stepP _ _ _ _ _ Walk Step) as More.
    destruct (Match _ _ More) as (gs & w & _ & _ & Trace).
    assert (First : Q.observes i (Q.initial i init) (begun i init)).
    { destruct Start as (checker & j & seed & plan & _ & _ & Ow & Fit & _ & _ & Same).
      injection Same as <- <- <-. split; [apply P.first; assumption|intros Bad; discriminate]. }
    assert (Later : Q.clock (r,v) < Q.clock z).
    { rewrite Time,Tick. apply Nat.lt_succ_diag_r. }
    destruct (suffix _ _ _ Walk _ _ _ _ _ _ _ First Trace) as (src & events & AtSource & Last).
    assert (Reply : pi (Q.clock (r,v)) = Q.policy (r,v) (Q.clock (r,v))).
    { inversion Last as [|? ? ? u ? ? ? ? Move [Seen _] Rest
        |? ? ? u ? ? ? ? ? ? Move _ _ Seen _ Answer Rest]; subst; inversion Rest; subst.
      - unfold Q.clock in Later. rewrite <- (P.on_time _ _ _ (proj1 AtSource)), <- (P.on_time _ _ _ (proj1 Seen)) in Later.
        exact (False_rect _ (Nat.lt_irrefl _ Later)).
      - exact (Answer _ (conj (le_n _) Later)). }
    rewrite Time,Label in Reply.
    split; [exact Reply|]. split.
    + rewrite answered_environment. exact (NativeUnrBufferReply.reply_serves _ _ _ Reply 0 ds).
    + split; [apply X.paid_here|]. exists z. split; [exact Step|]. split; [|exact (conj At Tick)].
      apply (proj2 (T.same_table_paths _ _ Start _ _)).
      refine (X.through Q.host _ _ _ _ _ Run _).
      econstructor; [exists z; exact (conj Step eq_refl)|constructor].
  - split; [exact Next|]. split.
    + intro Source. destruct (Q.prepared _ _ Source). congruence.
    + intros (j & _ & _ & _ & _ & All).
      destruct (All _ _ Path) as [_ Progress].
      change (observe_exit G (Within Q.point (r,v)) = None) in Exit.
      rewrite Exit in Progress. destruct Progress as (u & e & [[_ (z & Move & _)]|[Bad _]]).
      * rewrite Next in Move. discriminate.
      * apply Bad. apply T.live_table. do 3 eexists. exact (conj Start Run).
Qed.

(* The Scope destructor tests its flag and may increment the fuel.
   Even a class conversion in that test ends in a scalar initialization.
   Its actual execution cannot ask for another allocation. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxMachine NativeCxxSemantics NativeCxxInteger NativeCxxPlatform NativeKernelProgram
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrPlatforms NativeUnrHost
  NativeUnrEveryPlatform NativeUnrBufferJoin NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferHandlers NativeUnrBufferFuel NativeUnrBufferUnwind NativeUnrTableSearch.
From CppL Require NativeCxxLogic NativeUnrLibrary NativeUnrSource NativeUnrCalls.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).

Lemma flag_scalar : forall v w, coerce kernel_layout conversion_depth (RInt KBool) v = Some w ->
  copying v <> CopyMoved -> forall k, L.copy v k = k v.
Proof.
  intros v w Convert Valid k. destruct v; try reflexivity; try discriminate Convert;
    try solve [exfalso; apply Valid; reflexivity].
  match goal with xs : list value |- _ => destruct xs as [|u [|r more]] end;
    try discriminate Convert; destruct u; try reflexivity; try discriminate Convert.
  exfalso. apply Valid. reflexivity.
Qed.

Section Unwinding.
Variable i : invocation.
Hypothesis Check : checking i.
Hypothesis Ow : owed i.
Variable E : platform.
Local Abbreviation quiet := (goes E enter open []).

Lemma cleanup_read : forall p k K s, visited i (Running (Load p k) K s) ->
  exists v, fetch (memory s) p = Some v /\ NativeCxxLogic.proper v = true /\
    visited i (Running (k v) K s).
Proof.
  intros p k K s At. destruct (read_next i Check Ow _ _ _ _ At) as (v & Read & Go).
  exists v. refine (conj Read (conj _ Go)).
  pose proof (no_fault i Check Ow _ _ _ Access At) as Ok.
  cbn [perform] in Ok. rewrite Read in Ok. destruct v; first [reflexivity|contradiction].
Qed.

Lemma flag_quiet : forall p k K s, visited i (Running (Invoke 28 [RLoc p] k) K s) ->
  exists w, visited i (Running (k (RVal w)) K s) /\
    quiet (Running (Invoke 28 [RLoc p] k) K s) (Running (k (RVal w)) K s).
Proof.
  intros p k K s At. apply calls in At. rewrite flag_body in At. apply noexcept_body in At.
  cbn [L.into L.obtain L.sequel L.load] in At.
  destruct (cleanup_read _ _ _ _ At) as (v & Read & Good & Found).
  destruct (copy_next i Check Ow _ _ _ _ Found) as (t & Same & Got).
  cbn [L.initialize] in Got. unfold L.given in Got.
  destruct (coerce _ _ _ _) as [w|] eqn:Convert; [|exact (False_rect _ (cannot_stick i Check Ow _ _ _ Got))].
  assert (Valid : copying v <> CopyMoved).
  { intro Bad. unfold L.copy in Found. rewrite Bad in Found. exact (cannot_stick i Check Ow _ _ _ Found). }
  rewrite (flag_scalar _ _ Convert Valid) in Found.
  cbn [L.initialize] in Found. unfold L.given in Found. rewrite Convert in Found.
  exists w. split.
  - exact (proceed i _ (Action Control) _ (resume i _ _ _ Found) (fun _ => eq_refl)).
  - eapply (goes_step _ _ _ _ (Action Control) _ _ []);[intro; reflexivity|].
    rewrite flag_body. eapply (goes_step _ _ _ _ (Action Control) _ _ []);[intro; reflexivity|].
    cbn [L.into L.obtain L.sequel L.load].
    refine (goes_load _ _ _ _ _ _ _ _ _ _ Read Good _).
    rewrite (flag_scalar _ _ Convert Valid). cbn [L.initialize]. unfold L.given. rewrite Convert.
    eapply (goes_step _ _ _ _ (Action Control) _ _ []);[intro; reflexivity|].
    eapply (goes_step _ _ _ _ (Action Control) _ _ []);[intro; reflexivity|].
    apply goes_here.
Qed.

Lemma truth_selected : forall v k K s, visited i (Running (L.truthy v k) K s) ->
  exists yes, L.truthy v k = k yes.
Proof.
  intros v k K s At. destruct v; try solve [exfalso; exact (cannot_stick i Check Ow _ _ _ At)].
  all: try match goal with t : ikind |- _ => destruct t end.
  all: first [eexists; reflexivity|exfalso; exact (cannot_stick i Check Ow _ _ _ At)].
Qed.

Lemma branch_quiet : forall p K s,
  let c := Text.truth (casts kernel_tables) (RLoc (entered_flag p)) (condition_cont p) in
  visited i (Running c K s) ->
  exists yes, visited i (Running (condition_cont p yes) K s) /\
    quiet (Running c K s) (Running (condition_cont p yes) K s).
Proof.
  intros p K s c At. unfold c in *. cbn [Text.truth L.read L.sequel L.load] in At |- *.
  destruct (cleanup_read _ _ _ _ At) as (v & Read & Good & T).
  lazymatch type of T with visited _ (Running ?cmd _ _) =>
    enough (After : exists yes, visited i (Running (condition_cont p yes) K s) /\
      quiet (Running cmd K s) (Running (condition_cont p yes) K s)) end.
  { destruct After as (yes & Next & Run). exists yes. split;[exact Next|].
    exact (goes_load E enter open _ _ _ _ _ _ _ Read Good Run). }
  destruct v; cbn beta iota in T |- *; try solve [destruct (truth_selected _ _ _ _ T) as (yes & Truth);
    exists yes; rewrite Truth in T |- *; split;[exact T|apply goes_here]].
  assert (Casts : casts kernel_tables = [(9%positive,28%positive)]) by (vm_compute; reflexivity).
  rewrite Casts in T |- *. cbn [for_class] in T |- *.
  destruct (Pos.eqb _ _) eqn:C; [|exact (False_rect _ (cannot_stick i Check Ow _ _ _ T))].
  destruct (flag_quiet _ _ _ _ T) as (w & Truth & Branch).
  destruct (truth_selected _ _ _ _ Truth) as (yes & Eq). exists yes.
  rewrite <- Eq.
  exact (conj Truth Branch).
Qed.

Lemma peek_quiet : forall p v k K s z, fetch (memory s) p = Some v ->
  quiet (Running (k v) K s) z -> quiet (Running (Peek p k) K s) z.
Proof.
  intros * Read Next. refine (goes_step _ _ _ _ (Action Access) _ _ [] _ Next).
  intro n. cbn [NativeUnrMachine.step perform]. rewrite Read. reflexivity.
Qed.

Lemma increase_quiet : forall p K s, visited i (Running (increase p) K s) ->
  exists t, visited i (Running finish_cleanup K t) /\
    quiet (Running (increase p) K s) (Running finish_cleanup K t).
Proof.
  intros p K s At. cbn [increase L.compound L.read L.sequel L.done L.load] in At |- *.
  destruct (cleanup_read _ _ _ _ At) as (x & Read & Good & Go).
  destruct x as [k z| | | | | | | | | | | | | | | | | | | |];
    try solve [exfalso; exact (cannot_stick i Check Ow _ _ _ Go)].
  cbn [L.binary L.integer] in Go.
  destruct (arith BAdd k z (KI 32) 1) as [[l y]|] eqn:Add; [|exact (False_rect _ (cannot_stick i Check Ow _ _ _ Go))].
  destruct (peek_next i Check Ow _ _ _ _ Go) as (old & Peeked & Written).
  rewrite Read in Peeked. injection Peeked as <-.
  change (visited i (Running (Write false (left_at p) (VInt k (convert k y)) finish_cleanup) K s)) in Written.
  pose proof (no_fault i Check Ow _ _ _ Access Written) as Ok.
  cbn [perform] in Ok. destruct (assign _ _ _ _) as [M|] eqn:Write;[|contradiction].
  exists (State M (next s)). split.
  - refine (proceed i _ (ChangeCell false (left_at p) (VInt k (convert k y))) _ Written _).
    intro n. cbn [NativeUnrMachine.step perform]. rewrite Write. reflexivity.
  - refine (goes_load _ _ _ _ _ _ _ _ _ _ Read Good _). cbn [L.binary L.integer]. rewrite Add.
    refine (peek_quiet _ _ _ _ _ _ Read _).
    refine (goes_write _ _ _ _ _ _ _ _ _ _ _ _ Write _). apply goes_here.
Qed.

Lemma condition_quiet : forall p yes K s,
  visited i (Running (condition_cont p yes) K s) ->
  exists t, visited i (Running finish_cleanup K t) /\
    quiet (Running (condition_cont p yes) K s) (Running finish_cleanup K t).
Proof.
  intros p yes K s At. rewrite condition_result in At |- *. destruct yes.
  - destruct (peek_next i Check Ow _ _ _ _ At) as (v & Read & Found).
    rewrite actual_increment in Found.
    destruct (increase_quiet _ _ _ Found) as (t & Done & Run).
    exists t. split;[exact Done|].
    eapply (goes_step _ _ _ _ (Action Access) _ _ []).
    + intro n. cbn [NativeUnrMachine.step perform]. rewrite Read. reflexivity.
    + rewrite actual_increment. exact Run.
  - exists s. split;[exact At|apply goes_here].
Qed.

Lemma fuel_quiet : forall ex p K s,
  visited i (Unwound ex (fuel_cleanup p :: K) s) ->
  exists t, visited i (Unwound ex K t) /\
    quiet (Unwound ex (fuel_cleanup p :: K) s) (Unwound ex K t).
Proof.
  intros ex p K s At.
  pose proof (proceed i _ (Action Destroy)
    (Running (Invoke 25 [RLoc p] (fun _ => Cleaned)) (Unwinding ex :: K) s) At
    (fun _ => eq_refl)) as Invoked.
  apply calls in Invoked. rewrite fuel_body in Invoked. apply noexcept_body in Invoked.
  destruct (branch_quiet p _ _ Invoked) as (yes & Go & Branch).
  destruct (condition_quiet p yes _ _ Go) as (t & Done & Finish).
  exists t. split.
  - pose proof (proceed i _ (Action Control) (Running Cleaned (Unwinding ex :: K) t)
      (resume i _ _ _ Done) (fun _ => eq_refl)) as Last.
    exact (proceed i _ (Action Destroy) _ Last (fun _ => eq_refl)).
  - eapply (goes_step _ _ _ _ (Action Destroy) _ _ []);[intro; reflexivity|].
    eapply (goes_step _ _ _ _ (Action Control) _ _ []);[intro; reflexivity|].
    rewrite fuel_body. eapply (goes_step _ _ _ _ (Action Control) _ _ []);[intro; reflexivity|].
    refine (goes_on _ _ _ [] _ _ [] _ Branch _).
    refine (goes_on _ _ _ [] _ _ [] _ Finish _).
    eapply (goes_step _ _ _ _ (Action Control) _ _ []);[intro; reflexivity|].
    eapply (goes_step _ _ _ _ (Action Control) _ _ []);[intro; reflexivity|].
    eapply (goes_step _ _ _ _ (Action Destroy) _ _ []);[intro; reflexivity|].
    apply goes_here.
Qed.

End Unwinding.

Definition can_unwind (f : NativeUnrMachine.frame) :=
  match f with Noexcept | Unwinding _ => False | _ => True end.

(* Both noexcept and a second exception during cleanup would terminate.
   Every other reachable storage unwind reaches the caller unchanged in
   its allocator trace, including the two concrete destructor calls. *)
Lemma storage_quiet : forall i K, Forall handler_or_cleanup K ->
  forall G sigma ex s, checking i -> owed i -> storage_failure ex = true ->
  led i G (sigma,Unwound ex K s) -> forall E,
  Forall can_unwind K /\
    exists t, goes E enter open [] (Unwound ex K s) (Stopped (Raised t ex)).
Proof.
  intros i K Pass. induction Pass as [|f K F _ IH];intros G sigma ex s Check Ow Fail Run E.
  { split;[constructor|]. exists s. eapply (goes_step _ _ _ _ (Action Unwind) _ _ []);
      [intro;reflexivity|apply goes_here]. }
  destruct f.
  - destruct (NativeCxxMachine.release a s) as [t|] eqn:Release.
    2: { exfalso. eapply (checking_safe i _ (sigma,Stopped Undefined) Check Ow);[|left;reflexivity].
         eapply unwound_one;[exact Run|]. cbn [NativeUnrMachine.unwind]. rewrite Release. reflexivity. }
    assert (Step : NativeUnrMachine.unwind ex (Automatic a :: K) s = (EndCell a,Unwound ex K t))
      by (cbn [NativeUnrMachine.unwind];now rewrite Release).
    destruct (IH _ _ ex t Check Ow Fail (unwound_one _ _ _ _ _ _ _ _ Run Step) E)
      as (Clear & u & Tail).
    split;[constructor;[exact I|exact Clear]|]. exists u.
    refine (goes_step _ _ _ _ (EndCell a) _ _ [] _ Tail).
    intro. cbn [NativeUnrMachine.step]. now rewrite Step.
  - specialize (F ex Fail).
    assert (Step : NativeUnrMachine.unwind ex (Handler h :: K) s = (Action Unwind,Unwound ex K s))
      by (cbn [NativeUnrMachine.unwind];now rewrite F).
    destruct (IH _ _ ex s Check Ow Fail (unwound_one _ _ _ _ _ _ _ _ Run Step) E)
      as (Clear & u & Tail).
    split;[constructor;[exact I|exact Clear]|]. exists u.
    refine (goes_step _ _ _ _ (Action Unwind) _ _ [] _ Tail).
    intro. cbn [NativeUnrMachine.step]. now rewrite Step.
  - exact (False_rect _ (checking_safe _ _ _ Check Ow
      (unwound_one _ _ _ _ _ _ _ _ Run eq_refl) (or_intror eq_refl))).
  - destruct F as (j & p & [->| ->] & ->).
    + destruct (NativeUnrBufferUnwind.cleanup_step _ _ _ _ _ _ _ Run) as [H Back].
      destruct (IH H sigma ex s Check Ow Fail Back E) as (Clear & u & Tail).
      split;[constructor;[exact I|exact Clear]|]. exists u.
      eapply (goes_step _ _ _ _ (Action Destroy) _ _ []);[intro;reflexivity|].
      eapply (goes_step _ _ _ _ (Action Control) _ _ []);[intro;reflexivity|].
      rewrite death_return. eapply (goes_step _ _ _ _ (Action Control) _ _ []);[intro;reflexivity|].
      eapply (goes_step _ _ _ _ (Action Destroy) _ _ []);[intro;reflexivity|exact Tail].
    + destruct (fuel_quiet i Check Ow E ex p K s (ex_intro _ G (ex_intro _ sigma Run)))
        as (t & (H & sigma' & Back) & Fuel).
      destruct (IH H sigma' ex t Check Ow Fail Back E) as (Clear & u & Tail).
      split;[constructor;[exact I|exact Clear]|]. exists u.
      exact (goes_on _ _ _ [] _ _ [] _ Fuel Tail).
  - exact (False_rect _ (checking_safe _ _ _ Check Ow
      (unwound_one _ _ _ _ _ _ _ _ Run eq_refl) (or_intror eq_refl))).
  - destruct (IH _ _ ex s Check Ow Fail (unwound_one _ _ _ _ _ _ _ _ Run eq_refl) E)
      as (Clear & u & Tail).
    split;[constructor;[exact I|exact Clear]|]. exists u.
    eapply (goes_step _ _ _ _ (Action Unwind) _ _ []);[intro;reflexivity|exact Tail].
  - destruct (IH _ _ ex s Check Ow Fail (unwound_one _ _ _ _ _ _ _ _ Run eq_refl) E)
      as (Clear & u & Tail).
    split;[constructor;[exact I|exact Clear]|]. exists u.
    eapply (goes_step _ _ _ _ (Action Unwind) _ _ []);[intro;reflexivity|exact Tail].
Qed.

From CppL Require Import NativeUnrBufferReview NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferClosures NativeUnrAdaptive NativeUnrTablePickedHost.
From CppL Require NativeUnrTablePathReturn.
Local Abbreviation source i := (course drawing reply event count (stepping i)).

Lemma unwind_trace : forall i G sigma ex K s pi es z, checking i -> owed i ->
  storage_failure ex = true -> led i G (sigma,Unwound ex K s) ->
  source i pi (sigma,Unwound ex K s) es z -> requests es = [].
Proof.
  intros * Check Ow Fail Run Prefix.
  assert (Exit : Forall handler_or_cleanup K).
  { destruct (@frames_from with_exits with_closures i Ow (include_all _ _) (@entry_reviewed with_exits)
      G _ Run) as [g [Stack _]].
    clear - Stack. induction K as [|f K IH]; [constructor|].
    constructor; [exact (saved_exit _ _ (proj1 Stack))|exact (IH (proj2 Stack))]. }
  destruct (storage_quiet _ _ Exit _ _ _ _ Check Ow Fail Run (replying (environment i) pi))
    as (_ & t & Quiet).
  rewrite NativeUnrCalls.same_entered, NativeUnrCalls.same_opened in Quiet.
  destruct (leads_course i pi _ _ _ Quiet sigma) as (ws & tau & Whole & Paid).
  destruct (NativeUnrTablePathReturn.common_prefix _ _ _ _ _ Whole _ _ Prefix)
    as [(suffix & Eq & Tail)|(suffix & Eq & Tail)].
  - inversion Tail as [|? ? ? ? ? Bad];subst;[now rewrite app_nil_r|discriminate Bad].
  - unfold requests in Paid. rewrite Eq,flat_map_app in Paid. exact (proj1 (app_eq_nil _ _ Paid)).
Qed.

Lemma no_later_acquire : forall i G sigma ex K s pi es rho ds f J t,
  checking i -> owed i -> storage_failure ex = true -> led i G (sigma,Unwound ex K s) ->
  source i pi (sigma,Unwound ex K s) es (rho,Running (Acquire ds f) J t) -> False.
Proof.
  intros * Check Ow Fail Run Prefix.
  assert (More : exists z, source i pi (rho,Running (Acquire ds f) J t)
      [RequestAt (next t) 0 ds] z).
  { eexists. eapply Go;[|constructor].
    unfold stepping,pace. cbn [NativeUnrMachine.step perform fst snd].
    reflexivity. }
  destruct More as [z Step].
  pose proof (unwind_trace _ _ _ _ _ _ _ _ _ Check Ow Fail Run
    (course_app _ _ _ _ _ _ _ _ _ _ _ Prefix Step)) as NonePaid.
  unfold requests in NonePaid. rewrite flat_map_app in NonePaid.
  destruct (app_eq_nil _ _ NonePaid) as [_ Impossible]. discriminate Impossible.
Qed.

(* At a reached choice the already executed prefix fixes neither the
   next Arrange pick nor the next Choose reply. Preserve the allocator
   and the complete client and member state while changing that choice. *)
From Stdlib Require Import List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxOrder NativeCxxOrderBridge NativeCxxPermutations
  NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrScope NativeUnrMachine NativeUnrHost NativeUnrClosed NativeUnrAdaptive
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrAnswering NativeUnrSortedAnswering
  NativeUnrBufferMachine NativeUnrBufferSource NativeUnrBufferHost NativeUnrBufferJoin
  NativeUnrKernelMembers NativeUnrBufferEndpoint NativeUnrBufferReturn NativeUnrBufferSorted
  NativeUnrFreshHost NativeUnrIntegrated.
From CppL Require NativeUnrChoices NativeUnrAdequacy NativeUnrOrder NativeUnrLibrary.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Module L := NativeUnrLibrary.
Module B := NativeUnrBufferEndpoint.
Module H := NativeUnrBufferHost.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).

Definition schedule (t tau : nat -> nat) (y : point) : point :=
  (turning (fst y) t, (tau, snd (snd y))).

Local Abbreviation one E := (pstep E enter open (kernel_buffer E) join (member E)).
Local Abbreviation at_time p := (H.time ((fun _ => 0),p)).

Lemma past_step : forall E p e q pick pick' t,
  one E pick p = Some (e,q) ->
  (parranges p = true -> pick' = pick) ->
  (at_time p < at_time q ->
    t (at_time p) = turn E (at_time p)) ->
  one (turning E t) pick' p = Some (e,q).
Proof.
  intros E [c K own h|ex K own h|m x|o] e q pick pick' t Step Same Agree; try exact Step.
  destruct c; try exact Step.
  - cbn [pstep pperform] in Step. injection Step as <- <-.
    assert (T : t (next (client h)) = turn E (next (client h)))
      by (apply Agree; exact (Nat.lt_succ_diag_r _)).
    cbn [pstep pperform]. change (turn (turning E t)) with t. now rewrite T.
  - rewrite (Same eq_refl). exact Step.
Qed.

Lemma reschedule_step : forall y e z, stepP y = Some (e,z) ->
  forall t tau, (B.clock y < B.clock z -> t (B.clock y) = turn (fst y) (B.clock y)) ->
  exists sigma, stepP (schedule t sigma y) = Some (e, schedule t tau z).
Proof.
  intros [E [rho p]] e z Step t tau Agree.
  unfold stepP, advance, ppace in Step. cbn [fst snd] in Step.
  destruct (one E (rho 0) p) as [[op q]|] eqn:One; [|discriminate].
  injection Step as <- <-.
  set (sigma := if parranges p then fun n => match n with 0 => rho 0 | S k => tau k end else tau).
  exists sigma.
  assert (Pick : parranges p = true -> sigma 0 = rho 0) by (unfold sigma; intros ->; reflexivity).
  assert (Next : if parranges p then (fun n => sigma (S n)) = tau else sigma = tau)
    by (unfold sigma; destruct (parranges p); reflexivity).
  unfold schedule, stepP, advance, ppace. cbn [fst snd].
  rewrite (past_step E p op q _ _ t One Pick Agree).
  destruct (parranges p); cbn beta iota in Next; now rewrite Next.
Qed.

Local Abbreviation follows i := (shadow drawing reply event count (stepping i)
  point event stepP (observes i) B.clock policy smaller reflects).

(* The matching execution supplies a clock bound even across a member
   call whose internal transitions are invisible to the caller. *)
Lemma prefix : forall i pi y d es fs z w, follows i pi y d es fs z w ->
  observes i y d -> ~ lost w -> forall t tau,
  (forall n, n < B.clock z -> t n = turn (environment i) n) ->
  exists sigma, walk point event stepP (schedule t sigma y) es (schedule t tau z).
Proof.
  intros i pi y d es fs z w Trace.
  induction Trace as [y d|y d e v es gs z w Step [Next _] Rest IH
    |y d e v d' fs es gs z w Step _ _ Next _ _ Rest IH]; intros At Safe t tau Same.
  { exists tau. constructor. }
  all: destruct (IH Next Safe t tau Same) as [rho Tail].
  all: pose proof (course_runs _ _ _ _ _ _ _
    (shadow_course _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rest)) as R.
  all: pose proof (shadow_seen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rest Next) as Last.
  all: pose proof (proj1 (proj2 (requests_between _ _ _ _ R Safe))) as Le.
  all: pose proof (on_time _ _ _ Next) as Start; pose proof (on_time _ _ _ Last) as End;
    unfold count in Start, End; rewrite Start, End in Le.
  all: destruct (reschedule_step _ _ _ Step t rho ltac:(intros Up; rewrite (proj1 At);
         apply Same; exact (Nat.lt_le_trans _ _ _ Up Le))) as (sigma & Move).
  all: exists sigma; econstructor; eassumption.
Qed.

Local Lemma last_reply : forall y es v, walk point event stepP y es v ->
  forall i pi d e fs z w, observes i y d -> follows i pi y d (es ++ [e]) fs z w ->
  B.clock v < B.clock z -> pi (B.clock v) = policy v (B.clock v).
Proof.
  intros y es v W. induction W as [y|y a x es v Step W IH];
    intros i pi d e fs z w Obs Trace Up; cbn [app] in Trace.
  - inversion Trace as [|? ? ? u ? ? ? ? Move [Next _] Rest
      |? ? ? u ? ? ? ? ? ? Move _ _ Next _ Answer Rest]; subst; inversion Rest; subst.
    + rewrite <- (on_time _ _ _ Obs), <- (on_time _ _ _ Next) in Up. lia.
    + apply Answer. lia.
  - inversion Trace as [|? ? ? u ? ? ? ? Move [Next _] Rest
      |? ? ? u ? ? ? ? ? ? Move _ _ Next _ _ Rest]; subst;
      rewrite Step in Move; injection Move as <-; eapply IH; eassumption.
Qed.

Definition ordered_call i t := NativeUnrAdequacy.answered t (refuses (environment i)) i.

Section Reached.
Variable prior : list value.
Local Abbreviation G := (integrated prior).
Local Abbreviation call i sigma pi := (Calling point i sigma pi).

Lemma launch_walk : forall i sigma pi es z,
  start G source_octets (symbol i) (call i sigma pi) ->
  walk point event stepP (initial (prepare prior i) sigma) es z ->
  NativeUnrTarget.path G (call i sigma pi) (NativeUnrTarget.Action Control :: es) (Within point z).
Proof.
  intros i sigma pi es z [S _] W.
  pose proof (NativeUnrAnswering.call_path point stepP exitP initial observes B.clock policy
    smaller reflects fit (prepare prior i) sigma pi es z W) as Run.
  pose proof (proj2 (same_buffer_paths _ _ S _ _) Run) as Path.
  assert (Tail : forall u gs v, NativeUnrTarget.path sorted_buffer u gs v ->
    reserve prior u = u -> NativeUnrTarget.path G u gs v).
  { intros u gs v P. induction P as [u|u m v e fs Step _ IH]; intros Eq; [constructor|].
    econstructor; [|exact (IH (fixed _ _ _ _ Step))].
    change (transition sorted_buffer (reserve prior u) e m). now rewrite Eq. }
  inversion Path as [|u m v e gs Step Rest]; subst.
  econstructor; [exact Step|exact (Tail _ _ _ Rest (fixed _ _ _ _ Step))].
Qed.

Lemma unlabel : forall v, made_here point stepP exitP initial observes B.clock policy smaller reflects fit v ->
  made_plainly point stepP exitP initial fit v.
Proof.
  intros v M. induction M; [constructor|eapply Longer|eapply As_long]; eassumption.
Qed.

(* Both ways of scheduling, for every reached client configuration.
   Retain the complete prefix and the continuation, even on unwind. *)
Theorem reschedule : forall i sigma pi es E rho c K own h,
  start G source_octets (symbol i) (call i sigma pi) ->
  NativeUnrTarget.path G (call i sigma pi) es
    (Within point (E,(rho,PRunning c K own h))) ->
  forall t tau, (forall n, n < next (client h) -> t n = turn (environment i) n) ->
  let j := ordered_call i t in
  let y := (turning E t,(tau,PRunning c K own h)) in
  exists init label, let s := call j init label in
    start G source_octets (symbol i) s /\
    completes G (NativeUnrEveryPlatform.answered j label) s /\
    NativeUnrTarget.path G s es (Within point y) /\
    (forall e z, stepP y = Some (e,z) -> B.clock y < B.clock z ->
      label (B.clock y) = policy y (B.clock y)) /\
    forall e z, stepP y = Some (e,z) ->
      NativeUnrTarget.path G s (es ++ [e]) (Within point z).
Proof.
  intros i sigma pi es E rho c K own h [Begin O] Path t tau Same j y.
  pose proof (launch_paths sorted_buffer (enters prior) (reserve prior) (fixed prior) _ _ _ Path) as P.
  apply (proj1 (same_buffer_paths _ _ Begin _ _)) in P.
  destruct Begin as (checker & a & r & l & _ & _ & O' & Fit & Made & [_ All] & Eq).
  cbn [reserve] in Eq. injection Eq as <- <- <-.
  remember (reserve prior (call i sigma pi)) as a eqn:A in P.
  remember (reserve prior (Within point (E,(rho,PRunning c K own h)))) as b eqn:D in P.
  destruct P as [a|a m b e es Move Steps]; subst a; [discriminate D|].
  destruct Move as [-> ->]. subst b.
  destruct (walking point stepP exitP initial observes B.clock policy smaller reflects fit _ _ _ Steps)
    as (z & Z & W). cbn [reserve] in Z. injection Z as <-.
  destruct (All _ _ W) as (gs & d & View & _ & Shadow).
  assert (Safe : ~ lost d).
  { destruct View as (_ & _ & _ & [_ Seen] & _). inversion Seen; subst;
      intros [Bad|Bad]; congruence. }
  destruct (prefix _ _ _ _ _ _ _ _ Shadow (first _ _ O' Fit) Safe t tau
    ltac:(destruct i; exact Same)) as [init R].
  assert (Walk : walk point event stepP (initial (prepare prior j) init) es y)
    by (unfold j, ordered_call; destruct i; exact R).
  destruct (starts prior j init (NativeUnrAdequacy.owed_answered _ _ i O)
    ltac:(unfold j, ordered_call; destruct i; exact Fit)
    ltac:(apply unlabel; unfold j, ordered_call; destruct i; exact Made)) as (label & S).
  exists init, label. cbv zeta.
  split; [unfold j, ordered_call in *; destruct i; exact S|].
  assert (Pub : symbol j = entry_point \/ symbol j = define_point)
    by (destruct j; first [left; reflexivity|right; reflexivity]).
  destruct (proj2 (proj1 (integrated_refined prior) _ Pub) _ S) as (a & Read & _ & _ & Done).
  change (Some (NativeUnrEveryPlatform.answered j label) = Some a) in Read. injection Read as <-.
  split; [exact Done|]. split; [exact (launch_walk _ _ _ _ _ S Walk)|].
  assert (Extend : forall op u, stepP y = Some (op,u) ->
    walk point event stepP (initial (prepare prior j) init) (es ++ [op]) u).
  { intros op u Last. clear - Walk Last. induction Walk; cbn [app]; econstructor; eauto using Stay. }
  split.
  - intros op u Last Up.
    destruct S as [(checker' & a' & r' & l' & _ & _ & Owed & Fits & _ & [_ Along] & Eq') _].
    cbn [reserve] in Eq'. injection Eq' as <- <- <-.
    destruct (Along _ _ (Extend _ _ Last)) as (gs' & d' & _ & _ & Trace).
    exact (last_reply _ _ _ Walk _ _ _ _ _ _ _ (first _ _ Owed Fits) Trace Up).
  - intros op u Last. exact (launch_walk _ _ _ _ _ S (Extend _ _ Last)).
Qed.
(* The command exposed by parameter_units. With a plan, ws contains
   the complete units, including their initialization. Without a plan
   the raw operands can also be arranged by the next free pick. *)
Theorem every_order : forall i sigma pi es E rho K own h A
  (ws : list L.operand) (k : list rv -> L.prog A) ret (pick : bool),
  let select := if pick then Arrange else Choose in
  let c := select (fun n => L.in_any_order n ws k ret) in
  start G source_octets (symbol i) (call i sigma pi) ->
  NativeUnrTarget.path G (call i sigma pi) es (Within point (E,(rho,PRunning c K own h))) ->
  forall order, Permutation order (indexed 0 ws) ->
  exists t init label, let j := ordered_call i t in let s := call j init label in
    (forall n, pick = true \/ n <> next (client h) -> t n = turn (environment i) n) /\
    start G source_octets (symbol i) s /\
    completes G (NativeUnrEveryPlatform.answered j label) s /\
    NativeUnrTarget.path G s (es ++ [if pick then NativeUnrTarget.Action Control else Tick])
      (Within point (turning E t,
        ((if pick then fun n => rho (S n) else rho),
         PRunning (NativeUnrOrder.arrangement ws order k ret) K own (if pick then h else ticked h)))).
Proof.
  intros i sigma pi es E rho K own h A ws k ret pick select c Begin Path order Perm.
  destruct (each_order_chosen _ _ _ Perm) as [code Index]. rewrite indexed_length in Index.
  pose (t := fun n => if pick then turn (environment i) n else
    if Nat.eqb n (next (client h)) then code else turn (environment i) n).
  pose (tau := if pick then fun n => match n with 0 => code | S _ => rho n end else rho).
  assert (Same : forall n, pick = true \/ n <> next (client h) -> t n = turn (environment i) n).
  { intros n Hn. unfold t. destruct pick; [reflexivity|].
    destruct (Nat.eqb_spec n (next (client h))); [destruct Hn; congruence|reflexivity]. }
  destruct (reschedule _ _ _ _ _ _ _ _ _ _ Begin Path t tau ltac:(intros; apply Same; right; lia))
    as (init & label & Start & Done & _ & _ & Step).
  exists t, init, label. cbv zeta.
  split; [exact Same|]. split; [exact Start|]. split; [exact Done|].
  apply Step. unfold tau, c, select, L.in_any_order, NativeUnrOrder.arrangement.
  destruct pick.
  - rewrite <- Index. reflexivity.
  - assert (Turn : turn (turning E t) (next (client h)) = code).
    { change (t (next (client h)) = code). unfold t. now rewrite Nat.eqb_refl. }
    rewrite <- Index. unfold stepP, advance, ppace. cbn [fst snd pstep pperform]. now rewrite Turn.
Qed.
End Reached.

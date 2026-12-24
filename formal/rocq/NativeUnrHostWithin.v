(* The bound of NativeUnrRunWithin at every start of the host of NativeUnrHost:
   check and Context::define, whatever a caller may pass, on every platform and
   with every sequence of picks (start_nests).

   Which depth D the bound is taken at: any at which the evaluator ends that
   call (ends_by). There is one for every start (the second clause), and the
   smaller it is the better the bound. It is a number of the call, found by
   running the evaluator on its arguments and its store.

   What is not here is that number in terms of the limits of the call. The
   limits alone do not give it: check describes a premise that the evidence
   states before anything has validated it, so D grows with the arguments while
   max_term_depth stays (NativeUnrNestingReached.limit_is_no_depth). A bound
   for D has to take the sizes of the arguments too, and needs for every
   recursive function of the kernel what descends with each of its calls. *)
From Stdlib Require Import List ZArith Bool Arith Factorial Lia.
From CppL Require Import NativeUnrTarget NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxLogic
  NativeCxxOrderBridge NativeKernelProgram NativeKernelDepth NativeKernelEncoding NativeKernelRepresentation
  NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations NativeKernelSoundness NativeKernelAcceptance NativeKernelCheckRefinement
  NativeKernelArgumentOwners NativeKernelDefinitionRefinement NativeKernelOpenRefusal NativeKernelOpenDefinitionRefusal
  NativeKernelOpenCaller NativeUnrMachine NativeUnrRun NativeUnrCheck NativeUnrCompose
  NativeUnrHistory NativeUnrHost NativeUnrCalls NativeUnrClosed NativeUnrEveryPlatform NativeUnrAnswering
  NativeUnrNesting NativeUnrRunWithin NativeUnrValid.
Import ListNotations.
Local Open Scope nat_scope.

(* The calls that wait for their end in a situation of the host. *)
Definition depth_of (s : situation) : nat := match s with Entry _ _ _ _ => 0 | At _ _ _ _ x => nesting x end.

(* The evaluator ends the call of i with functions calling each other D deep,
   the entry among them, and `near` turns of a loop. It is asked about the
   platform of i (NativeUnrRun.choosing_as names its orders by other numbers). *)
Definition ends_by (i : invocation) (near D : nat) : Prop :=
  kernel_at (choosing_as (NativeUnrTarget.environment i)) D (symbol i) (arguments i) near (store_at i) <> None.

(* More of either changes no outcome. *)
Lemma kernel_at_deeper : forall refuse near far D D' i args s o, near <= far -> D <= D' ->
  kernel_at refuse D i args near s = Some o -> kernel_at refuse D' i args far s = Some o.
Proof.
  intros refuse near far D D' i args s o L M H.
  pose proof (kernel_at_follows refuse (fun _ => True) (fun _ _ _ _ _ => I) (fun _ _ => I) near far L D D' i args M s) as F.
  rewrite H in F. destruct o; [exact F | exact (proj1 F) | exact F | exact F].
Qed.

(* Every call that a caller may make is ended by the evaluator, by returning or
   by an exception. *)
Definition orderly (o : outcome state rv) : Prop := match o with Returned _ _ | Raised _ _ => True | Undefined | Terminated => False end.
Lemma ready_ends : forall i, ready i -> exists o N, orderly o /\ forall d, N <= d ->
  kernel (choosing_as (NativeUnrTarget.environment i)) (symbol i) (arguments i) d (store_at i) = Some o.
Proof.
  intros [c im|x|c im|x] R; cbn [ready] in R.
  - destruct R as (B & A1 & A2 & A3 & A4 & R1 & R2 & R3 & R4).
    apply lies_representable, context_member_fits in R1. apply lies_representable, prop_fits' in R2.
    apply lies_representable, evidence_fits in R3. apply lies_representable, limits_member_fit in R4.
    cbn [NativeUnrTarget.environment symbol arguments store_at].
    destruct c as [E low dep [M n] ds rev C P e L a b cv dv].
    cbn [machine low_byte_first depth before definitions revision model_context goal evidence limits context_argument goal_argument
      evidence_argument limits_argument memory next] in *.
    destruct (check_replayable type_of_ok describe_kind_holds check_under_holds (choosing_as E) a b cv dv ds rev P e L M n
      B R1 R2 R3 R4 A1 A2 A3 A4) as (o & [N Ends] & Good).
    exists o, N. split; [destruct o; try contradiction; exact I | exact Ends].
  - set (numbers := fun n => fact widest + turn (host x) n).
    destruct (extension_guarantee (with_choice x numbers 0) (choice_extendable x numbers 0 R)) as (o & [N Ends] & Good).
    exists o, N. split; [destruct o; try contradiction; exact I | exact Ends].
  - destruct R as [(B & A1 & A2 & A3 & A4 & _ & _ & _ & R4) Gap]. apply open_representable, limits_member_fit in R4.
    cbn [NativeUnrTarget.environment symbol arguments store_at].
    destruct c as [E low dep [M n] ds rev C P e L a b cv dv]. unfold has_gap in Gap.
    cbn [open_machine open_low_byte_first open_depth open_before open_definitions open_revision open_model open_goal open_evidence open_limits
      open_context_argument open_goal_argument open_evidence_argument open_limits_argument memory next] in *.
    destruct (gap_refused (choosing_as E) a b cv dv ds rev P e L M n B R4 A1 A2 A3 A4 Gap) as (o & [N Ends] & Good).
    exists o, N. split; [destruct o; try contradiction; exact I | exact Ends].
  - destruct (definition_gap_ends (choosing_as (open_host x)) x (proj1 R) (proj2 R)) as (o & [N Ends] & Good).
    exists o, N. split; [destruct o; try contradiction; exact I | exact Ends].
Qed.
Lemma ends_orderly : forall i near D o, ready i ->
  kernel_at (choosing_as (NativeUnrTarget.environment i)) D (symbol i) (arguments i) near (store_at i) = Some o -> orderly o.
Proof.
  intros i near D o R H. destruct (ready_ends i R) as (o' & N & Good & Ends).
  pose proof (kernel_at_deeper _ near (N + near + D) D (N + near + D) _ _ _ _ ltac:(lia) ltac:(lia) H) as Later.
  specialize (Ends (N + near + D) ltac:(lia)). unfold kernel in Ends. rewrite Ends in Later. injection Later as <-. exact Good.
Qed.

(* Every run of a call that a caller may make. *)
Theorem ready_nests : forall i near D, ready i -> ends_by i near D ->
  forall es z, runs (NativeUnrTarget.environment i) (entered captured) (opened captured) (launched i (symbol i)) es z ->
  nesting z <= D * S lambdas + turns.
Proof.
  intros i near D R En es z Run. unfold ends_by in En. rewrite same_entered, same_opened in Run.
  destruct (kernel_at (choosing_as (NativeUnrTarget.environment i)) D (symbol i) (arguments i) near (store_at i)) as [o|] eqn:H;
    [|contradiction En; reflexivity].
  pose proof (ends_orderly i near D o R H) as Good.
  pose proof (call_nests (NativeUnrTarget.environment i) near D (symbol i) (arguments i) (store_at i) o H) as B.
  destruct o as [t r|t e| |]; try contradiction; exact (B es z Run).
Qed.

(* What the host does from its start is a run of the machine. *)
Lemma walked : forall d E sigma n x es t, NativeUnrTarget.path source_host (At d E sigma n x) es t ->
  exists m y, t = At d E sigma m y /\ runs E (entered d) (opened d) x es y.
Proof.
  intros d E sigma n x es t W. remember (At d E sigma n x) as s eqn:At_ in W. revert n x At_.
  induction W as [s|s t u e es Move W IH]; intros n x ->.
  - exists n, x. split; [reflexivity | constructor].
  - destruct Move as (y & Mv & ->). destruct (IH (S n) y eq_refl) as (m & z & -> & R).
    exists m, z. split; [reflexivity | exact (Next _ _ _ (sigma n) _ _ _ _ _ Mv R)].
Qed.
Lemma before_call_nests : forall i sigma near D, ready i -> ends_by i near D ->
  forall es t, NativeUnrTarget.path source_host (before_call i sigma) es t -> depth_of t <= D * S lambdas + turns.
Proof.
  intros i sigma near D R En es t W. unfold before_call in W. remember (Entry captured (symbol i) i sigma) as s eqn:Is in W.
  destruct W as [s|s u t e es Move W]; subst s; [cbn [depth_of]; lia|].
  destruct Move as [_ ->]. destruct (walked _ _ _ _ _ _ _ W) as (m & y & -> & Run). exact (ready_nests i near D R En es y Run).
Qed.

(* A caller that may start the host has what the evaluator needs: its
   arguments lie in memory as the image says, and a Context that calls of
   define made holds definitions that the checker admitted. *)
Lemma owed_history : forall i, owed i -> made captured (context_given i) -> ready i.
Proof.
  intros i O M. apply (owed_ready i O).
  destruct i as [c im|x|c im|x];
    exact (from_ancestry source_host entered_from_callers simulated _ _ (NativeUnrClosed.made_history _ M _ _ eq_refl)).
Qed.

(* Every start of the host: the evaluator ends its call at some depth, and at
   whatever depth D it does, no situation on the way from the start has more
   than D * S lambdas + turns calls that wait. *)
Theorem start_nests : forall f s, start source_host source_octets f s -> exists i,
  observe_arguments source_host s = Some i /\ symbol i = f /\ (exists d, ends_by i d d) /\
  forall near D, ends_by i near D -> forall es t, NativeUnrTarget.path source_host s es t -> depth_of t <= D * S lambdas + turns.
Proof.
  intros f s Begins. destruct (beginnings f s Begins) as (i & sigma & -> & -> & O & M). pose proof (owed_history i O M) as R.
  exists i. split; [reflexivity|]. split; [reflexivity|]. split.
  - destruct (ready_ends i R) as (o & N & _ & Ends). exists N. unfold ends_by. specialize (Ends N (le_n N)). unfold kernel in Ends.
    rewrite Ends. discriminate.
  - intros near D En es t W. exact (before_call_nests i sigma near D R En es t W).
Qed.
(* So one number serves a call, whatever orders are picked in it. *)
Corollary call_bounded : forall i, owed i -> made captured (context_given i) ->
  exists b, forall sigma es t, NativeUnrTarget.path source_host (before_call i sigma) es t -> depth_of t <= b.
Proof.
  intros i O M. pose proof (owed_history i O M) as R. destruct (ready_ends i R) as (o & N & _ & Ends).
  exists (N * S lambdas + turns). intros sigma es t W. apply (before_call_nests i sigma N N R) with (es := es); [|exact W].
  unfold ends_by. specialize (Ends N (le_n N)). unfold kernel in Ends. rewrite Ends. discriminate.
Qed.

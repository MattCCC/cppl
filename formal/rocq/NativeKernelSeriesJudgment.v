(* A publication in any completed schedule is a publication for
   the original request, even if the caller's store is nonempty.
   Refusal and allocation failures need not agree across schedules. *)
From Stdlib Require Import List Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear KernelFuel EvidenceReplay
  NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeCxxLogic
  NativeKernelObjects NativeKernelEncoding NativeKernelEvidence NativeKernelAcceptance
  KernelEntry NativeObligations NativeKernelSoundness NativeKernelUniversalPublication
  NativeKernelLivePublication NativeKernelCallerLifetime NativeKernelCallerHistory
  NativeKernelArgumentOwners NativeKernelMemoryEntry NativeKernelPublicHistory
  NativeKernelObservedInputs NativeKernelImagePublication NativeKernelSystemPublication
  NativeKernelPublicStack NativeKernelPublicSlices NativeKernelStackExecution NativeKernelStackSeries.
Import ListNotations.
Local Open Scope nat_scope.

Theorem series_member : forall c im s plans events last actual o,
  series c im s plans events last -> In (actual,o) events ->
  exists at_entry plan,
    actual = at_store c at_entry /\ memory at_entry = memory s /\
    next s <= next at_entry /\ next at_entry <= next last /\
    check_caller c im at_entry = true /\ In plan plans /\ completed plan actual o.
Proof.
  intros * Run. induction Run as [s Check|s plan first plans events t Check End Exit Tail IH].
  - contradiction.
  - intros [Eq|Later].
    + injection Eq as <- <-. exists s,plan.
      destruct (series_storage _ _ _ _ _ _ (MoreSeries c im s plan first plans events t
        Check End Exit Tail)) as (_ & _ & _ & Time & _).
      split; [reflexivity|]. split; [reflexivity|]. split; [apply Nat.le_refl|].
      split; [exact Time|]. split; [exact Check|]. split; [now left|exact End].
    + destruct (IH Later) as (u & choice & Call & Same & Clock & Limit & Ready & Member & Done).
      destruct Exit as [_ [[Step _] [Keep _]]].
      exists u,choice. split; [exact Call|]. split; [exact (eq_trans Same Keep)|].
      split; [exact (Nat.le_trans _ _ _ Step Clock)|]. split; [exact Limit|].
      split; [exact Ready|]. split; [now right|exact Done].
Qed.

Theorem series_views : forall c im s plans events last actual o,
  series c im s plans events last -> In (actual,o) events ->
  forall i, public_view actual (memory (before actual)) im i = public_view c (memory s) im i /\
    public_view c (memory last) im i = public_view c (memory s) im i.
Proof.
  intros * Run Member i.
  destruct (series_member _ _ _ _ _ _ _ _ Run Member) as (u & plan & -> & Same & _).
  destruct (series_storage _ _ _ _ _ _ Run) as (_ & _ & Final & _).
  cbn [at_store before].
  now rewrite Same, Final.
Qed.

Theorem series_publication : forall c im s plans events last actual t r p,
  series c im s plans events last -> In (actual,Returned t r) events ->
  verdict_of r = Publishes p -> publication (at_store c s) t r p.
Proof.
  intros * Run Member Yes.
  destruct (series_member _ _ _ _ _ _ _ _ Run Member)
    as (u & plan & -> & Same & _ & _ & Ready & _ & End).
  pose proof (run_publication _ _ _ _ (caller_supplied (at_store c u) im Ready)
    (plan_is_checked _ _ _ End) Yes) as [[Kept Reads] Published].
  exact (conj (conj (eq_trans Kept Same) Reads) Published).
Qed.

Theorem series_agreement : forall c im s plans events last actual t r p
    im' s' plans' events' last' other u v q,
  series c im s plans events last -> In (actual,Returned t r) events -> verdict_of r = Publishes p ->
  series c im' s' plans' events' last' -> In (other,Returned u v) events' -> verdict_of v = Publishes q ->
  r = v /\ p = q.
Proof.
  intros * Run Member Yes Run' Member' Yes'.
  destruct (series_publication _ _ _ _ _ _ _ _ _ _ Run Member Yes) as (_ & R & P & _).
  destruct (series_publication _ _ _ _ _ _ _ _ _ _ Run' Member' Yes') as (_ & V & Q & _).
  rewrite R,V,P,Q. split; reflexivity.
Qed.

Theorem series_refuses_countermodel : forall c im s plans events last actual t r C (M : model C) P,
  series c im s plans events last -> In (actual,Returned t r) events ->
  context_of (definitions c) C -> goal c = native_of_prop P ->
  ~ Semantics.holds (m_carrier _ M) (m_interp _ M) [] P ->
  verdict_of r = Refuses.
Proof.
  intros * Run Member Context Goal FalseInM.
  destruct (series_member _ _ _ _ _ _ _ _ Run Member)
    as (u & plan & -> & _ & _ & _ & Ready & _ & End).
  exact (countermodel_refused _ _ _ _ M P (caller_supplied (at_store c u) im Ready)
    (plan_is_checked _ _ _ End) Context Goal FalseInM).
Qed.

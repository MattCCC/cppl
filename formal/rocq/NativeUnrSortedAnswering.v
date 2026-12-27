(* At every stage that starts in the caller's text, a matching run of
   the answering host gives a concrete view and a reachable state of the
   machine. No oracle or label is consulted by the check in that state. *)
From Stdlib Require Import List ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelSourceDispatch NativeKernelPublicStack NativeKernelOpenCaller NativeSourceOctets
  KernelEntry NativeObligations NativeUnrTarget NativeUnrScope NativeUnrMachine NativeUnrAdaptive
  NativeUnrPlatforms NativeUnrHost NativeUnrEveryPlatform NativeUnrAnswering NativeUnrClosed
  NativeUnrRealize NativeUnrSortedHost NativeUnrSortedPolicy.
Local Open Scope nat_scope.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).

Lemma represented_ready : forall i, represented i -> ready i.
Proof.
  intros [c im|x|c im|x] R.
  - exact (caller_supplied c im (proj1 R)).
  - exact R.
  - exact (conj (open_caller_supplied c im (proj1 R)) (proj1 (proj2 R))).
  - exact R.
Qed.

Section Answering.
Variable Y : Type.
Variable stepP : Y -> option (event * Y).
Variable exitP : Y -> option (outcome state rv).
Variable initial : invocation -> (nat -> nat) -> Y.
Variable seen_as : invocation -> Y -> drawing -> Prop.
Variable time : Y -> nat.
Variable pol : Y -> nat -> reply.
Variable below : Y -> Y -> Prop.
Variable seen : Y -> event -> list event -> Prop.
Variable fit : platform -> Prop.
Local Abbreviation H := (answering_host Y stepP exitP initial seen_as time pol below seen fit).
Lemma walking : forall y es t, NativeUnrTarget.path H (Within Y y) es t ->
  exists z, t = Within Y z /\ walk Y event stepP y es z.
Proof.
  intros y es t P. remember (Within Y y) as start eqn:A in P. revert y A.
  induction P as [s|s u t e es Move P IH]; intros y ->.
  - exists y. split; [reflexivity|constructor].
  - destruct Move as (w & S & ->). destruct (IH w eq_refl) as (z & -> & W).
    exists z. split; [reflexivity|econstructor; eassumption].
Qed.
Theorem answering_prefix : m7 H -> forall y, live H (Within Y y) ->
  exists i d, seen_as i y d /\ forall policy, checked (replying (environment i) policy) enter open (snd d).
Proof.
  intros Ref y (f & s & es & S & P). pose proof S as Start.
  destruct S as (checker & i & sigma & pi & _ & Entry & _ & _ & _ & [_ All] & ->).
  rewrite entries_found in Entry. injection Entry as <-.
  assert (Public : symbol i = entry_point \/ symbol i = define_point) by (destruct i; first [left; reflexivity|right; reflexivity]).
  destruct (proj2 (proj1 Ref _ Public) _ Start) as (j & Args & _ & Rep & _).
  cbn [observe_arguments answering_host] in Args. injection Args as <-.
  pose proof (ready_back i pi (represented_ready _ Rep)) as R.
  remember (Calling Y i sigma pi) as start eqn:A in P. remember (Within Y y) as stop eqn:B in P.
  destruct P as [s|s u t e es Move P]; subst s; [discriminate B|].
  destruct Move as [_ ->]. destruct (walking _ _ _ P) as (z & Eq & W).
  rewrite B in Eq. injection Eq as <-. destruct (All _ _ W) as (gs & d & View & Reached & _).
  exists i, d. exact (conj View (checked_replies i sigma pi d R Reached)).
Qed.
End Answering.

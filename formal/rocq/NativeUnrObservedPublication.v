(* An observed entry of the host is on the plain object, or on the
   automatic object lent to define. Recover the caller store from this
   very path, with its own order choices and exception, on both routes. *)
From Stdlib Require Import List ZArith Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxRepresentation NativeKernelRepresentation NativeKernelArgumentOwners
  NativeUnrAdequacy NativeUnrLent NativeKernelObjects NativeKernelEncoding NativeKernelProgram KernelEntry NativeObligations
  NativeKernelLent NativeKernelLentCalls NativeKernelLentDefine NativeKernelLentCallers
  NativeKernelReachedTokens NativeSourceOctets NativeUnrTarget NativeUnrMachine NativeUnrRun
  NativeUnrHost NativeUnrScope NativeUnrHistory NativeUnrLentMachine NativeUnrContextBoundary
  NativeUnrLocation NativeUnrRevisionHistory NativeUnrPublicationHistory
  NativeUnrRepeatedPublication NativeUnrNestedHistory.
From CppL Require NativeUnrCompose NativeUnrClosed.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition receiver x g f :=
  if is_lent (reached_by x g) (under f (context_before x)) then loan x g f else x.

Definition returns_to x g f (o out : outcome state rv) :=
  (match o, out with
   | Returned _ a, Returned _ b => b = a
   | Raised _ e, Raised _ z => z = e
   | _, _ => False
   end) /\
  let v := under f (context_before x) in
  if is_lent (reached_by x g) v then
    forall enter open,
      resume_at kernel_beyond (store_before x) (reached_by x g) f v (host x) enter open o out
  else out = o.

Lemma outer_reply : forall x g f turns d es o,
  lendable x g f -> f <> F_revision ->
  run_define (NativeUnrCompose.with_choice (receiver x g f) turns d) = Some o ->
  extends_well (receiver x g f) (Some o) ->
  (match o with Raised _ e => caused (host (receiver x g f)) es e | _ => True end) ->
  exists out t, returns_to x g f o out /\ ends_on out t /\
    lent_define kernel_beyond (NativeUnrCompose.with_choice x turns d) g d = Some out /\
    match out with Raised _ e => caused (host x) es e | _ => True end.
Proof.
  intros x g f turns d es o H Name Run W Cause.
  set (y := NativeUnrCompose.with_choice x turns d).
  unfold receiver in *. unfold returns_to. cbn zeta.
  destruct (is_lent (reached_by x g) (under f (context_before x))) eqn:L.
  - destruct (return_to_place kernel_beyond y g f o H W) as (out & Put & Same & _).
    assert (Eval : lent_define kernel_beyond y g d = Some out).
    { unfold lent_define. rewrite (lent_define_is kernel_beyond y g f _ _ H L).
      change (run_define (NativeUnrCompose.with_choice (loan x g f) turns d)) with
        (kernel_at (host y) d define_point [RLoc (context_place (loan y g f)); definition_argument (loan y g f)]
          (host_depth y) (store_before (loan y g f))) in Run.
      now rewrite Run. }
    assert (Resume : forall enter open, resume_at kernel_beyond (store_before x) (reached_by x g)
      f (under f (context_before x)) (host x) enter open o out).
    { intros enter open. eapply settle_runs; [exact Put|]. destruct o, out; try contradiction; exact I. }
    exists out. destruct o as [u a|u e| |], out as [t b|t z| |]; try contradiction Same.
    all: exists t; split; [exact (conj Same Resume)|]; split; [reflexivity|]; split; [exact Eval|].
    + exact I.
    + now subst z.
  - destruct (lent_or_plain kernel_beyond y g f Name) as [Loan|(P & _ & Plain)].
    { change (is_loan x g f) in Loan. unfold is_loan in Loan. congruence. }
    rewrite (proj2 (Plain H) d).
    exists o. destruct o as [t a|t e| |]; try contradiction W.
    all: exists t; split; [split; reflexivity|]; split; [reflexivity|]; exact (conj Run Cause).
Qed.

Definition caller_outcome x g f es o :=
  exists out t, returns_to x g f o out /\ ends_on out t /\
    define_result kernel_beyond x g f out /\ revision_exit x g t /\
    (match out with Raised _ e => caused (host x) es e | _ => True end) /\
    (forall inner, o = Returned inner success ->
      out = Returned t success /\ issued kernel_beyond x g f t /\ publication_history x g t).

Theorem observed_definition : forall H, native_entry_contract H -> native_transition_simulation H ->
  forall x g f s es u o,
  start H source_octets define_point s ->
  observe_arguments H s = Some (Define (receiver x g f)) ->
  NativeUnrTarget.path H s es u -> observe_exit H u = Some o ->
  reached (store_before x) -> (is_loan x g f -> lendable x g f) -> f <> F_revision ->
  caller_outcome x g f es o.
Proof.
  intros H Entries Steps x g f s es u o Start Args Walk Exit R Loan Name.
  destruct (proj2 (Entries _ (or_intror eq_refl)) _ Start) as (j & Read & _ & _ & Prior).
  rewrite Args in Read. injection Read as <-.
  destruct (finish_definition H Entries Steps _ s es u o Start Args
    (from_ancestry H Entries Steps _ _ Prior) Walk Exit) as [_ (turns & d & Eval)].
  destruct (proj2 (proj1 (m7_from_local_rules H Entries Steps) _ (or_intror eq_refl)) s Start)
    as (j & Read & _ & Rep & Done). rewrite Args in Read. injection Read as <-.
  assert (Ready : lendable x g f).
  { unfold receiver in Rep.
    destruct (is_lent (reached_by x g) (under f (context_before x))) eqn:L; [exact (Loan L)|].
    destruct (lent_or_plain kernel_beyond x g f Name) as [Bad|(P & -> & _)].
    - unfold is_loan in Bad. congruence.
    - assert (g = None) by (unfold reached_by, context_place in P; congruence).
      subst g. exact Rep. }
  destruct (proj2 Done _ _ Walk) as [_ Post]. rewrite Exit in Post. destruct Post as [_ [Cause Well]].
  destruct (outer_reply _ _ _ turns d es o Ready Name Eval Well Cause) as (out & t & Back & End & Run & Paid).
  destruct (reply_at_depth kernel_beyond (NativeUnrCompose.with_choice x turns d) g f d d out t
    R Ready Name Run End) as [W History].
  exists out, t. split; [exact Back|]. split; [exact End|].
  split; [exact W|]. split; [exact History|]. split; [exact Paid|].
  intros inner ->. destruct out as [v a| | |]; try contradiction (proj1 Back).
  cbn [ends_on] in End. subst v. pose proof (proj1 Back) as Same.
  change (a = success) in Same. subst a. split; [reflexivity|]. split.
  - exact (commit_issued kernel_beyond x g f t kernel_beyond_past Ready Name History W).
  - exact (installed_history x g f t R Ready (installed_reply kernel_beyond x g f t Ready Name W) History).
Qed.

Corollary source_definition : forall x g f s es u o,
  start source_host source_octets define_point s ->
  observe_arguments source_host s = Some (Define (receiver x g f)) ->
  NativeUnrTarget.path source_host s es u -> observe_exit source_host u = Some o ->
  reached (store_before x) -> (is_loan x g f -> lendable x g f) -> f <> F_revision ->
  caller_outcome x g f es o.
Proof.
  exact (observed_definition source_host NativeUnrClosed.entered_from_callers NativeUnrClosed.simulated).
Qed.

Corollary direct_source : forall x s es u o,
  start source_host source_octets define_point s ->
  observe_arguments source_host s = Some (Define x) ->
  NativeUnrTarget.path source_host s es u -> observe_exit source_host u = Some o ->
  reached (store_before x) -> caller_outcome x None F_definitions es o.
Proof.
  intros x s es u o Start Args Walk Exit R.
  exact (source_definition x None F_definitions s es u o Start Args Walk Exit R
    (fun L => ltac:(discriminate L)) ltac:(discriminate)).
Qed.

Theorem lent_source : forall x g f owners,
  lendable x g f -> is_loan x g f ->
  native (host x) (host_low_byte_first x) kernel_underlying (context_before x :: owners) ->
  of_the_context x (definition_argument x) \/
    exposes (memory (store_before x)) owners (definition_argument x) (given_definition x) ->
  had (context_before x) -> forall sigma,
  let s := NativeUnrClosed.before_call (Define (loan x g f)) sigma in
  start source_host source_octets define_point s /\
  caller_boundary source_host s kernel_beyond x g f /\
  forall es u o, NativeUnrTarget.path source_host s es u -> observe_exit source_host u = Some o ->
    reached (store_before x) -> caller_outcome x g f es o.
Proof.
  intros x g f owners Ready L Native Given Had sigma s.
  destruct (source_boundary _ _ _ _ Ready L Native Given Had sigma) as [Start Boundary].
  split; [exact Start|]. split; [exact Boundary|].
  intros es u o Walk Exit R. refine (source_definition _ _ _ s es u o Start _ Walk Exit R
    (fun _ => Ready) (lent_named _ _ _ L)).
  unfold receiver. unfold is_loan in L. now rewrite L.
Qed.

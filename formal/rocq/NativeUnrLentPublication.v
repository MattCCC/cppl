(* The publication cut of M7 at the caller's own place, including the
   Context name installed by a previous define. The replay holds without
   an admission premise. Admission also rules out publication of False. *)
From Stdlib Require Import List ZArith Arith Lia.
From CppL Require Import Syntax Linear EvidenceReplay ContextAdmission ContextModels NativeExecution
  NativeCxxSyntax NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeCxxLogic
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelRepresentation
  NativeKernelAcceptance KernelEntry NativeObligations NativeKernelSoundness NativeKernelCheckRefinement
  NativeKernelLent NativeKernelLentPlaces NativeKernelLentCalls NativeKernelLentDefine NativeKernelLentCheck
  NativeUnrTarget NativeUnrOutcomes NativeUnrCheck NativeUnrScope NativeUnrMachine NativeUnrRun
  NativeUnrLentMachine NativeUnrLentGaps NativeUnrContextPlace NativeKernelReachedTokens.
From CppL Require NativeKernelAdmittedContexts.
Import ListNotations.
Local Open Scope nat_scope.

Lemma publication_admitted : forall c r v, context_of (definitions c) (model_context c) ->
  checked_publication c r v -> admitted (rows_of (definitions c)) -> publication c r v.
Proof.
  intros c r v Tables (P & k & w & R & A & V & G & D & B & All) Rows.
  exists P, k, w. split; [exact R|]. split; [exact A|]. split; [exact V|].
  split; [exact G|]. split; [exact D|]. split; [exact B|]. split.
  - destruct (admitted_models _ _ Rows (proj1 Tables) (proj2 Tables)) as [M].
    exact (proj1 (proj2 (All _ Tables) M)).
  - intros C T. split; [exact (admitted_models _ _ Rows (proj1 T) (proj2 T))|].
    destruct (All _ T) as [Replay Sound]. split; [exact Replay|]. intro M. exact (proj2 (Sound M)).
Qed.

Definition as_reference c p :=
  Call (machine c) (low_byte_first c) (depth c) (before c)
    (definitions c) (revision c) (model_context c) (goal c) (evidence c) (limits c)
    (RLoc p) (goal_argument c) (evidence_argument c) (limits_argument c).

Definition at_reference c p f :=
  (context_argument c = RLoc p \/ context_argument c = RMove p) /\
  lent_callable (as_reference c p) p f.

Lemma lent_reference : forall c p f, lent_callable c p f -> at_reference c p f.
Proof.
  intros c p f (B & T & H & Rest). split; [now left|].
  split; [exact B|]. split; [exact T|]. split; [reflexivity|exact Rest].
Qed.

Definition check_start beyond c :=
  Running (at_caller beyond entry_point
    [context_argument c; goal_argument c; evidence_argument c; limits_argument c] Return) [] (before c).

Definition check_post c es o :=
  check_facts c es o /\
  match o with
  | Returned t r => next (before c) < next t /\
      forall v, verdict_of r = Publishes v ->
        checked_publication c r v /\ (admitted (rows_of (definitions c)) -> publication c r v)
  | Raised t _ => next (before c) < next t
  | _ => False
  end.

Theorem check_every_reference : forall beyond c p f, at_reference c p f ->
  exists o, leads (machine c) kernel_enter kernel_open (fun es => check_post c es o)
    (check_start beyond c) (Stopped o).
Proof.
  intros beyond c p f [Ref Call].
  pose proof (check_loan_callable _ _ _ Call) as Inner.
  destruct Call as (B & Tables & _ & F & Loan & A2 & A3 & A4 & R1 & R2 & R3 & R4).
  unfold context_held in F, Loan, R1. cbn [as_reference before goal evidence limits definitions revision model_context
    goal_argument evidence_argument limits_argument] in *.
  destruct (no_context c) as (Np & Ne & _).
  destruct (prepare_check _ _ _ _ _ _ _ _ _ _ _ _ Ref B F Loan A2 A3 A4 Np Ne
    ltac:(discriminate) ltac:(discriminate)) as (Loans & K & G & Gb & Gc & Gd).
  apply lies_representable, context_member_fits in R1. apply lies_representable, prop_fits' in R2.
  apply lies_representable, evidence_fits in R3. apply lies_representable, limits_member_fit in R4.
  set (v := under f (enc_context (definitions c) (revision c))) in *.
  destruct (check_replayable type_of_ok describe_kind_holds check_under_holds (choosing_as (machine c)) _ _ _ _ _ _ _ _ _
    (memory (with_loan (before c) v)) (next (with_loan (before c) v)) (loan_added _ _ B)
    R1 R2 R3 R4 G Gb Gc Gd) as (o & [N Ends] & Good).
  pose proof (lent_one beyond (kernel (choosing_as (machine c))) entry_point _ N (before c) p f v Loans K) as Run.
  cbn [map] in Run. specialize (Ends N (le_n N)).
  replace (State (memory (with_loan (before c) v)) (next (with_loan (before c) v)))
    with (with_loan (before c) v) in Ends by reflexivity.
  rewrite Ends in Run.
  destruct o as [t r|t x| |]; try contradiction Good; destruct Good as [Mem [Time Out]].
  - rewrite (proj1 (settled_unchanged beyond _ _ _ _ _ _ _ Mem) r) in Run.
    assert (Facts : check_facts (check_loan (as_reference c p) p f) [] (Returned t r))
      by exact (conj (conj Mem Time) Out).
    pose proof (proj2 (proj2 (any_context _ _ _ Inner Facts))) as Pub.
    assert (Same : through (carried (memory t) (at_cell (next (before c))) F_definitions p f) r = r).
    { destruct Out as [(u & P & k & -> & _)|(u & ->)]; reflexivity. }
    rewrite Same in Run. exists (Returned (State (memory (before c)) (next t)) r).
    eapply leads_weaken; [eapply lent_ends; [exact Run | exact I]|].
    intros es _. split.
    + split; [split; [reflexivity|exact (Nat.lt_le_incl _ _ Time)]|exact Out].
    + split; [exact Time|]. intros u Verdict. split; [exact (Pub _ Verdict)|].
      exact (publication_admitted _ _ _ Tables (Pub _ Verdict)).
  - rewrite (proj2 (settled_unchanged beyond _ _ _ _ _ _ _ Mem) x) in Run.
    eexists. eapply leads_weaken; [eapply lent_ends; [exact Run|exact Out]|].
    intros es Paid. split; [|exact Time]. split; [split; [reflexivity|exact (Nat.lt_le_incl _ _ Time)]|exact Paid].
Qed.

(* The caller need not supply an admission certificate after a call.
   This includes a refused definition and the store left by unwinding. *)
Theorem reference_after_define : forall beyond x g f es o c h,
  past_names kernel_names beyond -> lendable x g f -> is_loan x g f ->
  runs (host x) kernel_enter kernel_open (define_start beyond x g) es (Stopped o) ->
  ends_on o (before c) -> at_reference c (reached_by x g) h ->
  admitted (rows_of (definitions c)).
Proof.
  intros beyond x g f es o c h Past H Loan Run End [_ (_ & _ & _ & Read & _)].
  change (fetch (memory (before c)) (reached_by x g) = Some (under h (context_held c))) in Read.
  destruct (define_every_place beyond x g f Past H (lent_named _ _ _ Loan)) as (out & W & _ & Steps).
  destruct (leads_ends _ _ _ _ _ _ Steps _ _ Run) as [-> _].
  unfold define_result in W. unfold is_loan in Loan. rewrite Loan in W.
  assert (Previous : admitted (rows_of (context_definitions x))) by exact (proj1 (proj2 (proj2 H))).
  assert (From : forall k ds r, fetch (memory (before c)) (reached_by x g) =
      Some (under k (enc_context ds r)) -> admitted (rows_of ds) -> admitted (rows_of (definitions c))).
  { intros k ds r F A. rewrite Read in F. apply (f_equal (option_map (under F_definitions))) in F.
    change (Some (enc_context (definitions c) (revision c)) = Some (enc_context ds r)) in F.
    assert (Same : enc_context (definitions c) (revision c) = enc_context ds r) by congruence.
    rewrite (NativeKernelAdmittedContexts.context_definitions_unique _ _ _ _ Same).
    exact A. }
  destruct out as [t r|t e| |]; try contradiction; cbn [ends_on] in End; subst t.
  - destruct W as (_ & M & _ & [(d & token & _ & _ & A & _ & F & _)|(u & _ & _ & F)]).
    + eapply From; [exact F|]. unfold rows_of. rewrite map_app. exact (admitted_more _ _ Previous A).
    + exact (From f _ _ F Previous).
  - exact (From f _ _ (proj2 (proj2 (proj2 (proj2 W)))) Previous).
Qed.

Theorem define_then_check : forall beyond x g f es o c h fs t r v,
  past_names kernel_names beyond -> lendable x g f -> is_loan x g f ->
  runs (host x) kernel_enter kernel_open (define_start beyond x g) es (Stopped o) ->
  ends_on o (before c) -> at_reference c (reached_by x g) h ->
  runs (machine c) kernel_enter kernel_open (check_start beyond c) fs (Stopped (Returned t r)) ->
  verdict_of r = Publishes v ->
  memory t = memory (before c) /\ next (before c) < next t /\ publication c r v.
Proof.
  intros beyond x g f es o c h fs t r v Past Ready Loan Define End Ref Check Verdict.
  destruct (check_every_reference beyond _ _ _ Ref) as (out & Run).
  destruct (leads_ends _ _ _ _ _ _ Run _ _ Check) as [<- [[[Same _] _] [Time All]]].
  exact (conj Same (conj Time (proj2 (All v Verdict)
    (reference_after_define _ _ _ _ _ _ _ _ Past Ready Loan Define End Ref)))).
Qed.

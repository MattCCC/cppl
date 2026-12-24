(* The two public calls on the machine. From every store and arguments a caller
   may pass every run is complete, whatever is picked on the way, and ends as
   the refinement theorems of the evaluator say. The order in which the
   platform takes the operands of a group is any; that its number is no trial
   is arranged for the evaluator, not asked of the platform. *)
From Stdlib Require Import List ZArith Bool Arith Factorial.
From CppL Require Import NativeUnrTarget NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxLogic NativeCxxOrderBridge NativeKernelProgram NativeKernelEncoding NativeKernelRepresentation
  NativeKernelSourceDispatch KernelEntry NativeObligations NativeKernelSoundness NativeKernelAcceptance
  NativeKernelCheckRefinement NativeKernelArgumentOwners NativeKernelDefinitionRefinement
  NativeKernelOpenRefusal NativeKernelOpenDefinitionRefusal NativeKernelOpenCaller
  NativeUnrMachine NativeUnrRealize NativeUnrRun NativeUnrOutcomes NativeUnrCheck NativeUnrGap NativeUnrCompose NativeUnrHost.
Import ListNotations.
Local Open Scope nat_scope.

(* The program that the bytes hold is the one the evaluator was run on, and its
   marks are those of the kernel's functions. *)
Lemma same_entered : entered captured = kernel_enter.
Proof. unfold entered, kernel_enter. reflexivity. Qed.
Lemma same_opened : opened captured = kernel_open.
Proof. unfold opened, kernel_open. reflexivity. Qed.

Definition ending (i : invocation) (es : list event) (o : outcome state rv) : Prop :=
  runs (NativeUnrTarget.environment i) (entered captured) (opened captured) (launched i (symbol i)) es (Stopped o).
(* Whatever is picked on the way, the call ends with o, and what it did until
   then meets P. *)
Definition ends (i : invocation) (P : list event -> Prop) (o : outcome state rv) : Prop :=
  leads (NativeUnrTarget.environment i) (entered captured) (opened captured) P (launched i (symbol i)) (Stopped o).

Lemma check_ends : forall c im, supplied c -> exists o, ends (Check c im) (fun es => check_facts c es o) o.
Proof.
  intros c im (B & A1 & A2 & A3 & A4 & R1 & R2 & R3 & R4).
  apply lies_representable, context_member_fits in R1. apply lies_representable, prop_fits' in R2.
  apply lies_representable, evidence_fits in R3. apply lies_representable, limits_member_fit in R4.
  unfold ends. rewrite same_entered, same_opened. unfold launched, check_facts, restored, replay.
  cbn [NativeUnrTarget.environment symbol arguments store_at].
  destruct c as [E low dep [M n] ds rev C P e L a b cv dv].
  cbn [machine low_byte_first depth before definitions revision model_context goal evidence limits context_argument goal_argument
    evidence_argument limits_argument memory next] in *.
  destruct (check_replayable type_of_ok describe_kind_holds check_under_holds (choosing_as E) a b cv dv ds rev P e L M n
    B R1 R2 R3 R4 A1 A2 A3 A4) as (o & [N Ends] & Good).
  pose proof (call_runs E entry_point [a; b; cv; dv] N (State M n) o (Ends N (le_n N))) as Run.
  destruct o as [t r|t x| |]; try contradiction; destruct Good as (Mem & Time & Good).
  - exists (Returned t r). apply (leads_weaken _ _ _ _ _ _ Run). intros es _. exact (conj (conj Mem Time) Good).
  - exists (Raised t x). apply (leads_weaken _ _ _ _ _ _ Run). intros es Paid. exact (conj (conj Mem Time) (Paid Good)).
Qed.

Lemma define_ends : forall x, extendable x -> exists o,
  ends (Define x) (fun es => boundary (Define x) es o) o /\ extends_well x (Some o).
Proof.
  intros x Ready. unfold ends. rewrite same_entered, same_opened. unfold launched.
  cbn [NativeUnrTarget.environment symbol arguments store_at boundary].
  set (turns := fun n => fact widest + turn (host x) n).
  destruct (source_definition_terminates (with_choice x turns 0) (choice_extendable x turns 0 Ready)) as [d Done].
  specialize (Done 0). rewrite Nat.add_0_r in Done.
  destruct (kernel (host (with_choice x turns 0)) define_point
    [RLoc (context_place (with_choice x turns 0)); definition_argument (with_choice x turns 0)] d
    (store_before (with_choice x turns 0))) as [o|] eqn:Run; [clear Done | contradiction Done; reflexivity].
  change (kernel (choosing_as (host x)) define_point [RLoc (context_place x); definition_argument x] d (store_before x) = Some o) in Run.
  assert (Ran : run_define (with_choice x turns d) = Some o) by exact Run.
  pose proof (source_definition_refinement (with_choice x turns d) (choice_extendable x turns d Ready)) as Well.
  rewrite Ran in Well. apply choice_well in Well.
  pose proof (call_runs (host x) define_point _ d _ o Run) as Steps.
  destruct o as [t r|t e| |]; try contradiction.
  - exists (Returned t r). split; [|exact Well]. apply (leads_weaken _ _ _ _ _ _ Steps). intros es _.
    split; [exists turns, d; exact Ran | exact I].
  - exists (Raised t e). split; [|exact Well]. apply (leads_weaken _ _ _ _ _ _ Steps). intros es Paid.
    split; [exists turns, d; exact Ran|]. exact (Paid (proj1 Well)).
Qed.

(* The same calls with a gap in the goal, the evidence or the Definition. *)
Lemma check_gap_ends : forall c im, open_supplied c -> has_gap c -> exists o, ends (CheckGap c im) (fun es => gap_facts c es o) o.
Proof.
  intros c im (B & A1 & A2 & A3 & A4 & _ & _ & _ & R4) Gap. apply open_representable, limits_member_fit in R4.
  unfold ends. rewrite same_entered, same_opened. unfold launched, gap_facts. cbn [NativeUnrTarget.environment symbol arguments store_at].
  destruct c as [E low dep [M n] ds rev C P e L a b cv dv]. unfold has_gap in Gap.
  cbn [open_machine open_low_byte_first open_depth open_before open_definitions open_revision open_model open_goal open_evidence open_limits
    open_context_argument open_goal_argument open_evidence_argument open_limits_argument memory next] in *.
  destruct (gap_refused (choosing_as E) a b cv dv ds rev P e L M n B R4 A1 A2 A3 A4 Gap) as (o & [N Ends] & Good).
  pose proof (call_runs E entry_point [a; b; cv; dv] N (State M n) o (Ends N (le_n N))) as Run.
  destruct o as [t r|t x| |]; try contradiction; destruct Good as (Mem & Time & Good).
  - exists (Returned t r). apply (leads_weaken _ _ _ _ _ _ Run). intros es _. split; [exact (conj Mem Time)|]. rewrite Good. eexists. reflexivity.
  - exists (Raised t x). apply (leads_weaken _ _ _ _ _ _ Run). intros es Paid. exact (conj (conj Mem Time) (Paid Good)).
Qed.
Lemma define_gap_ends : forall x, open_extendable x -> definition_has_gap x -> exists o,
  ends (DefineGap x) (fun es => boundary (DefineGap x) es o) o.
Proof.
  intros x Ready Gap. unfold ends. rewrite same_entered, same_opened. unfold launched.
  cbn [NativeUnrTarget.environment symbol arguments store_at boundary].
  destruct (definition_gap_ends (choosing_as (open_host x)) x Ready Gap) as (o & [N Ends] & Good).
  pose proof (call_runs (open_host x) define_point (open_define_arguments x) N (open_store x) o (Ends N (le_n N))) as Run.
  destruct o as [t r|t e| |]; try contradiction; destruct Good as (Good & Time & Pd).
  - exists (Returned t r). apply (leads_weaken _ _ _ _ _ _ Run). intros es _. split; [|exact I].
    exact (conj (conj (answer_is_error _ _ _ Good) (passed_refuses x _ Ready Pd)) Time).
  - exists (Raised t e). apply (leads_weaken _ _ _ _ _ _ Run). intros es Paid. pose proof (Paid Good) as Cause. split; [|exact Cause].
    destruct Cause as (op & part & ds & _ & Failed).
    exact (conj (conj Good (conj (serve_failure _ _ _ _ _ Failed) (passed_refuses x _ Ready Pd))) Time).
Qed.

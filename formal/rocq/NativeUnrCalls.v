(* The two public calls on the machine. From every store and arguments a caller
   may pass there is one complete run, and it ends as the refinement theorems of
   the evaluator say. The order in which the platform takes the operands of a
   group is any; that its number is no trial is arranged for the evaluator, not
   asked of the platform. *)
From Stdlib Require Import List ZArith Bool Arith Factorial.
From CppL Require Import NativeUnrTarget NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxLogic NativeCxxOrderBridge NativeKernelProgram NativeKernelEncoding NativeKernelRepresentation
  NativeKernelSourceDispatch KernelEntry NativeObligations NativeKernelSoundness NativeKernelAcceptance
  NativeKernelCheckRefinement NativeKernelArgumentOwners NativeKernelDefinitionRefinement
  NativeUnrMachine NativeUnrRealize NativeUnrRun NativeUnrOutcomes NativeUnrCheck NativeUnrCompose NativeUnrHost.
Import ListNotations.
Local Open Scope nat_scope.

(* The program that the bytes hold is the one the evaluator was run on. *)
Lemma same_entered : entered captured = kernel_enter.
Proof. reflexivity. Qed.
Lemma same_opened : opened captured = kernel_open.
Proof. reflexivity. Qed.

Definition ending (i : invocation) (es : list event) (o : outcome state rv) : Prop :=
  runs (NativeUnrTarget.environment i) (entered captured) (opened captured) (launched i (symbol i)) es (Stopped o).

Lemma check_ends : forall c im, supplied c -> exists es o, ending (Check c im) es o /\ check_facts c es o.
Proof.
  intros c im (B & A1 & A2 & A3 & A4 & R1 & R2 & R3 & R4).
  apply lies_representable, context_member_fits in R1. apply lies_representable, prop_fits' in R2.
  apply lies_representable, evidence_fits in R3. apply lies_representable, limits_member_fit in R4.
  unfold ending. rewrite same_entered, same_opened. unfold launched, check_facts, restored, replay.
  cbn [NativeUnrTarget.environment symbol arguments store_at].
  destruct c as [E low dep [M n] ds rev C P e L a b cv dv].
  cbn [machine low_byte_first depth before definitions revision model_context goal evidence limits context_argument goal_argument
    evidence_argument limits_argument memory next] in *.
  destruct (check_replayable type_of_ok describe_kind_holds check_under_holds (choosing_as E) a b cv dv ds rev P e L M n
    B R1 R2 R3 R4 A1 A2 A3 A4) as (o & [N Ends] & Good).
  pose proof (call_runs E entry_point [a; b; cv; dv] N (State M n) o (Ends N (le_n N))) as Run.
  destruct o as [t r|t x| |]; try contradiction; destruct Good as (Mem & Time & Good).
  - destruct Run as [es Run]. exists es, (Returned t r). exact (conj Run (conj (conj Mem Time) Good)).
  - destruct Run as [es [Run Paid]]. exists es, (Raised t x). exact (conj Run (conj (conj Mem Time) (Paid Good))).
Qed.

Lemma define_ends : forall x, extendable x -> exists es o,
  ending (Define x) es o /\ boundary (Define x) es o /\ extends_well x (Some o).
Proof.
  intros x Ready. unfold ending. rewrite same_entered, same_opened. unfold launched.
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
  - destruct Steps as [es Steps]. exists es, (Returned t r). split; [exact Steps|]. split; [|exact Well].
    split; [exists turns, d; exact Ran | exact I].
  - destruct Steps as [es [Steps Paid]]. exists es, (Raised t e). split; [exact Steps|]. split; [|exact Well].
    split; [exists turns, d; exact Ran|]. exact (Paid (proj1 Well)).
Qed.

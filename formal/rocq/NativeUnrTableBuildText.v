From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableRank NativeUnrTableValues NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTableDispatch NativeUnrTableSource
  NativeUnrTableBirth NativeUnrTableArguments NativeUnrTablePathStep NativeUnrTableRegistrationHost NativeUnrTableSubtractCalls
  NativeUnrTableSubtractBridge NativeUnrTableSubtractReference NativeUnrTableSubtractDispatch NativeUnrTableClientPath NativeUnrTableRegistrationConstrain.
From CppL Require Import NativeUnrTableSubtractLoop NativeUnrTableSubtractResult NativeUnrTableRangeSteps.
From CppL Require NativeUnrTablePathRepeat NativeKernelSubtractDiagnostic.
From CppL Require Import NativeUnrTableSubtractText NativeUnrTableSubtractRange.
From CppL Require Import NativeUnrTableNaturalInsert NativeUnrTableScaleMultiply NativeUnrTableScaleProduct NativeUnrTableScaleTurn.
From CppL Require Import NativeUnrTableScaleText NativeUnrTableSubtractCopy NativeUnrTableSubtractInvocation.
From CppL Require NativeUnrTableRegistrationRange.
From CppL Require Import NativeUnrTableFinishText.
From CppL Require Import NativeUnrTableFinishInvocation.
Import BodySteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation kernel_marks := NativeUnrRun.kernel_marks.
Local Abbreviation fits z := (NativeCxxInteger.in_kind (KI 128) z).
Local Abbreviation diagnostic_cost := NativeUnrTablePathRepeat.diagnostic_cost.
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.given_here.

Definition linear_env this p q n :=
  [("margin",LObj (RInt (KI 128)) (at_cell n));("rhs",LRef (RClass C_Expression) q);
   ("lhs",LRef (RClass C_Expression) p);("this",LRef RAny this)].
Definition linear_tail := Eval vm_compute in
  match kernel_function 460 with
  | Some f => match fn_body f with Some (SBlock (SSeq _ rest)) => rest | _ => SSkip end
  | None => SSkip end.
Definition linear_after this p q n r :=
  let env := linear_env this p q n in
  let init := IEq (ECall (EFunction 462) [EId "lhs" []; EId "rhs" []]) in
  let ty := declared_type kernel_names kernel_global kernel_tables division_scope (NativeUnrSource.declared env) RAny init in
  NativeUnrLibrary.into kernel_layout RAny r (fun v =>
    NativeUnrSource.with_object kernel_tables kernel_marks None RAny v
      (fun a => run_statement finish_kind None (("difference",LObj ty a)::env) linear_tail (fun _ => done CNext))
      (fun c => then_ (done c) (done CNext)
         (fun u => NativeUnrSource.returned finish_kind u (fun x => Leave (Return x))))).

Lemma linear_prefix : forall E M n this p q lhs rhs x y arg kind margin ret K,
  let N := factor_memory n margin M in let F := result_stack n ret K in
  fetch M p = Some (enc_expression lhs x) -> fetch M q = Some (enc_expression rhs y) ->
  NativeCxxLogic.gives M arg (VInt kind margin) -> fits_wide margin ->
  passage E [] (Running (Invoke 460 [RLoc this;RLoc p;RLoc q;arg] ret) K (State M n))
    (Running (Invoke 462 [RLoc p; RLoc q] (linear_after this p q n)) F (State N (S n))).
Proof.
  intros * Left Right Arg Wide.
  refine (passage_join E [] _ (Running (Begin (V_wide margin) _) _ (State M n)) _ _ _ _).
  - destruct arg as [v|loc|loc]; cbn [NativeCxxLogic.gives] in Arg; [subst v | | contradiction].
    all: nested_call; expose_source; eapply pass_peek; [exact Left|reflexivity|]; expose_source.
    all: eapply pass_peek; [exact Right|reflexivity|]; expose_source.
    2: eapply pass_load; [exact Arg|reflexivity|reflexivity|expose_source].
    all: rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind margin) Wide));
      apply resting.
  - apply pass_begin. expose_source.
    apply resting.
Qed.

Definition held_sub (p : nat) rs z N :=
  (p,Cell 0 (VExp (RClass C_Expression) (RClass C_CoreError) true (enc_expression rs z)))::N.
Definition difference_at p := extend 0 (at_cell p) PSome.
Definition linear_stack a n ret K := Automatic a :: result_stack n ret K.
Definition linear_end r :=
  NativeUnrSource.finish kernel_layout finish_kind r
    (fun c => Leave (then_ (done c) (done CNext)
      (fun u => NativeUnrSource.returned finish_kind u (fun x => Leave (Return x))))).
Lemma linear_use : forall E M n this p q m a rs z ret K,
  let N := factor_memory n m M in
  let L := held_sub a rs z N in
  n < a -> fits_wide m ->
  passage E [] (Running (linear_after this p q n (successful rs z)) (result_stack n ret K) (State N a))
    (Running (Invoke 463 [RLoc (difference_at a); RVal (V_wide m)] linear_end)
      (linear_stack a n ret K) (State L (S (S a)))).
Proof.
  intros * Early Fit.
  expose_source. apply pass_begin. expose_source.
  eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
  expose_source. apply pass_order. intro digit. cbv beta.
  assert (Pick : digit mod 2 = 0 \/ digit mod 2 = 1)
    by (pose proof (Nat.mod_upper_bound digit 2 ltac:(discriminate)); lia).
  lazymatch goal with |- passage _ _ (Running (in_any_order _ ?us _ _) _ _) _ =>
    let head := eval hnf in us in
    let args := lazymatch head with ?x :: ?tail =>
       let rest := eval hnf in tail in
       lazymatch rest with ?y :: ?endargs => constr:([x;y]) end end in
    change us with args
  end.
  unfold in_any_order. cbn [map List.length NativeCxxOperands.indexed NativeCxxOperands.ordered].
  destruct Pick as [-> | ->]; cbn [NativeCxxOperands.taken_out]; expose_source.
  all: repeat first [
    eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source]
    | eapply pass_part; [exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|reflexivity|expose_source]
    | eapply pass_load;
        [cbn [born memory next tick]; rewrite NativeCxxLogic.fetch_there by (change (n <> a);lia);
          exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source]
    | rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind m) Fit)); expose_source].
  all: lazymatch goal with |- passage _ _ (Running (Invoke ?id _ _) _ _) _ => change id with 463%positive end.
  all: apply resting.
Qed.

Local Ltac unwind_call :=
  refine (crossing _ _ (Action Unwind) _ _ [] _ _ (resting _ _)); [exact I|intros; reflexivity].

Lemma linear_throw : forall E M n m a e ret K,
  passage E [] (Unwound e (result_stack n ret K) (State (factor_memory n m M) a))
    (ends ret K (State M a) (Thrown e)).
Proof. intros. apply pass_drop. unwind_call. Qed.

Definition reported_constraint E c msg :=
  match serve E c 0 [Text (String.length msg)] with
  | Some err => Thrown err
  | None => constraint_reply false (NativeKernelSubtractDiagnostic.malformed msg)
  end.

Local Opaque NativeUnrMarks.declared_class.
Lemma linear_error : forall E M n this p q m a msg ret K,
  msg <> "" ->
  passage E (diagnostic_cost (S a) msg) (Running (linear_after this p q n (diagnostic_value msg))
      (result_stack n ret K) (State (factor_memory n m M) a))
    (ends ret K (State M (S (S a))) (reported_constraint E (S a) msg)).
Proof.
  intros * Nonempty.
  destruct msg as [|ch rest]; [contradiction|].
  expose_source. apply pass_begin. expose_source.
  assert (Plain : NativeUnrMarks.declared_class kernel_marks division_scope "difference" = None)
    by (vm_compute; reflexivity).
  assert (No : NativeUnrMarks.table_here kernel_marks division_scope (EId "difference" []) = false)
    by (vm_compute; reflexivity).
  eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  lazymatch goal with |- passage _ _ (Running ?cmd _ _) _ =>
    lazymatch cmd with context [NativeUnrSource.object_class _ _ ?env ?e] =>
      change (NativeUnrSource.object_class kernel_marks division_scope env e)
        with (NativeUnrMarks.declared_class kernel_marks division_scope "difference")
    end end.
  rewrite Plain. expose_source. rewrite No. expose_source.
  eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  eapply pass_part; [exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|reflexivity|expose_source].
  eapply pass_load with (v:=NativeKernelSubtractDiagnostic.malformed (String ch rest)).
  { unfold fetch; cbn [tick born memory next root extend at_cell].
    rewrite NativeCxxHeapLogic.lookup_cons_eq. reflexivity. }
  { reflexivity. } { reflexivity. }
  expose_source. apply pass_acquire. cbn [born memory next].
  unfold reported_constraint.
  change (copy_needs (NativeKernelSubtractDiagnostic.malformed (String ch rest)))
    with [Text (String.length (String ch rest))].
  destruct (serve E (S a) 0 [Text (String.length (String ch rest))]).
  - apply pass_drop. apply linear_throw.
  - expose_source. apply pass_leave. expose_source. apply pass_leave.
    expose_source. step_control. apply resting.
Qed.

Lemma linear_return : forall E M n m a rs z ret K c r v,
  let N := held_sub a rs z (factor_memory n m M) in let F := linear_stack a n ret K in
  passage E [] (ends linear_end F (State N c) (constraint_reply r v))
    (ends ret K (State M c) (constraint_reply r v)).
Proof.
  intros. destruct r; cbn [ends constraint_reply]; expose_source; apply pass_leave;
    expose_source; apply pass_leave; expose_source; step_control; apply resting.
Qed.

Lemma linear_rethrow : forall E M n m a rs z ret K c e,
  let N := held_sub a rs z (factor_memory n m M) in let F := linear_stack a n ret K in
  passage E [] (ends linear_end F (State N c) (Thrown e))
    (ends ret K (State M c) (Thrown e)).
Proof. intros. cbn [ends]. apply pass_drop. apply linear_throw. Qed.

Lemma linear_forward : forall E M n m a rs z ret K c r k,
  let N := held_sub a rs z (factor_memory n m M) in let F := linear_stack a n ret K in
  finish_answer (kept_pairs rs) k r ->
  passage E [] (ends linear_end F (State N c) r) (ends ret K (State M c) r).
Proof.
  intros * Ans. destruct r; [|apply linear_rethrow].
  cbn [finish_answer] in Ans. rewrite Ans. destruct (fits k); apply linear_return.
Qed.

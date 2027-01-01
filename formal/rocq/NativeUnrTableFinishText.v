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
From CppL Require Certificate.
Import BodySteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation kernel_marks := NativeUnrRun.kernel_marks.
Local Abbreviation fits z := (NativeCxxInteger.in_kind (KI 128) z).
Local Abbreviation diagnostic_cost := NativeUnrTablePathRepeat.diagnostic_cost.
Local Abbreviation diagnostic_result := NativeUnrTablePathRepeat.diagnostic_result.
Local Abbreviation diagnostic_clock := NativeUnrTablePathRepeat.diagnostic_clock.

Local Opaque NativeUnrMarks.given_here NativeUnrMarks.table_here NativeUnrMarks.table_entry.

(* The input is the table. The constraint owns a vector of copied pairs. *)
Definition constraint_value rs k := enc_constraint {| Certificate.terms := rs; Certificate.constant := k |}.
Definition building p y M g rs k :=
  (S p,Cell g (constraint_value rs k)) :: factor_memory p y M.
Definition finish_kind := ByValue (RExp (RClass C_LinearConstraint) (RClass C_CoreError)).
Definition finish_env p q :=
  [("constraint",LObj (RClass C_LinearConstraint) (at_cell (S p)));
   ("extra",LObj (RInt (KI 128)) (at_cell p));("expression",LRef (RClass C_Expression) q)].
Definition finish_parts := Eval vm_compute in
  match kernel_function 463 with
  | Some f => match fn_body f with
    | Some (SBlock (SSeq _ (SSeq (SForRange _ _ _ a) b))) => (a,b)
    | _ => (SSkip,SSkip) end
  | None => (SSkip,SSkip) end.
Definition finish_body p q donor :=
  NativeUnrSource.declare_names kernel_layout division_scope (TyRef (TyConst TyAuto))
    ["variable";"coefficient"] (RLoc donor) (finish_env p q)
    (fun scope => run_statement finish_kind None scope (fst finish_parts) (fun _ => done CNext)).
Definition finish_range p q :=
  NativeUnrSource.range_from kernel_marks division_scope scale_terms (RLoc (terms_member q)) (finish_body p q).
Definition finish_ret p q c :=
  match c with
  | CNext => run_statement finish_kind None (finish_env p q) (snd finish_parts) (fun _ => done CNext)
  | _ => done c
  end (fun u => Leave (then_ (done u) (done CNext)
      (fun r => NativeUnrSource.returned finish_kind r (fun x => Leave (Return x))))).

Lemma finish_entries : forall E M n q rhs x arg kind y ret K,
  let N := building n y M 0 [] 0 in
  fetch M q = Some (enc_expression rhs x) ->
  NativeCxxLogic.gives M arg (VInt kind y) -> fits_wide y ->
  direct_recording E [] (Running (Invoke 463 [RLoc q;arg] ret) K (State M n))
    (Running (finish_range n q (finish_ret n q)) (scale_stack n ret K) (State N (S (S n)))).
Proof.
  intros * Get Arg Y.
  refine (seen_passage_join ask_event write_event E [] _ (Running (Begin (V_wide y) _) _ (State M n)) _ _ _ _).
  - destruct arg as [v|p|p]; cbn [NativeCxxLogic.gives] in Arg; [subst v | | contradiction].
    all: nested_call; expose_source; eapply (seen_pass_peek ask_event write_event); [exact Get|reflexivity|]; expose_source.
    2: eapply (seen_pass_load ask_event write_event); [exact Arg|reflexivity|reflexivity|expose_source].
    all: rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind y) Y));
      apply (seen_resting ask_event write_event).
  - apply (seen_pass_begin ask_event write_event). expose_source. apply (seen_pass_begin ask_event write_event). expose_source. apply (seen_resting ask_event write_event).
Qed.

Lemma finish_reads : forall E M n q rhs x arg kind y ret K,
  let N := building n y M 0 [] 0 in
  fetch M q = Some (enc_expression rhs x) ->
  NativeCxxLogic.gives M arg (VInt kind y) -> fits_wide y ->
  recording E [] (Running (Invoke 463 [RLoc q;arg] ret) K (State M n))
    (Running (finish_range n q (finish_ret n q)) (scale_stack n ret K) (State N (S (S n)))).
Proof. intros * Get Arg Y. exact (recorded_client _ _ _ _ (finish_entries _ _ _ _ _ _ _ _ _ _ _ Get Arg Y)). Qed.

Lemma begin_finish : forall E M n q rhs x arg kind y ret K,
  let N := building n y M 0 [] 0 in
  fetch M q = Some (enc_expression rhs x) ->
  NativeCxxLogic.gives M arg (VInt kind y) -> fits_wide y ->
  passage E [] (Running (Invoke 463 [RLoc q;arg] ret) K (State M n))
    (Running (finish_range n q (finish_ret n q)) (scale_stack n ret K) (State N (S (S n)))).
Proof.
  intros * Get Arg Y. exact (recording_cost _ _ _ _ (finish_reads E M n q rhs x arg kind y ret K Get Arg Y)).
Qed.

Local Ltac unwind_call :=
  refine (crossing _ _ (Action Unwind) _ _ [] _ _ (resting _ _)); [exact I|intros; reflexivity].

Definition add_pair (rs : list (nat * Z)) :=
  [Append (RPair (RInt (KU 32)) (RInt (KI 128))) (S (List.length rs))].
Definition pair_cost (c : nat) rs z := if Z.eqb z 0 then [] else [(c,0,add_pair rs)].
Definition pair_error E c rs z := if Z.eqb z 0 then None else serve E c 0 (add_pair rs).
Definition advance_when z n := if Z.eqb z 0 then n else S n.
Definition store_pair rs (ix : nat) z := if Z.eqb z 0 then rs else rs ++ [(ix,z)].

Definition pair_events E n p rs ix z :=
  if Z.eqb z 0 then [] else
  RequestAt n 0 (add_pair rs) ::
  match serve E n 0 (add_pair rs) with
  | Some _ => []
  | None => [ChangeCell true (terms_member (at_cell (S p)))
      (VVec (RPair (RInt (KU 32)) (RInt (KI 128)))
        (map (enc_row (KI 128)) rs ++ [VPair (V_index ix) (V_wide z)]))]
  end.

Lemma finish_actions : forall E M n p q g rs y donor ix z k ret K,
  let N := building p y M g rs 0 in let F := scale_stack p ret K in
  fetch N donor = Some (VPair (V_index ix) (V_wide z)) ->
  fits_index ix -> fits_wide z ->
  direct_recording E (pair_events E n p rs ix z)
    (Running (finish_body p q donor k) F (State N n))
    (match pair_error E n rs z with
     | Some err => ends ret K (State M (S n)) (Thrown err)
     | None => Running (k CNext) F
        (State (building p y M (advance_when z g) (store_pair rs ix z) 0) (advance_when z n))
     end).
Proof.
  intros * Row Fit Wide.
  pose proof (NativeCxxLogic.fetch_member _ _ F_second _ (V_wide z) Row eq_refl) as Second.
  pose proof (NativeCxxLogic.fetch_member _ _ F_first _ (V_index ix) Row eq_refl) as FirstKey.
  expose_source. eapply (seen_pass_load ask_event write_event); [exact Row|reflexivity|reflexivity|].
  expose_source. eapply (seen_pass_load ask_event write_event); [exact Second|reflexivity|reflexivity|]. expose_source.
  change (Z.max 128 32) with 128%Z.
  rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind z) Wide)).
  change (NativeCxxInteger.convert (KI 128) 0) with 0%Z.
  unfold pair_events,pair_error,advance_when,store_pair.
  destruct (Z.eqb z 0); expose_source; [apply (seen_resting ask_event write_event)|].
  assert (Vector : NativeUnrMarks.table_here kernel_marks division_scope
    (EMember (EId "constraint" []) "terms") = false) by (vm_compute; reflexivity).
  rewrite Vector. expose_source.
  set (t := RPair (RInt (KU 32)) (RInt (KI 128))).
  pose proof (NativeCxxLogic.fetch_here (S p) g (constraint_value rs 0) [] (factor_memory p y M)) as Root.
  eapply (seen_pass_load ask_event write_event) with (v:=VVec t (map (enc_row (KI 128)) rs)).
  { exact (NativeCxxLogic.fetch_member _ _ F_terms _ _ Root eq_refl). }
  { reflexivity. } { reflexivity. }
  expose_source. rewrite length_map. refine (seen_pass_acquire ask_event write_event E _ _ _ _ _ _ _).
  cbn [next]. unfold add_pair. fold t.
  destruct (serve E n 0 [Append t (S (List.length rs))]) as [err|].
  - apply (seen_pass_drop ask_event write_event). apply (seen_pass_drop ask_event write_event).
    refine (seen_crossing ask_event write_event _ _ (Action Unwind) _ _ [] _ _
      (seen_resting ask_event write_event _ _)); [exact I|intros; reflexivity].
  - expose_source. eapply (seen_pass_load ask_event write_event); [exact FirstKey|reflexivity|reflexivity|].
    expose_source. eapply (seen_pass_load ask_event write_event); [exact Second|reflexivity|reflexivity|]. expose_source.
    rewrite (NativeCxxInteger.convert_in_kind _ _ (index_kind _ Fit)),
      (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind z) Wide)).
    assert (Put : assign true N (terms_member (at_cell (S p)))
        (VVec t (map (enc_row (KI 128)) rs ++ [VPair (V_index ix) (V_wide z)])) =
       Some (building p y M (S g) (rs ++ [(ix,z)]) 0)).
    { unfold building,constraint_value,enc_constraint. cbn [Certificate.terms].
      rewrite map_app. apply NativeCxxLogic.assign_here. reflexivity. }
    eapply (seen_pass_write ask_event write_event _ _ _ _ _ _ _ _ _ []); [exact Root|reflexivity|exact Put|].
    expose_source. apply (seen_resting ask_event write_event).
Qed.

Lemma finish_changes : forall E M n p q g rs y donor ix z k ret K,
  let N := building p y M g rs 0 in let F := scale_stack p ret K in
  fetch N donor = Some (VPair (V_index ix) (V_wide z)) ->
  fits_index ix -> fits_wide z ->
  recording E (pair_events E n p rs ix z)
    (Running (finish_body p q donor k) F (State N n))
    (match pair_error E n rs z with
     | Some err => ends ret K (State M (S n)) (Thrown err)
     | None => Running (k CNext) F
        (State (building p y M (advance_when z g) (store_pair rs ix z) 0) (advance_when z n))
     end).
Proof. intros * Row Fit Wide. exact (recorded_client _ _ _ _ (finish_actions _ _ _ _ _ _ _ _ _ _ _ _ _ _ Row Fit Wide)). Qed.

Lemma finish_step : forall E M n p q g rs y donor ix z k ret K,
  let N := building p y M g rs 0 in let F := scale_stack p ret K in
  fetch N donor = Some (VPair (V_index ix) (V_wide z)) ->
  fits_index ix -> fits_wide z ->
  passage E (pair_cost n rs z)
    (Running (finish_body p q donor k) F (State N n))
    (match pair_error E n rs z with
     | Some err => ends ret K (State M (S n)) (Thrown err)
     | None => Running (k CNext) F
        (State (building p y M (advance_when z g) (store_pair rs ix z) 0) (advance_when z n))
     end).
Proof.
  intros * Row Fit Wide.
  pose proof (recording_cost _ _ _ _ (finish_changes E M n p q g rs y donor ix z k ret K Row Fit Wide)) as Run.
  replace (pair_cost n rs z) with (requests (pair_events E n p rs ix z)); [exact Run|].
  unfold pair_cost,pair_events. destruct (Z.eqb z 0); [reflexivity|].
  destruct (serve E n 0 (add_pair rs)); reflexivity.
Qed.

Definition constraint_reply (ok : bool) v :=
  Normal (RVal (VExp (RClass C_LinearConstraint) (RClass C_CoreError) ok v)).
Definition closing_finish E n rs k :=
  if fits k then constraint_reply true (constraint_value rs k)
  else match serve E (S (S (S n))) 0 [Text (String.length constant_message)] with
       | Some err => Thrown err
       | None => constraint_reply false (NativeKernelSubtractDiagnostic.malformed constant_message)
       end.
Definition finish_cost (n : nat) k :=
  if fits k then [] else diagnostic_cost (S (S (S n))) constant_message.
Definition finish_clock E n k :=
  if fits k then S (S (S n)) else diagnostic_clock E (S (S (S n))) constant_message.

Lemma finish_prefix : forall E x y z writes cost (ok : bool),
  direct_recording E writes x y -> requests writes = [] ->
  (if ok then direct_recording E [] else passage E cost) y z ->
  (if ok then direct_recording E writes else passage E cost) x z.
Proof.
  intros * Run Quiet Tail. destruct ok.
  - rewrite <- (app_nil_r writes). exact (seen_passage_join _ _ _ _ _ _ _ _ Run Tail).
  - pose proof (recording_cost _ _ _ _ (recorded_client _ _ _ _ Run)) as Start.
    rewrite Quiet in Start. exact (passage_join _ [] _ _ _ _ Start Tail).
Qed.

Lemma finish_events : forall E M n p q g rs x y ret K,
  let N := building p y M g rs 0 in
  NativeCxxLogic.below n N ->
  fetch N (constant_field q) = Some (V_wide x) -> fits_wide x -> fits_wide y ->
  (if fits (x+y) then direct_recording E
    [ChangeCell false (constant_field (at_cell (S p))) (V_wide x);
     ChangeCell false (constant_field (at_cell (S p))) (V_wide (NativeCxxInteger.convert (KI 128) (x+y)))]
   else passage E (finish_cost n (x+y))) (Running (finish_ret p q CNext)
    (scale_stack p ret K) (State N n))
    (ends ret K (State M (finish_clock E n (x+y))) (closing_finish E n rs (x+y))).
Proof.
  intros * Low Read X Y.
  set (out := constant_field (at_cell (S p))).
  set (L := building p y M g rs x).
  assert (Copy : assign false N out (V_wide x) = Some L).
  { apply NativeCxxLogic.assign_here. reflexivity. }
  assert (Root : fetch L (at_cell (S p)) = Some (constraint_value rs x)).
  { exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  assert (Dest : fetch L out = Some (V_wide x)).
  { exact (NativeCxxLogic.fetch_member _ _ F_constant _ _ Root eq_refl). }
  assert (Extra : fetch L (at_cell p) = Some (V_wide y)).
  { unfold L,building. rewrite NativeCxxLogic.fetch_there by (change (p <> S p); lia).
    exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  assert (Put : assign false L out (V_wide (NativeCxxInteger.convert (KI 128) (x+y))) =
      Some (building p y M g rs (NativeCxxInteger.convert (KI 128) (x+y)))).
  { apply NativeCxxLogic.assign_here. reflexivity. }
  pose proof (NativeCxxHeapLogic.below_assign _ _ _ _ _ Low Copy) as LowL.
  pose proof (arithmetic_effects false E L (S n) out (constraint_value rs x) x (RVal (V_wide y)) y _
    (NativeCxxLogic.below_later _ _ _ LowL (Nat.le_succ_diag_r _)) Root eq_refl Dest eq_refl Y Put) as Add.
  refine (finish_prefix E _ _ _
    [ChangeCell false out (V_wide x);
     ChangeCell false out (V_wide (NativeCxxInteger.convert (KI 128) (x+y)))]
    (finish_cost n (x+y)) (fits (x+y)) _ eq_refl _).
  { expose_source. eapply (seen_pass_load ask_event write_event); [exact Read|reflexivity|reflexivity|].
    expose_source. eapply (seen_pass_peek ask_event write_event); [exact (NativeCxxLogic.fetch_here _ _ _ [PField F_constant] _)|reflexivity|].
    expose_source. rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind x) X)).
    eapply (seen_pass_write ask_event write_event _ _ _ _ _ _ _ _ _
      [ChangeCell false out (V_wide (NativeCxxInteger.convert (KI 128) (x+y)))]); [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|exact Copy|].
    expose_source. apply (seen_pass_order ask_event write_event). intro digit. cbv beta. binary_arguments.
    expose_source. eapply (seen_pass_load ask_event write_event); [exact Extra|reflexivity|reflexivity|].
    expose_source.
    rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind y) Y)).
    exact (Add _ _). }
  cbn [ends arithmetic]. unfold finish_cost,finish_clock,closing_finish. destruct (fits (x+y)) eqn:Ok.
  - rewrite (NativeCxxInteger.convert_in_kind _ _ Ok).
    assert (Move : NativeUnrMarks.given_here kernel_marks division_scope "constraint" = false)
      by (vm_compute; reflexivity).
    expose_source.
    lazymatch goal with |- direct_recording _ _ (Running ?cmd _ _) _ =>
      lazymatch cmd with context [NativeUnrMarks.given_here _ ?sc _] => change sc with division_scope end
    end.
    rewrite Move. expose_source. eapply (seen_pass_load ask_event write_event); [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
    expose_source. apply (seen_pass_leave ask_event write_event). expose_source. apply (seen_pass_leave ask_event write_event).
    expose_source. step_control. apply (seen_resting ask_event write_event).
  - expose_source. apply pass_acquire. cbn [next].
    unfold diagnostic_clock.
    change "an arithmetic constant overflows the core's integers" with constant_message.
    destruct (serve E (S (S (S n))) 0 [Text (String.length constant_message)]).
    + apply pass_drop. apply pass_drop. unwind_call.
    + expose_source. eapply (passage_join _ [] _ _ _ _
        (NativeUnrTablePathRepeat.report_reply E constant_message _ _ _ _)).
      expose_source. apply pass_leave. expose_source. apply pass_leave.
      expose_source. step_control. apply resting.
Qed.

Lemma end_finish : forall E M n p q g rs x y ret K,
  let N := building p y M g rs 0 in
  NativeCxxLogic.below n N ->
  fetch N (constant_field q) = Some (V_wide x) -> fits_wide x -> fits_wide y ->
  passage E (finish_cost n (x+y)) (Running (finish_ret p q CNext)
    (scale_stack p ret K) (State N n))
    (ends ret K (State M (finish_clock E n (x+y))) (closing_finish E n rs (x+y))).
Proof.
  intros * Low Read X Y.
  pose proof (finish_events E M n p q g rs x y ret K Low Read X Y) as Run.
  destruct (fits (x+y)) eqn:Ok;[|exact Run].
  unfold finish_cost. rewrite Ok. exact (recording_cost _ _ _ _ (recorded_client _ _ _ _ Run)).
Qed.

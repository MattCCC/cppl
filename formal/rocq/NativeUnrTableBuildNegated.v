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
From CppL Require Import NativeUnrTableScaleInvocation.
Import BodySteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation charged := NativeUnrTableStack.charged.
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.given_here.

Definition negated_return r :=
  NativeUnrSource.finish kernel_layout subtract_kind r
    (fun c => then_ (done c) (done CNext)
      (fun u => NativeUnrSource.returned subtract_kind u Return)).
Definition negate_call q := Invoke 454 [RLoc q;RVal (V_wide (-1))] negated_return.

Lemma negate_entry : forall E M n q rhs x ret K,
  fetch M q = Some (enc_expression rhs x) ->
  passage E [] (Running (Invoke 461 [RLoc q] ret) K (State M n))
    (Running (negate_call q) (Caller ret :: K) (State M (S n))).
Proof.
  intros * Get. nested_call. expose_source. eapply pass_peek; [exact Get|reflexivity|].
  expose_source. apply pass_order. intro digit. cbv beta. binary_arguments. expose_source.
  apply resting.
Qed.

Lemma negate_exit : forall E M n rs x r ret K,
  scaled_outcome rs x r ->
  passage E [] (ends negated_return (Caller ret :: K) (State M n) r)
    (ends ret K (State M n) r).
Proof.
  intros * Out. destruct r.
  - destruct Out as [[_ ->]|[->|[_ ->]]]; cbn [ends]; expose_source; step_control; apply resting.
  - cbn [ends]. refine (crossing _ _ (Action Unwind) _ _ [] _ _ (resting _ _));
      [exact I|intros; reflexivity].
Qed.

(* #461 directly returns #454's prvalue. The static helper adds
   one argument-order choice and no copy of the owner's rows. *)
Theorem negated_invoked_rows : forall i u sigma own h K M n q rhs x ret D donor,
  let cmd := Invoke 461 [RLoc q] ret in
  let origin := (sigma,Running cmd K (State M n)) in
  let initial := at_host i sigma own h cmd K in
  fetch M q = Some (enc_expression rhs x) ->
  holds_terms (memory (blocks D)) donor rhs ->
  NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) ->
  fits_wide x -> client_at i initial origin ->
  exists es events final f result full t keys rs,
    let target := (sigma,ends ret K (State M f) result) in
    let finish := response_point (actual i) sigma own final ret K result 0 in
    physical_path initial events finish /\ requests events = requests es /\
    through_call i origin (table_reply i u) es target /\ client_at i finish target /\
    charged (actual i) result (requests es) /\
    natural_table T_terms full (product_slot D) 0 t keys /\
    holds_terms (memory (blocks full)) t rs /\
    scaled_outcome rs (-x) result /\ physical_leave (actual i) full (product_slot D) t rs result /\
    (result = Normal (successful rs (-x)) -> rs = scaled_rows rhs (-1)).
Proof.
  intros * Get Held Bound Fit At.
  assert (Before : through_call i origin (table_reply i u) [] origin)
    by (apply keep_course; [constructor|intros [Bad|Bad]; discriminate]).
  set (F := Caller ret :: K).
  destruct (client_progress i origin [] u sigma own h cmd K M n (fun _ => negate_call q) F
    (State M (S n)) (Normal (RVal VUnit)) [] Before At
    (negate_entry (actual i) M n q rhs x ret K Get))
    as (pre & enter & h' & Free & Empty & Walk & Pre & Next).
  destruct (scaled_invoked_rows i u sigma own h' F M (S n) q rhs x (RVal (V_wide (-1)))
    (KI 128) (-1) negated_return D donor Get eq_refl Held Bound Fit ltac:(unfold fits_wide; lia) Next)
    as (steps & events & middle & f & result & full & t & keys & rs & Path & Same &
        Through & Back & Charge & Table & Rows & Answer & End & Exact).
  replace (x * -1)%Z with (-x)%Z in Answer,Exact by lia.
  destruct (response_progress i (sigma,Running (negate_call q) F (State M (S n))) steps u
    sigma own middle negated_return F M f result ret K (State M f) result [] Through Back
    (negate_exit _ _ _ _ _ _ _ _ Answer))
    as (tail & leaving & final & No & Cost & Exit & Done & Seen).
  exists (pre ++ (steps ++ tail)),(enter ++ (events ++ leaving)),final,f,result,full,t,keys,rs.
  split; [exact (physical_join _ _ _ _ _ (physical_client _ _ _ Walk)
    (physical_join _ _ _ _ _ Path (physical_client _ _ _ Exit)))|].
  split; [apply charges_app; [now rewrite Free|apply charges_app; [exact Same|now rewrite No]]|].
  split.
  { apply keep_course; [eapply course_app; [exact (proj1 Pre)|exact (proj1 Done)]|
      intros [Bad|Bad]; destruct result; discriminate]. }
  split; [exact Seen|]. split.
  - apply paid_tail. unfold requests in *. now rewrite flat_map_app,No,app_nil_r.
  - exact (conj Table (conj Rows (conj Answer (conj End Exact)))).
Qed.

Theorem negated_invoked : forall i u sigma own h K M n q rhs x ret D donor,
  let cmd := Invoke 461 [RLoc q] ret in
  let origin := (sigma,Running cmd K (State M n)) in
  let initial := at_host i sigma own h cmd K in
  fetch M q = Some (enc_expression rhs x) ->
  holds_terms (memory (blocks D)) donor rhs ->
  NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) ->
  fits_wide x -> client_at i initial origin ->
  exists es events final f result full t keys rs,
    let target := (sigma,ends ret K (State M f) result) in
    let finish := response_point (actual i) sigma own final ret K result 0 in
    physical_path initial events finish /\ requests events = requests es /\
    through_call i origin (table_reply i u) es target /\ client_at i finish target /\
    charged (actual i) result (requests es) /\
    natural_table T_terms full (product_slot D) 0 t keys /\
    holds_terms (memory (blocks full)) t rs /\
    scaled_outcome rs (-x) result /\ physical_leave (actual i) full (product_slot D) t rs result.
Proof.
  intros * Get Held Bound Fit At.
  destruct (negated_invoked_rows i u sigma own h K M n q rhs x ret D donor Get Held Bound Fit At)
    as (es & events & final & f & result & full & t & keys & rs & Path & Same &
        Through & Back & Charge & Table & Rows & Answer & End & _).
  exists es,events,final,f,result,full,t,keys,rs.
  exact (conj Path (conj Same (conj Through (conj Back
    (conj Charge (conj Table (conj Rows (conj Answer End)))))))).
Qed.

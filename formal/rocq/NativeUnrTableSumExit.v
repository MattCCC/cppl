(* Return from the captured last test in Checker::contradiction.
   The table owns its header and nodes until the common cleanup on
   success, refusal, or allocation failure. *)
From Stdlib Require Import Sorting.Sorted List String Bool ZArith Arith Lia DecimalString Sorting.Permutation.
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
  NativeUnrTableSubtractBridge NativeUnrTableClientPath NativeUnrTableRegistrationConstrain.
From CppL Require Import NativeUnrTableSubtractReference NativeUnrTableSubtractDispatch NativeUnrTableRangeSteps NativeUnrTableSubtractResult
  NativeUnrTableSubtractLoop NativeUnrTableCoefficients NativeUnrTableCombination NativeUnrTableZeroScan NativeUnrTableNonzero
  NativeUnrTableSubtractRelease NativeUnrTableSubtractCopy NativeUnrTableScaleText.
From CppL Require Import NativeKernelCertificate NativeArithmeticCertificate Certificate.
From CppL Require Import NativeUnrTableResident.
From CppL Require NativeUnrTableFinishInvocation.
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

Local Opaque NativeCxxInteger.convert NativeUnrMarks.table_here NativeUnrMarks.table_entry.

Definition constant_test := Eval vm_compute in
  match kernel_function 317 with
  | Some f => match fn_body f with
    | Some (SBlock (SSeq _ (SSeq _ (SSeq _ (SSeq _ (SSeq _ rest)))))) => rest
    | _ => SSkip end
  | _ => SSkip end.
Definition sum_heap M (a g : nat) rs c :=
  (S a,Cell 0 (V_wide c)) :: (a,table_cell g rs) :: M.
Definition sum_constants a ty sum this :=
  scan_env (LObj (RInt (KI 128)) (at_cell (S a))) ty a sum this.
Definition test_constant env :=
  combine_run sum_kind None env constant_test (fun _ => done CNext).
Definition leave_sum (ctl : control) := Leave (Leave
  (then_ (done ctl) (done CNext) (fun u => NativeUnrSource.returned sum_kind u Return))).
Definition scan_ret a ty sum this ctl :=
  match ctl with
  | CNext => test_constant (sum_constants a ty sum this)
  | _ => done ctl
  end leave_sum.
Definition not_positive := "the combination sums to a constant that is not positive, which is no contradiction".
Definition final_request := [Text (String.length not_positive)].
Definition final_answer E n c : ending rv :=
  if Z.leb c 0 then
    match serve E n 0 final_request with
    | Some e => Thrown e
    | None => Normal (RVal (VExp RUnit RStr false (VStr not_positive)))
    end
  else Normal (RVal (VExp RUnit RStr true VUnit)).
Definition constant_cost (n : nat) c :=
  if Z.leb c 0 then [(n,0,final_request)] else [].
Definition constant_clock (n : nat) c := if Z.leb c 0 then S n else n.

Local Ltac leave_caller :=
  refine (crossing _ _ (Action Unwind) _ _ [] _ _ (resting _ _)); [exact I|intros; reflexivity].
Local Ltac return_sum :=
  expose_source; apply pass_leave; expose_source; apply pass_leave;
  expose_source; step_control; apply resting.

Lemma constant_test_runs : forall E M n a g rs c ty sum this ret K,
  NativeKernelObjects.fits_wide c ->
  passage E (constant_cost n c)
    (Running (scan_ret a ty sum this CNext) (scale_stack a ret K) (State (sum_heap M a g rs c) n))
    (ends ret K (State M (constant_clock n c)) (final_answer E n c)).
Proof.
  intros * Fit. expose_source.
  eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
  expose_source. change (Z.max 128 32) with 128%Z.
  rewrite (NativeCxxInteger.convert_in_kind (KI 128) 0 eq_refl),
          (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind c) Fit)).
  unfold constant_cost,constant_clock,final_answer. destruct (Z.leb c 0).
  - expose_source. apply pass_acquire. cbn [next].
    change "the combination sums to a constant that is not positive, which is no contradiction" with not_positive.
    unfold final_request. destruct (serve E n 0 [Text (String.length not_positive)]).
    + apply pass_drop. apply pass_drop. leave_caller.
    + return_sum.
  - return_sum.
Qed.

Definition sum_outcome ok (r : ending rv) :=
  match r with
  | Normal v =>
      (ok = true /\ v = RVal (VExp RUnit RStr true VUnit)) \/
      (ok = false /\ exists msg, v = RVal (VExp RUnit RStr false (VStr msg)))
  | Thrown _ => True
  end.

Definition table_gone E full cq t (r : ending rv) :=
  match r with
  | Normal (RVal v) => released E full cq t (Normal (HVal v))
  | Thrown e => released E full cq t (Thrown e)
  | _ => False
  end.

Lemma destroy_sum : forall E full cq t keys rs ok r,
  natural_table T_terms full cq 0 t keys -> rows t = enc_terms rs -> rows_fit rs ->
  sum_outcome ok r -> table_gone E full cq t r.
Proof.
  intros * Table Rows Fit.
  pose proof (held_table _ _ _ _ _ _ Table Rows Fit) as Held.
  destruct r as [v|e].
  - intros [[_ ->]|[_ [msg ->]]]; exact (release_result E _ _ _ _ _ (Normal (HVal _)) Table Held).
  - intros _. exact (release_result E _ _ _ _ _ (Thrown e) Table Held).
Qed.

Definition test_passed (zero : bool) (r : ending control) :=
  if zero then r = Normal CNext
  else (exists msg, r = Normal (CReturn (RVal (VExp RUnit RStr false (VStr msg))))) \/
       (exists err, r = Thrown err).

Lemma leave_after_scan : forall i u sigma own h M a g rs n c ty sum this ret K origin es zero r,
  let N := sum_heap M a g rs c in let F := scale_stack a ret K in
  let before := step_client i sigma own h (scan_ret a ty sum this) F r in
  let src := (sigma,step_finish (scan_ret a ty sum this) F (State N n) r) in
  NativeKernelObjects.fits_wide c -> test_passed zero r ->
  NativeUnrTableStack.charged (actual i) r (requests es) ->
  through_call i origin (table_reply i u) es src -> client_at i before src ->
  exists more events final f out,
    let target := (sigma,ends ret K (State M f) out) in
    let ready := response_point (actual i) sigma own final ret K out 0 in
    sum_outcome (zero && negb (Z.leb c 0)) out /\
    NativeUnrTableStack.charged (actual i) out (requests (es ++ more)) /\
    requests more = requests events /\
    walk NativeUnrBufferEndpoint.point event non_table_step before events ready /\
    through_call i origin (table_reply i u) (es ++ more) target /\ client_at i ready target.
Proof.
  intros * Fit Step Cost Trace At. unfold test_passed in Step.
  destruct zero.
  - subst r.
    destruct (client_progress i origin es u sigma own h (scan_ret a ty sum this CNext) F N n ret K
      (State M (constant_clock n c)) (final_answer (actual i) n c) (constant_cost n c) Trace At
      (constant_test_runs _ _ _ _ _ _ _ _ _ _ _ _ Fit))
      as (more & events & final & Paid & Bill & Walk & Through & Back).
    exists more,events,final,(constant_clock n c),(final_answer (actual i) n c).
    split.
    { unfold final_answer. destruct (Z.leb c 0).
      - destruct (serve _ _ _ _); [exact I|right; split; [reflexivity|eexists; reflexivity]].
      - left. split; reflexivity. }
    split; [|exact (conj (eq_trans Paid (eq_sym Bill)) (conj Walk (conj Through Back)))].
    apply paid_tail. rewrite Paid. unfold final_answer,constant_cost.
    destruct (Z.leb c 0); [|intros e Eq; discriminate].
    destruct (serve _ _ _ _) as [err|] eqn:Serve; [|intros e Eq; discriminate].
    intros e Eq _. injection Eq as <-. exists n,0,final_request. split; [left; reflexivity|exact Serve].
  - destruct Step as [[msg ->]|[err ->]].
    + set (v := RVal (VExp RUnit RStr false (VStr msg))).
      assert (Exit : passage (actual i) [] (snd src) (ends ret K (State M n) (Normal v)))
        by (cbn [snd src step_finish]; return_sum).
      destruct (client_progress i origin es u sigma own h (scan_ret a ty sum this (CReturn v)) F N n
        ret K (State M n) (Normal v) [] Trace At Exit)
        as (more & events & final & Paid & Bill & Walk & Through & Back).
      exists more,events,final,n,(Normal v).
      split; [right; split; [reflexivity|exists msg; reflexivity]|].
      split; [intros ? Eq; discriminate|].
      exact (conj (eq_trans Paid (eq_sym Bill)) (conj Walk (conj Through Back))).
    + assert (Exit : passage (actual i) [] (snd src) (ends ret K (State M n) (Thrown err)))
        by (cbn [snd src step_finish]; apply pass_drop; apply pass_drop; leave_caller).
      destruct (response_progress i origin es u sigma own h ret F N n (Thrown err) ret K
        (State M n) (Thrown err) [] Trace At Exit)
        as (more & events & final & Paid & Bill & Walk & Through & Back).
      exists more,events,final,n,(Thrown err). split; [exact I|].
      split; [|exact (conj (eq_trans Paid (eq_sym Bill)) (conj Walk (conj Through Back)))].
      unfold requests. rewrite flat_map_app. change (NativeUnrTableStack.charged (actual i) (Thrown (A:=rv) err) (requests es ++ requests more)).
      rewrite Paid,app_nil_r. intros e Eq Storage. injection Eq as <-. exact (Cost err eq_refl Storage).
Qed.

Definition scan_start a ty sum this :=
  combine_run sum_kind None (sum_constants a ty sum this) final_scan test_constant leave_sum.

Local Abbreviation after_reads := NativeUnrTableFinishInvocation.after_reads.

Theorem finish_sum : forall i sigma own h M a g rs n c ty sum this ret K full cq t keys acc,
  let N := sum_heap M a g rs c in let F := scale_stack a ret K in
  let cmd := scan_start a ty sum this in
  let initial := at_host i sigma own h cmd F in
  let origin := (sigma,Running cmd F (State N n)) in
  natural_table T_terms full cq 0 t keys -> rows t = enc_terms rs -> rows_fit rs ->
  tabulates rs acc -> NativeKernelObjects.fits_wide c ->
  client_at i initial origin ->
  exists events es final f out last,
    let target := (sigma,ends ret K (State M f) out) in
    let ready := response_point (actual i) sigma own final ret K out 0 in
    sum_outcome (all_zero acc && negb (Z.leb c 0)) out /\
    table_gone (actual i) full cq t out /\
    next (blocks full) <= last /\ natural_table T_terms (after_reads full last) cq 0 t keys /\
    table_gone (actual i) (after_reads full last) cq t out /\
    scan_path (at_cell a) (rows t) initial ready /\
    read_steps
      (AtClient (stored_at (at_cell a) cq full) initial) events
      (AtClient (stored_at (at_cell a) cq (after_reads full last)) ready) /\
    NativeUnrTableStack.charged (actual i) out (requests es) /\
    physical_path initial events ready /\ requests events = requests es /\
    through_call i origin (table_reply i (turn (actual i))) es target /\
    client_at i ready target.
Proof.
  intros * Table Rows Fit Tab C At.
  pose proof Table as (_ & _ & Cells & _ & Low).
  assert (Map : map_at T_terms (enc_terms rs) g (State N n) (at_cell a)).
  { exists (coefficient_table rs). split.
    - cbn [N sum_heap lookup at_cell root memory].
      rewrite (proj2 (Nat.eqb_neq a (S a)) (Nat.neq_succ_diag_r a)),Nat.eqb_refl. reflexivity.
    - split; [left|]; reflexivity. }
  destruct (scan_checked i sigma own h F N n (memory (blocks full)) (next (blocks full))
    (autos full) (operation full) (asked full) cq 0 t rs g a (LObj (RInt (KI 128)) (at_cell (S a))) ty sum this test_constant
    leave_sum acc Cells Low Rows Fit Tab Map At)
    as (front & pre & mid & d & r & Result & Cost & Walk & Route & Free & Trace & Here).
  assert (Test : test_passed (all_zero acc) r).
  { unfold test_passed. destruct (all_zero acc); [exact (proj1 Result)|].
    destruct Result as (idx & v & x & _ & _ & _ & Answer).
    destruct r as [ctl|err].
    - left. rewrite Answer. eexists. reflexivity.
    - right. exists err. reflexivity. }
  destruct (leave_after_scan i (turn (actual i)) sigma own mid M a g rs d c ty sum this ret K
    origin pre _ r C Test Cost Trace Here)
    as (more & events & final & f & out & Answer & Charge & Same & Rest & All & Back).
  destruct Walk as (last & Later & Scan).
  assert (Kept : natural_table T_terms (after_reads full last) cq 0 t keys).
  { destruct Table as (Order & Key & Input & Indexed & Bound).
    exact (conj Order (conj Key (conj Input (conj Indexed
      (NativeCxxLogic.below_later _ _ _ Bound Later))))). }
  pose proof (read_append _ _ _ _ _ Scan (read_client _ _ _ _ Rest)) as Whole.
  exists (front ++ events),(pre ++ more),final,f,out,last.
  split;[exact Answer|]. split;[exact (destroy_sum _ _ _ _ _ _ _ _ Table Rows Fit Answer)|].
  split;[exact Later|]. split;[exact Kept|].
  split;[exact (destroy_sum _ _ _ _ _ _ _ _ Kept Rows Fit Answer)|].
  split;[rewrite Rows;exact (ScanJoin _ _ _ _ _ Route (ScanClient _ _ _ _ _ Rest))|].
  split;[|split;[exact Charge|]].
  - unfold stored_at. destruct full as [? ? [] ? ?]. exact Whole.
  - split;[exact (resident_path _ _ _ _ _ (proj1 Whole))|].
    exact (conj (charges_app _ _ _ _ Free (eq_sym Same)) (conj All Back)).
Qed.

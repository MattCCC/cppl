(* One loop body of Checker::contradiction. The guard determines whether
   the source can reach the table for this position. *)
From Stdlib Require Import Sorting.Sorted List String Bool ZArith Arith Lia Sorting.Permutation.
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
  NativeUnrTableSubtractLoop NativeUnrTableCoefficients NativeUnrTableCombination NativeUnrTableAccumulate NativeUnrTableConstant NativeUnrTableSumExit
  NativeUnrTableCombineRows NativeUnrTableIndexGuard.
From CppL Require NativeKernelContradiction.
From CppL Require Import NativeKernelCertificate NativeArithmeticCertificate Certificate.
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

Local Abbreviation F_active_ := ltac:(kernel_symbol "active_") (only parsing).

Definition read_active pc := NativeCxxValue.member pc F_active_.
Definition act_vector act := VVec (RClass C_LinearConstraint) (map enc_constraint act).
Definition after_guard := Eval vm_compute in match after_bind with
  SSeq _ rest => rest | _ => SSkip end.
Definition bad_position := Eval vm_compute in match after_bind with
  SSeq (SIf _ _ _ a _) _ => a | _ => SSkip end.
Definition guarded_next env ret ctl :=
  match ctl with
  | CNext => combine_run sum_kind None env after_guard (fun _ => done CNext)
  | _ => done ctl
  end (after_index ret).
Definition test_result env ret r :=
  NativeUnrSource.truth (casts kernel_tables) r (fun x =>
    (if x then combine_run sum_kind None env bad_position (fun _ => done CNext)
     else combine_run sum_kind None env SSkip (fun _ => done CNext))
    (guarded_next env ret)).

Lemma test_command : forall env d ret,
  check_position env d ret =
  index_eval (guarded_env env d) guard_text (test_result (guarded_env env d) ret).
Proof. reflexivity. Qed.

Definition enter_constraint a ty pc q d cl p ret :=
  combine_row (iteration_scope (LRef RAny (variable_field d)) (index_local a) ty a
    (sum_local q) (checker pc) (RClass C_LinearConstraint) (selected_row pc cl p)
    (coefficient_field d)) (after_index ret).

Local Opaque NativeUnrMarks.table_here NativeUnrMarks.table_entry index_value.
Lemma selected_constraint : forall N act pc cl p row,
  fetch N (read_active pc) = Some (act_vector act) ->
  lookup (root pc) N = Some cl -> nth_error act p = Some row ->
  fetch N (selected_row pc cl p) = Some (enc_constraint row).
Proof.
  intros * Active Here At. unfold selected_row,indexed_place.
  eapply NativeCxxLogic.fetch_extend; [exact Here|exact Active|].
  cbn [step_get act_vector]. rewrite nth_error_map,At. reflexivity.
Qed.
Lemma accept_position : forall E N n K a ty pc q d act p row cl ret,
  let env := guarded_env (index_scope a ty q pc) d in
  fetch N (variable_field d) = Some (V_index p) ->
  fetch N (read_active pc) = Some (act_vector act) ->
  lookup (root pc) N = Some cl -> current (read_active pc) cl = true ->
  nth_error act p = Some row ->
  passage E [] (Running (test_result env ret (RVal (VBool false))) K (State N n))
    (Running (enter_constraint a ty pc q d cl p ret) K (State N n)).
Proof.
  intros * Pos Active Here Now At.
  assert (Field : NativeCxxValue.path (read_active pc) <> []).
  { unfold read_active. cbn [NativeCxxValue.member NativeCxxValue.path].
    destruct (NativeCxxValue.path pc); discriminate. }
  expose_source. rewrite active_unmarked. expose_source.
  eapply pass_inside_load; [exact Active|reflexivity|exact Field|].
  expose_source. eapply pass_load; [exact Pos|reflexivity|reflexivity|].
  expose_source. rewrite NativeKernelContradiction.index_value_unsigned by lia.
  rewrite Nat2Z.id. expose_source.
  eapply pass_inside_load; [exact Active|reflexivity|exact Field|].
  assert (Range : (p <? List.length act) = true)
    by (apply Nat.ltb_lt, nth_error_Some; rewrite At; discriminate).
  cbn [act_vector]. rewrite length_map,Range.
  expose_source. eapply pass_part; [exact Here|exact Now|].
  expose_source.
  eapply pass_peek; [exact (selected_constraint N act pc cl p row Active Here At)|reflexivity|].
  apply resting.
Qed.

Definition invalid_names :=
  "a contradiction names standing constraints in increasing order, each once, each with a positive multiplier".
Definition invalid_need := [Text (String.length invalid_names)].
Definition invalid_end E n : ending control :=
  match serve E n 0 invalid_need with
  | Some e => Thrown e
  | None => Normal (CReturn (RVal (VExp RUnit RStr false (VStr invalid_names))))
  end.

Lemma reject_position : forall E N n K a ty q pc d ret,
  let env := guarded_env (index_scope a ty q pc) d in
  passage E [(n,0,invalid_need)] (Running (test_result env ret (RVal (VBool true))) K (State N n))
    (step_finish ret K (State N (S n)) (invalid_end E n)).
Proof.
  intros. expose_source. apply pass_acquire. cbn [next].
  change "a contradiction names standing constraints in increasing order, each once, each with a positive multiplier"
    with invalid_names. unfold invalid_end,invalid_need.
  destruct (serve E n 0 [Text (String.length invalid_names)]); apply resting.
Qed.

Definition more_control env ctl :=
  match ctl with
  | CBreak => Turn (Some CNext)
  | CReturn r => Turn (Some (CReturn r))
  | CNext | CContinue => index_eval env index_step (fun _ => Turn None)
  end.
Definition turn_index env (go : bool) :=
  if go then body_command env (more_control env) else Turn (Some CNext).
Definition outer_turn env := test_index env (turn_index env).
Definition problem msg := CReturn (RVal (VExp RUnit RStr false (VStr msg))).

Theorem guard_row : forall E N n K a ty pc q act ms j p y,
  let env := index_scope a ty q pc in
  let ret := more_control env in
  let first := Running (outer_turn env) K (State N n) in
  fetch N (index_cell a) = Some (index_object j) ->
  fetch N (vector_at q) = Some (row_vector ms) ->
  fetch N (read_active pc) = Some (act_vector act) ->
  nth_error ms j = Some (p,y) -> fitting_positions ms ->
  fits_size (List.length ms) -> fits_size (List.length act) ->
  exists f,
    (passage E [(f,0,invalid_need)] first
      (step_finish ret K (State N (S f)) (invalid_end E f))) \/
    (exists d cl row,
      ordered_here act ms j p y /\ nth_error act p = Some row /\
      root d = root q /\ root (selected_row pc cl p) = root pc /\
      fetch N (coefficient_field d) = Some (V_wide y) /\
      fetch N (selected_row pc cl p) = Some (enc_constraint row) /\
      passage E [] first (Running (enter_constraint a ty pc q d cl p ret) K (State N f))).
Proof.
  intros * Ix Ms Act Item All Size L.
  assert (Range : j < List.length ms) by (apply nth_error_Some; rewrite Item; discriminate).
  assert (J : fits_size j) by (unfold fits_size in *; lia).
  assert (View : forall r v, fetch N r = Some v ->
    exists cl, lookup (root r) N = Some cl /\ current r cl = true).
  { intros r v. unfold fetch. destruct (lookup _ _) as [cl|]; [|discriminate].
    destruct (current r cl) eqn:Cur; [intros; exists cl; split; [reflexivity|exact Cur]|discriminate]. }
  destruct (View _ _ Ms) as (cell & Mult & Now).
  destruct (View _ _ Act) as (cl & Active & On).
  set (d := selected_multiplier q cell j).
  pose proof (read_multiplier N ms q j p y cell Ms Mult Item) as Get.
  assert (Pos : fetch N (variable_field d) = Some (V_index p))
    by exact (NativeCxxLogic.fetch_member _ _ F_first _ _ Get eq_refl).
  assert (Mul : fetch N (coefficient_field d) = Some (V_wide y))
    by exact (NativeCxxLogic.fetch_member _ _ F_second _ _ Get eq_refl).
  pose proof (more_indices E N n K a ty q pc ms j (turn_index env) Ix Ms J Size) as Test.
  rewrite (proj2 (Nat.ltb_lt _ _) Range) in Test.
  pose proof (take_multiplier E N (S n) K a ty pc q ms j p y cell ret Ix Ms Mult Now Item) as Bind.
  rewrite test_command in Bind.
  destruct (check_indices E N (S n) K a ty pc q d act ms j p y cell
    (test_result (guarded_env env d) ret) Ix Ms Mult Now Item Pos Mul Act All J L)
    as (f & bad & Tests & Ok).
  pose proof (passage_join _ _ _ _ _ _ Test (passage_join _ _ _ _ _ _ Bind Tests)) as Start.
  exists f. destruct bad.
  - left. exact (passage_join _ _ _ _ _ _ Start (reject_position E N f K a ty q pc d ret)).
  - specialize (Ok eq_refl). right.
    pose proof (proj1 Ok) as Found. apply nth_error_Some in Found.
    destruct (nth_error act p) as [row|] eqn:At; [|contradiction].
    exists d,cl,row. split; [exact Ok|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact Mul|]. split; [exact (selected_constraint N act pc cl p row Act Active At)|].
    exact (passage_join _ _ _ _ _ _ Start (accept_position E N f K a ty pc q d act p row cl ret Pos Act Active On At)).
Qed.

Definition prefix_checked act ms j rs c :=
  combined act ms j rs c /\ increasing (map fst (firstn j ms)) = true.

Theorem checked_iteration : forall i u sigma own h K M a g rs c j n ty pc q
    full cq t keys act ms p y,
  let N := indexed_sum M a g rs c j in
  let env := index_scope a ty q pc in let ret := more_control env in
  let cmd := outer_turn env in
  let initial := at_host i sigma own h cmd K in
  let origin := (sigma,Running cmd K (State N n)) in
  natural_table T_terms full cq 0 t keys -> rows t = enc_terms rs -> rows_fit rs ->
  prefix_checked act ms j rs c -> nth_error ms j = Some (p,y) ->
  root q <> a -> root pc <> a ->
  fetch N (vector_at q) = Some (row_vector ms) ->
  fetch N (read_active pc) = Some (act_vector act) ->
  fitting_positions ms -> fits_size (List.length ms) -> fits_size (List.length act) ->
  every constraint_fits act -> client_at i initial origin ->
  exists es events h' f saved tree ks gen ys v r,
    let target := (sigma,step_finish ret K (State (indexed_sum M a gen ys v j) f) r) in
    natural_table T_terms saved cq 0 tree ks /\ rows tree = enc_terms ys /\ rows_fit ys /\
    (match r with Normal CNext => prefix_checked act ms (S j) ys v
                | Normal ctl => exists msg, ctl = problem msg | Thrown _ => True end) /\
    NativeUnrTableStack.charged (actual i) r (requests es) /\
    coefficient_course a cq full initial events saved (step_client i sigma own h' ret K r) /\ requests events = requests es /\
    through_call i origin (table_reply i u) es target /\ client_at i (step_client i sigma own h' ret K r) target.
Proof.
  intros * Table Rows Fit [(acc & Prev & Tab & Wide) Inc] Item Away Other Ms Act All Size L Inputs Here.
  assert (Ix : fetch N (index_cell a) = Some (index_object j))
    by exact (NativeCxxLogic.fetch_here _ _ _ [] _).
  assert (Nil : through_call i origin (table_reply i u) [] origin)
    by (apply keep_course; [constructor|intros [Bad|Bad]; discriminate]).
  destruct (guard_row (actual i) N n K a ty pc q act ms j p y Ix Ms Act Item All Size L)
    as (f & [Failed|(d & cl & row & (_ & Pos & Order) & At & D & Pc & Mul & Read & Passed)]).
  - set (r := invalid_end (actual i) f).
    assert (Pass : passage (actual i) [(f,0,invalid_need)] (snd origin)
      (ends (sum_resumed ret r) K (State N (S f)) (sum_reply r))).
    { fold r in Failed.
      destruct r; exact Failed. }
    destruct (client_progress i origin [] u sigma own h cmd K N n (sum_resumed ret r) K
      (State N (S f)) (sum_reply r) _ Nil Here Pass)
      as (es & events & last & Paid & Charged & Steps & Together & End).
    exists es,events,last,(S f),full,t,keys,g,rs,c,r.
    split; [exact Table|]. split; [exact Rows|]. split; [exact Fit|]. split.
    { unfold r,invalid_end. destruct (serve _ _ _ _); [exact I|exists invalid_names; reflexivity]. }
    split.
    { rewrite Paid. unfold r,invalid_end. destruct (serve _ _ _ _) as [err|] eqn:Denied.
      - intros e Eq _. injection Eq as <-. do 3 eexists. split; [left; reflexivity|exact Denied].
      - intros e Bad. discriminate. }
    split; [destruct r; exact (coefficient_local a cq full _ _ _ Steps)|].
    split; [now rewrite Paid|destruct r; exact (conj Together End)].
  - set (k := enter_constraint a ty pc q d cl p ret).
    destruct (client_progress i origin [] u sigma own h cmd K N n (fun _ => k) K
      (State N f) (Normal (RVal VUnit)) [] Nil Here Passed)
      as (pre & path & mid & Paid & Charged & Steps & Together & Back).
    assert (Dm : root (coefficient_field d) <> a) by (change (root d <> a); now rewrite D).
    destruct (checked_row i u sigma own mid K M a g rs c j f (LRef RAny (variable_field d))
      (index_local a) ty (sum_local q) (checker pc) (RClass C_LinearConstraint) (selected_row pc cl p)
      (coefficient_field d) (after_index ret) full cq t keys act ms p y row acc Table Rows Fit Tab Prev
      Item Pos At Dm (fun E => Other (eq_trans (eq_sym Pc) E)) Mul
      (proj2 (NativeKernelObjects.every_nth _ _ _ _ _ All Item)) Read
      (NativeKernelObjects.every_nth _ _ _ _ _ Inputs At) Back)
      as (es & events & last & b & saved & tree & ks & gen & ys & v & r &
        New & Enc & Good & Result & Cost & Walk & Bill & Through & End).
    exists (pre ++ es),(path ++ events),last,b,saved,tree,ks,gen,ys,v,r.
    split; [exact New|]. split; [exact Enc|]. split; [exact Good|]. split.
    { destruct r as [[| | |z]|e]; try discriminate.
      - exact (conj Result (increasing_firstn ms j p y Item Inc Order)).
      - exists NativeUnrTableCoefficients.overflow. exact Result.
      - exact I. }
    split; [apply paid_tail; exact Cost|].
    pose proof (coefficient_append _ _ _ _ _ _ _ _ _ _ (coefficient_local _ _ _ _ _ _ Steps) Walk) as AllSteps.
    assert (Time : requests path = requests pre) by now rewrite Paid.
    split; [destruct r as [[| | |z]|e]; exact AllSteps|].
    split; [exact (charges_app _ _ _ _ Time Bill)|].
    destruct r as [[| | |z]|e]; split; try exact End.
    all: apply keep_course; [eapply course_app; [exact (proj1 Together)|exact (proj1 Through)]
        |intros [Bad|Bad]; discriminate].
Qed.

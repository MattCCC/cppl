(* The first nonzero coefficient stops the iterator at the failing
   row, including when construction of the diagnostic itself raises. *)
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
  NativeUnrTableSubtractLoop NativeUnrTableCoefficients NativeUnrTableCombination NativeUnrTableZeroScan.
From CppL Require Import NativeKernelCertificate NativeArithmeticCertificate Certificate.
From CppL Require Import NativeUnrTableResident.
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
Local Abbreviation run_entry := NativeUnrRun.kernel_enter.
Local Abbreviation run_open := NativeUnrRun.kernel_open.

Definition diagnostic_trace E M K (ret : control -> command) out x :=
  exists es f r,
    (match r with Normal c => c = out | Thrown _ => True end) /\
    NativeUnrTableStack.charged E r (requests es) /\
    client_trace E x es (step_finish ret K (State M f) r).

Lemma diagnostic_step : forall E M K ret out x e y,
  client_command x -> (forall pick, step E run_entry run_open pick x = Some (e,y)) ->
  diagnostic_trace E M K ret out y -> diagnostic_trace E M K ret out x.
Proof.
  intros * Ordinary Step (es & f & r & Result & Cost & Run).
  exists (e :: es),f,r. split; [exact Result|]. split.
  - exact (paid_tail _ _ _ [e] es Cost).
  - econstructor; [exact Ordinary|exact Step|exact Run].
Qed.

Lemma diagnostic_choose : forall E M K ret out n k,
  diagnostic_trace E M K ret out (Running (k (turn E n)) K (State M (S n))) ->
  diagnostic_trace E M K ret out (Running (Choose k) K (State M n)).
Proof.
  intros * Tail. refine (diagnostic_step _ _ _ _ _ _ Tick _ _ _ Tail);
    [split; [reflexivity|intros; exact (conj I eq_refl)]|intros; reflexivity].
Qed.

Lemma diagnostic_pay : forall E M K ret out n ds k,
  (serve E n 0 ds = None ->
    diagnostic_trace E M K ret out (Running k K (State M (S n)))) ->
  diagnostic_trace E M K ret out (Running (Acquire ds k) K (State M n)).
Proof.
  intros * Tail. destruct (serve E n 0 ds) as [ex|] eqn:Serve.
  - exists [RequestAt n 0 ds],(S n),(Thrown ex). split; [exact I|]. split.
    + intros e Eq _. injection Eq as <-. exists n,0,ds. split; [left; reflexivity|exact Serve].
    + refine (More _ _ _ _ _ _ _ _ (Hold _ _)).
      * split; [reflexivity|intros; exact (conj I eq_refl)].
      * intros. cbn [step NativeUnrMachine.perform next]. rewrite Serve. reflexivity.
  - refine (diagnostic_step _ _ _ _ _ _ (RequestAt n 0 ds) _ _ _ (Tail eq_refl)).
    + split; [reflexivity|intros; exact (conj I eq_refl)].
    + intros. cbn [step NativeUnrMachine.perform next]. rewrite Serve. reflexivity.
Qed.

Lemma diagnostic_read : forall E M K ret out n p v k,
  fetch M p = Some v -> NativeCxxLogic.proper v = true -> nonvector v = true ->
  diagnostic_trace E M K ret out (Running (k v) K (State M n)) ->
  diagnostic_trace E M K ret out (Running (Load p k) K (State M n)).
Proof.
  intros * Read Live Plain Tail. refine (diagnostic_step _ _ _ _ _ _ (Action Access) _ _ _ Tail).
  - split; [reflexivity|intros own Mark]. split; [exact I|].
    eapply reads_value; [exact Mark|exact Read|]. intros c xs ->. discriminate.
  - intros. cbn [step NativeUnrMachine.perform memory]. rewrite Read.
    destruct v; reflexivity || discriminate Live.
Qed.

Lemma diagnostic_mark : forall E M K ret out n k,
  diagnostic_trace E M K ret out (Running (k M) K (State M n)) ->
  diagnostic_trace E M K ret out (Running (Remember k) K (State M n)).
Proof.
  intros * Tail. refine (diagnostic_step _ _ _ _ _ _ (Action Access) _ _ _ Tail);
    [split; [reflexivity|intros; exact (conj I eq_refl)]|intros; reflexivity].
Qed.

Lemma diagnostic_check : forall E M K ret out n k,
  diagnostic_trace E M K ret out (Running k K (State M n)) ->
  diagnostic_trace E M K ret out (Running (Unchanged M k) K (State M n)).
Proof.
  intros * Tail. refine (diagnostic_step _ _ _ _ _ _ (Action Access) _ _ _ Tail).
  - split; [reflexivity|intros; exact (conj I eq_refl)].
  - intros. cbn [step NativeUnrMachine.perform memory].
    rewrite (proj2 (NativeCxxOperands.heap_same_iff M M) eq_refl). reflexivity.
Qed.

Lemma diagnostic_done : forall E M K ret out n,
  diagnostic_trace E M K ret out (Running (ret out) K (State M n)).
Proof.
  intros. exists [],n,(Normal out). split; [reflexivity|].
  split; [intros ? Eq; discriminate|constructor].
Qed.

Definition left_text := "the combination leaves variable ".
Definition right_text := " standing".
Definition remaining_variable (v : nat) :=
  let repr := NilZero.string_of_int (Z.to_int (Z.of_nat v)) in
  CReturn (RVal (VExp RUnit RStr false (VStr (((left_text ++ repr) ++ right_text)%string)))).

Ltac head_message :=
  lazymatch goal with |- diagnostic_trace ?E ?M ?K ?ret ?out (Running ?cmd ?K ?s) =>
    let hd := eval hnf in cmd in change (diagnostic_trace E M K ret out (Running hd K s))
  end.

Ltac diagnostic_order :=
  apply diagnostic_choose; cbv beta;
  lazymatch goal with |- diagnostic_trace _ _ _ _ _ (Running (in_any_order ?j ?us ?fn ?k) _ _) =>
    let head := eval hnf in us in
    let args := lazymatch head with ?x :: ?tail =>
       let rest := eval hnf in tail in
       lazymatch rest with ?y :: ?endargs => constr:([x;y]) end end in
    change us with args;
    let Order := fresh "Order" in
    assert (Order : j mod 2 = 0 \/ j mod 2 = 1)
      by (pose proof (Nat.mod_upper_bound j 2 ltac:(discriminate)); lia);
    unfold in_any_order at 1;
    cbn [map List.length NativeCxxOperands.indexed NativeCxxOperands.ordered];
    destruct Order as [-> | ->]; cbn [NativeCxxOperands.taken_out]
  end.

Ltac advance_message Read :=
  head_message;
  lazymatch goal with
  | |- diagnostic_trace _ _ _ _ _ (Running (Choose _) _ _) => diagnostic_order
  | |- diagnostic_trace _ _ _ _ _ (Running (Inspect _ _) _ _) => apply diagnostic_mark
  | |- diagnostic_trace _ _ _ _ _ (Running (Unchanged _ _) _ _) => apply diagnostic_check
  | |- diagnostic_trace _ _ _ _ _ (Running (Acquire _ _) _ _) => apply diagnostic_pay; intros _
  | |- diagnostic_trace _ _ _ _ _ (Running (Load _ _) _ _) =>
      eapply diagnostic_read; [exact Read|reflexivity|reflexivity|]
  end.

Lemma nonzero_diagnostic : forall E M n c ty a sum this d v ret K q index count rem body,
  fetch M (variable_field d) = Some (V_index v) ->
  diagnostic_trace E M K ret (remaining_variable v)
    (Running (scan_failed (scan_env c ty a sum this) d (turn_cont q index count rem body ret)) K (State M n)).
Proof.
  intros * Read.
  repeat advance_message Read.
  all: apply diagnostic_done.
Qed.

(* Constructing the message makes allocator requests whose order depends
   on the chosen operands. Replay that very trace on both sides. *)
Lemma reported_diagnostic : forall i sigma own h cmd K M n ret out,
  let initial := at_host i sigma own h cmd K in
  let origin := (sigma,Running cmd K (State M n)) in
  client_at i initial origin -> diagnostic_trace (actual i) M K ret out (snd origin) ->
  exists es after f r,
    let target := (sigma,step_finish ret K (State M f) r) in
    let final := step_client i sigma own after ret K r in
    (match r with Normal c => c = out | Thrown _ => True end) /\
    NativeUnrTableStack.charged (actual i) r (requests es) /\
    walk NativeUnrBufferEndpoint.point event non_table_step initial es final /\
    through_call i origin (table_reply i (turn (actual i))) es target /\
    client_at i final target.
Proof.
  intros * Here (es & f & r & Result & Cost & Run).
  pose proof (projected_view i sigma (fun _ => cmd) K own h M n (Normal (RVal VUnit)) Here) as View.
  destruct Here as ((_ & Seen) & (G & Lead & Accounts & Tags) & _).
  assert (Tidy : NativeUnrBufferHost.tidy (actual i) own h) by (inversion Seen; assumption).
  assert (Earlier : forall a, own a = true -> a < n)
    by (change (forall a, own a = true -> a < next (State M n));
        rewrite <- View; exact (proj2 Tidy)).
  assert (Alive : live_client (step_finish ret K (State M f) r)) by (destruct r; exact I).
  pose proof Run as Steps.
  replace (actual i) with (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) in Steps
    by (generalize (actual i); intros []; reflexivity).
  destruct (trace_grants i _ _ _ _ Steps Alive own G sigma Lead Accounts Tags Earlier)
    as (J & Reached & Charged).
  destruct (replayed _ _ _ _ Run Alive sigma own h Seen Tags)
    as (after & Walk & _ & Visible & Marked).
  exists es,after,f,r. split; [exact Result|]. split; [exact Cost|].
  split; [destruct r; exact Walk|].
  split; [apply keep_course; [exact (trace_course _ _ _ _ _ Steps sigma)
    |intros [Bad|Bad]; destruct r; discriminate]|].
  destruct r; refine (conj (conj eq_refl Visible) (conj _ I));
    exists J; exact (conj Reached (conj Charged Marked)).
Qed.

Theorem scan_checked : forall i sigma own h K M c B m A (op part : nat) cq gq t rs g a constant ty sum this
    (k : links -> prog control) reply acc,
  let p := at_cell a in let q := stamped g p in
  let env := scan_env constant ty a sum this in
  let ret := fun ctl => match ctl with CNext => k env | _ => done ctl end reply in
  let cmd := combine_run sum_kind None env final_scan k reply in
  let initial := at_host i sigma own h cmd K in
  let origin := (sigma,Running cmd K (State M c)) in
  table_in B cq gq t -> NativeCxxLogic.below m B ->
  rows t = enc_terms rs -> rows_fit rs -> tabulates rs acc ->
  map_at T_terms (enc_terms rs) g (State M c) p ->
  client_at i initial origin ->
  exists events es after f r,
    let target := (sigma,step_finish ret K (State M f) r) in
    let final := step_client i sigma own after ret K r in
    (if all_zero acc then r = Normal CNext /\ f = c /\ requests es = []
     else exists index v x, nth_error rs index = Some (v,x) /\ x <> 0%Z /\ zero_prefix rs index /\
       match r with Normal ctl => ctl = remaining_variable v | Thrown _ => True end) /\
    NativeUnrTableStack.charged (actual i) r (requests es) /\
    scan_run B cq p A op part m initial events final /\
    scan_path p (enc_terms rs) initial final /\ requests events = requests es /\
    through_call i origin (table_reply i (turn (actual i))) es target /\
    client_at i final target.
Proof.
  intros i sigma own h K M c B m A op part cq gq t rs g a constant ty sum this k reply acc p q env ret cmd initial origin
    Table Low Rows Fit Tab Map At.
  destruct (scan_terms i (turn (actual i)) sigma own h K M c B m A op part cq gq t rs g a constant
    ty sum this k reply acc Table Low Rows Fit Tab Map At)
    as (front & pre & cur & last & Outcome & Free & Paid & Path & Route & Before & Here).
  unfold scan_outcome in Outcome. destruct (all_zero acc).
  - subst last. exists front,pre,cur,c,(Normal CNext).
    split; [exact (conj eq_refl (conj eq_refl Paid))|].
    split; [intros ? Eq; discriminate|].
    split;[exact Path|]. exact (conj Route (conj (eq_trans Free (eq_sym Paid)) (conj Before Here))).
  - destruct Outcome as (idx & v & x & rem & Row & Nonzero & First & Until & ->).
    pose proof (map_row _ _ _ _ _ _ _ _ Map (NativeKernelLinear.nth_terms _ _ _ Row)) as Pair.
    pose proof (NativeCxxLogic.fetch_member _ _ F_first _ (V_index v) Pair eq_refl) as Read.
    pose proof (nonzero_diagnostic (actual i) M c constant ty a sum this (NativeUnrSource.row_at q idx) v
      ret K q idx (List.length (enc_terms rs)) rem (scan_row env) Read) as Message.
    destruct (reported_diagnostic i sigma own cur _ K M c ret _ Here Message)
      as (es & after & f & r & Answer & Cost & Walk & Through & Back).
    exists (front ++ es),(pre ++ es),after,f,r.
    split; [exists idx,v,x; exact (conj Row (conj Nonzero (conj First Answer)))|].
    split; [apply paid_tail; exact Cost|].
    split.
    { destruct Path as (clock & Later & Scan).
      exists clock. split;[exact Later|]. eapply read_append;[exact Scan|now apply read_client]. }
    split; [exact (ScanJoin _ _ _ _ _ Route (ScanClient _ _ _ _ _ Walk))|].
    split; [exact (charges_app _ _ _ _ (eq_trans Free (eq_sym Paid)) eq_refl)|].
    split; [|exact Back]. apply keep_course;
      [eapply course_app; [exact (proj1 Before)|exact (proj1 Through)]
      |intros [Bad|Bad]; destruct r; discriminate].
Qed.

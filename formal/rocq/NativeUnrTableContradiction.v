(* The complete OrderedTable path of Checker::contradiction. The checked
   prefix grows once per accepted position. Its table, cost and control
   stack travel together through a refusal as well as a normal return. *)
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
  NativeUnrTableCombineRows NativeUnrTableIndexGuard NativeUnrTableIteration NativeUnrTableScaleText NativeUnrTableZeroScan NativeUnrTableSumLoop.
From CppL Require NativeUnrTableFinishInvocation NativeKernelContradiction NativeUnrTableRegistrationRange.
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



Definition contradiction_answer act ms (r : ending rv) :=
  match r with
  | Normal v =>
      (native_farkas act ms = true /\ v = RVal (VExp RUnit RStr true VUnit)) \/
      exists msg, v = RVal (VExp RUnit RStr false (VStr msg))
  | Thrown _ => True
  end.

Definition contradiction_on (R : term_path) i sigma own M ret K act ms cq a before initial origin :=
  exists es events final f out full,
    let target := (sigma,ends ret K (State M f) out) in
    let ready := response_point (actual i) sigma own final ret K out 0 in
    contradiction_answer act ms out /\
    (ms <> [] -> exists t ks, natural_table T_terms full cq 0 t ks /\
      table_gone (actual i) full cq t out) /\
    R a cq before initial events full ready /\
    NativeUnrTableStack.charged (actual i) out (requests es) /\
    physical_path initial events ready /\ requests events = requests es /\
    through_call i origin (table_reply i (turn (actual i))) es target /\
    client_at i ready target.

Definition contradiction_finished := contradiction_on terms_run.

Definition path_physical (R : term_path) := forall a cq full x es last y,
  R a cq full x es last y -> physical_path x es y.
Lemma coefficient_physical : path_physical coefficient_path.
Proof. intros a cq full x es last y [[Steps _] _]. exact Steps. Qed.

Lemma course_physical : path_physical coefficient_course.
Proof. intros a cq full x es last y [Path _]. exact (coefficient_physical _ _ _ _ _ _ _ Path). Qed.

From CppL Require Import NativeUnrTableZeroScan.

(* The last table operation of a coefficient run can only be followed
   by the remaining reads and the return to the parent. *)
Definition coefficient_finish a cq first x events last y :=
  coefficient_path a cq first x events last y /\
  exists mid v, coefficient_flow a cq first x mid v /\
    (v = y \/ exists t, read_table (memory (blocks mid)) cq = Some t /\
      scan_path (at_cell a) (rows t) v y).

Lemma without_scan : forall a cq first x events last y,
  coefficient_course a cq first x events last y ->
  coefficient_finish a cq first x events last y.
Proof.
  intros * [Path Run]. split;[exact Path|]. exists last,y. split;[exact Run|now left].
Qed.

Lemma failed_sum : forall i sigma own M ret K act ms cq a full initial origin,
  contradiction_on coefficient_course i sigma own M ret K act ms cq a full initial origin ->
  contradiction_on coefficient_finish i sigma own M ret K act ms cq a full initial origin.
Proof.
  intros * (es & events & final & f & out & last & Answer & Gone & Run & Rest).
  exists es,events,final,f,out,last. exact (conj Answer (conj Gone (conj (without_scan _ _ _ _ _ _ _ Run) Rest))).
Qed.

Lemma before_contradiction_tail : forall R Q : term_path,
  (forall a cq A x es B y fs C z,
    R a cq A x es B y -> Q a cq B y fs C z -> Q a cq A x (es ++ fs) C z) -> path_physical R ->
  forall i sigma own M ret K act ms cq a before mid initial origin p d es events,
  R a cq before initial events mid p -> requests events = requests es ->
  through_call i origin (table_reply i (turn (actual i))) es d ->
  contradiction_on Q i sigma own M ret K act ms cq a mid p d ->
  contradiction_on Q i sigma own M ret K act ms cq a before initial origin.
Proof.
  intros R Q Join Phys.
  intros * Path Bill Trace (more & tail & final & f & out & full & Answer & Gone & Last & Cost & Walk & Same & Through & At).
  exists (es ++ more),(events ++ tail),final,f,out,full.
  split; [exact Answer|]. split;[exact Gone|].
  split; [exact (Join _ _ _ _ _ _ _ _ _ _ Path Last)|].
  split; [apply paid_tail; exact Cost|].
  split; [exact (physical_join _ _ _ _ _ (Phys _ _ _ _ _ _ _ Path) Walk)|].
  split; [exact (charges_app _ _ _ _ Bill Same)|]. split; [|exact At].
  apply keep_course; [eapply course_app; [exact (proj1 Trace)|exact (proj1 Through)]
    |intros [Bad|Bad]; destruct out; discriminate].
Qed.

Lemma before_contradiction_on : forall R, path_join R -> path_physical R ->
  forall i sigma own M ret K act ms cq a before mid initial origin p d es events,
  R a cq before initial events mid p -> requests events = requests es ->
  through_call i origin (table_reply i (turn (actual i))) es d ->
  contradiction_on R i sigma own M ret K act ms cq a mid p d ->
  contradiction_on R i sigma own M ret K act ms cq a before initial origin.
Proof. intros R Join. exact (before_contradiction_tail R R Join). Qed.

Lemma before_scan_tail : forall i sigma own M ret K act ms cq a before mid initial origin p d es events,
  coefficient_course a cq before initial events mid p -> requests events = requests es ->
  through_call i origin (table_reply i (turn (actual i))) es d ->
  contradiction_on coefficient_finish i sigma own M ret K act ms cq a mid p d ->
  contradiction_on coefficient_finish i sigma own M ret K act ms cq a before initial origin.
Proof.
  apply (before_contradiction_tail coefficient_course coefficient_finish); [|exact course_physical].
  intros * [Path One] [More (mid & v & Two & Last)].
  split;[exact (coefficient_join _ _ _ _ _ _ _ _ _ _ Path More)|].
  exists mid,v. exact (conj (FlowJoin _ _ _ _ _ _ _ _ One Two) Last).
Qed.

Lemma before_contradiction : forall i sigma own M ret K act ms cq a before mid initial origin p d es events,
  terms_run a cq before initial events mid p -> requests events = requests es ->
  through_call i origin (table_reply i (turn (actual i))) es d ->
  contradiction_finished i sigma own M ret K act ms cq a mid p d ->
  contradiction_finished i sigma own M ret K act ms cq a before initial origin.
Proof. exact (before_contradiction_on terms_run terms_join (fun _ _ _ _ _ _ _ path => proj1 path)). Qed.

Local Abbreviation sum_type := (table_type T_terms).
Local Abbreviation policy i := (table_reply i (turn (actual i))).

Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event non_table_step).
Local Abbreviation visible own h :=
  (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).

(* The loop can finish without ever calling operator[]. In that case
   the first access is the begin() of the final range, after its load. *)
Lemma scan_table : forall i sigma own h K M c constant ty a sum this (k : links -> prog control) reply g rs,
  let env := scan_env constant ty a sum this in
  let ret := fun ctl => match ctl with CNext => k env | _ => done ctl end reply in
  let cmd := combine_run sum_kind None env final_scan k reply in
  let initial := at_host i sigma own h cmd K in
  map_at T_terms rs g (State M c) (at_cell a) ->
  client_at i initial (sigma,Running cmd K (State M c)) ->
  exists pre p, host_walk initial pre p /\ coefficient_at a rs p /\
    (exists E tau held mem cont F, p = (E,(tau,NativeUnrBufferHost.PRunning (Invoke 133 [RLoc (at_cell a)] cont) F held mem))).
Proof.
  intros i sigma own h K M c constant ty a sum this k reply g rs env ret cmd initial Map At.
  assert (View : visible own h = State M c).
  { assert (See : forall op, client_at i (at_host i sigma own h op K)
       (sigma,Running op K (State M c)) -> visible own h = State M c).
    { intros op ([_ Base] & _). cbn [snd] in Base. inversion Base. reflexivity. }
    exact (See cmd At). }
  set (p := at_cell a).
  set (cont := fun it => Invoke 134 [RLoc p] (fun last =>
    NativeUnrSource.turns_over 123 125 (List.length rs) it last (scan_row env) ret)).
  set (beg := Invoke 133 [RLoc p] cont).
  assert (Step : non_table_step initial = Some (Action Access, at_host i sigma own h beg K)).
  { assert (Shape : cmd = NativeUnrSource.range_from kernel_marks checker_scope
      (EId "coefficients" []) (RLoc p) (scan_row env) ret) by reflexivity.
    destruct coefficient_site as (_ & _ & _ & _ & Mark).
    destruct range_marks as (_ & _ & First & Past & Star & Next).
    unfold initial in At |- *. rewrite Shape in At |- *.
    unfold NativeUnrSource.range_from in At |- *. rewrite Mark,First,Past,Star,Next in At |- *.
    cbn [sequel load] in At |- *. exact (proj1 (loaded_map _ _ _ _ _ _ _ _ _ _ _ _ Map At)). }
  exists [Action Access],(at_host i sigma own h beg K).
  split;[econstructor;[exact Step|constructor]|].
  split;[|do 6 eexists;reflexivity].
  unfold coefficient_at. cbn [snd]. rewrite View.
  split;[exact (map_fetch _ _ _ _ _ Map)|]. left. exists cont. reflexivity.
Qed.

Lemma scan_access : forall i sigma own h K M c constant ty a sum this (k : links -> prog control) reply g,
  let env := scan_env constant ty a sum this in
  let ret := fun ctl => match ctl with CNext => k env | _ => done ctl end reply in
  let cmd := combine_run sum_kind None env final_scan k reply in
  let initial := at_host i sigma own h cmd K in
  map_at T_terms [] g (State M c) (at_cell a) ->
  client_at i initial (sigma,Running cmd K (State M c)) ->
  exists pre p, host_walk initial pre p /\ coefficient_access a p.
Proof.
  intros i sigma own h K M c constant ty a sum this k reply g env ret cmd initial Map At.
  destruct (scan_table i sigma own h K M c constant ty a sum this k reply g [] Map At) as (es & p & Step & Use & _).
  exists es,p. exact (conj Step Use).
Qed.

Lemma complete_scan : forall i sigma own h M a g rs c q pc n ret K act ms full cq t ks,
  let N := sum_heap M a g rs c in let F := scale_stack a ret K in
  let cmd := scan_start a sum_type (sum_local q) (checker pc) in
  let initial := at_host i sigma own h cmd F in
  let origin := (sigma,Running cmd F (State N n)) in
  natural_table T_terms full cq 0 t ks -> rows t = enc_terms rs -> rows_fit rs ->
  ms <> [] -> prefix_checked act ms (List.length ms) rs c ->
  client_at i initial origin ->
  contradiction_on coefficient_finish i sigma own M ret K act ms cq a full initial origin.
Proof.
  intros i sigma own h M a g rs c q pc n ret K act ms full cq t ks N F cmd initial origin
    Table Rows Fit Nonempty [(acc & All & Tab & Wide) Inc] Here.
  rewrite firstn_all in All,Inc.
  destruct (finish_sum i sigma own h M a g rs n c sum_type (sum_local q) (checker pc)
    ret K full cq t ks acc Table Rows Fit Tab Wide Here)
    as (events & es & final & f & out & last & Result & _ & _ & Kept & Done & Route & Run & Rest).
  exists es,events,final,f,out,(NativeUnrTableFinishInvocation.after_reads full last). split.
  - destruct out as [v|e]; [|exact I]. destruct Result as [[Ok Eq]|[_ Error]]; [left|now right].
    split; [|exact Eq]. unfold native_farkas. destruct ms; [contradiction|].
    rewrite Inc,All. cbn [andb]. destruct (Z.leb_spec c 0); destruct (Z.ltb_spec 0 c); try lia; exact Ok.
  - split; [intros _; exists t,ks; exact (conj Kept Done)|].
    split;[|exact Rest].
    pose proof (read_table_exact _ _ _ _ (proj1 (proj2 (proj2 Table)))) as Seen.
    assert (Map : map_at T_terms (rows t) g (State N n) (at_cell a)).
    { rewrite Rows.
      exists (coefficient_table rs). split.
      - cbn [N sum_heap lookup at_cell root memory].
        rewrite (proj2 (Nat.eqb_neq a (S a)) (Nat.neq_succ_diag_r a)),Nat.eqb_refl. reflexivity.
      - split; [left|];reflexivity. }
    destruct (scan_table i sigma own h F N n (LObj (RInt (KI 128)) (at_cell (S a)))
      sum_type a (sum_local q) (checker pc) test_constant leave_sum g (rows t) Map Here)
      as (pre & x & Steps & Access & _).
    split.
    + split;[exact (conj (proj1 (proj2 Rest)) (proj2 Run))|].
      intro Empty. right. rewrite Empty in Seen. injection Seen as Eq. rewrite <- Eq in Access.
      exists pre,x. exact (conj Steps Access).
    + exists full,initial. split.
      * exact (FlowClient _ _ _ _ _ _ (Stay _ _ _ _)).
      * right. exists t. exact (conj (read_table_exact _ _ _ _ (proj1 (proj2 (proj2 Table)))) Route).
Qed.

Lemma early_close_on : forall R, path_join R -> path_client R -> path_physical R ->
  forall i sigma own h M a g rs c j q pc n ret K act ms full cq t ks r,
  let N := indexed_sum M a g rs c j in
  let env := index_scope a sum_type q pc in let F := turn_frames a sum_type q pc ret K in
  let k := more_control env in
  let initial := step_client i sigma own h k F r in
  let origin := (sigma,step_finish k F (State N n) r) in
  natural_table T_terms full cq 0 t ks -> rows t = enc_terms rs -> rows_fit rs ->
  test_passed false r ->
  forall before entry start pre path,
  NativeUnrTableStack.charged (actual i) r (requests pre) ->
  R a cq before entry path full initial -> requests path = requests pre ->
  through_call i start (policy i) pre origin ->
  client_at i initial origin ->
  contradiction_on R i sigma own M ret K act ms cq a before entry start.
Proof.
  intros R Join Client Phys. intros * Table Rows Fit Fail before entry start pre path Cost Walk Bill Through At.
  pose proof (turn_failed (actual i) M n a sum_type g rs c j q pc ret K r Fail) as Done.
  assert (Result : sum_outcome false (turn_error r)).
  { destruct Fail as [[msg ->]|[err ->]]; [right; split; [reflexivity|exists msg; reflexivity]|exact I]. }
  assert (Charge : NativeUnrTableStack.charged (actual i) (turn_error r) (requests pre)).
  { destruct Fail as [[msg Eq]|[err Eq]]; subst r; [intros ? Eq; discriminate|].
    intros e Eq. injection Eq as <-. exact (Cost err eq_refl). }
  pose proof (destroy_sum (actual i) _ _ _ _ _ _ _ Table Rows Fit Result) as Gone.
  assert (Start : through_call i start (policy i) pre
    (sigma,ends (sum_resumed k r) F (State N n) (sum_reply r))) by (destruct r; exact Through).
  destruct (response_progress i start pre (turn (actual i)) sigma own h (sum_resumed k r)
    F N n (sum_reply r) ret K (State M n) (turn_error r) [] Start
    ltac:(destruct r; exact At) ltac:(destruct r; exact Done))
    as (es & events & last & Paid & Charged & Steps & Together & End).
  exists (pre ++ es),(path ++ events),last,n,(turn_error r),full.
  split.
  { destruct (turn_error r); [destruct Result as [[Bad _]|[_ Error]]; [discriminate|now right]|exact I]. }
  split; [intros _; exists t,ks; exact (conj Table Gone)|].
  split.
  { eapply Join;[exact Walk|apply Client;destruct r;exact Steps]. }
  split.
  { unfold requests. rewrite flat_map_app. change (NativeUnrTableStack.charged
      (actual i) (turn_error r) (requests pre ++ requests es)). now rewrite Paid,app_nil_r. }
  split; [eapply physical_join; [exact (Phys _ _ _ _ _ _ _ Walk)|apply physical_client; destruct r; exact Steps]|].
  split; [apply charges_app; [exact Bill|now rewrite Paid]|exact (conj Together End)].
Qed.

Lemma early_close : forall i sigma own h M a g rs c j q pc n ret K act ms full cq t ks r,
  let N := indexed_sum M a g rs c j in
  let env := index_scope a sum_type q pc in let F := turn_frames a sum_type q pc ret K in
  let k := more_control env in
  let initial := step_client i sigma own h k F r in
  let origin := (sigma,step_finish k F (State N n) r) in
  natural_table T_terms full cq 0 t ks -> rows t = enc_terms rs -> rows_fit rs ->
  test_passed false r ->
  forall before entry start pre path,
  NativeUnrTableStack.charged (actual i) r (requests pre) ->
  terms_run a cq before entry path full initial -> requests path = requests pre ->
  through_call i start (policy i) pre origin ->
  client_at i initial origin ->
  contradiction_finished i sigma own M ret K act ms cq a before entry start.
Proof. exact (early_close_on terms_run terms_join terms_client (fun _ _ _ _ _ _ _ path => proj1 path)). Qed.

Lemma fetch_in_sum : forall M a g rs c j p v,
  root p < a -> fetch M p = Some v ->
  fetch (indexed_sum M a g rs c j) p = Some v.
Proof.
  intros * Before. unfold indexed_sum,sum_heap. rewrite !NativeCxxLogic.fetch_there by lia. trivial.
Qed.

Lemma sum_turns : forall i sigma own M a q pc ret K act ms cq,
  let env := index_scope a sum_type q pc in let F := turn_frames a sum_type q pc ret K in
  let cmd := outer_turn env in
  root q < a -> root pc < a ->
  fetch M (vector_at q) = Some (row_vector ms) ->
  fetch M (read_active pc) = Some (act_vector act) ->
  ms <> [] -> fitting_positions ms -> fits_size (List.length ms) ->
  fits_size (List.length act) -> every constraint_fits act ->
  forall left j g rs c n h full t ks,
    let N := indexed_sum M a g rs c j in
    let initial := at_host i sigma own h cmd F in
    let origin := (sigma,Running cmd F (State N n)) in
    j + left = List.length ms -> natural_table T_terms full cq 0 t ks ->
    rows t = enc_terms rs -> rows_fit rs -> prefix_checked act ms j rs c ->
    client_at i initial origin ->
    contradiction_on coefficient_finish i sigma own M ret K act ms cq a full initial origin.
Proof.
  intros i sigma own M a q pc ret K act ms cq env F cmd Q Pc Mult Active Nonempty All Size L Inputs.
  induction left as [|left IH]; intros j g rs c n h full t ks N initial origin Count Table Rows Fit Sum Here.
  - rewrite Nat.add_0_r in Count. subst j.
    assert (Ms : fetch N (vector_at q) = Some (row_vector ms))
      by (apply fetch_in_sum; [exact Q|exact Mult]).
    assert (Nil : through_call i origin (policy i) [] origin)
      by (apply keep_course; [constructor|intros [Bad|Bad]; discriminate]).
    pose proof (turn_finished (actual i) M n a sum_type g rs c ms q pc ret K Ms Size) as Stop.
    destruct (client_progress i origin [] (turn (actual i)) sigma own h cmd F N n
      (fun _ => scan_start a sum_type (sum_local q) (checker pc)) (scale_stack a ret K)
      (State (sum_heap M a g rs c) (S n)) (Normal (RVal VUnit)) [] Nil Here Stop)
      as (es & events & last & Paid & Charged & Steps & Together & End).
    exact (before_scan_tail
      i sigma own M ret K act ms cq a full full initial origin _ _ es events
      (coefficient_local _ _ _ _ _ _ Steps) (eq_trans Charged (eq_sym Paid)) Together
      (complete_scan i sigma own last M a g rs c q pc (S n) ret K act ms full cq t ks
        Table Rows Fit Nonempty Sum End)).
  - assert (Bound : j < List.length ms) by lia.
    pose proof Bound as Found. apply nth_error_Some in Found.
    destruct (nth_error ms j) as [[p y]|] eqn:Item; [|contradiction].
    destruct (checked_iteration i (turn (actual i)) sigma own h F M a g rs c j n sum_type
      pc q full cq t ks act ms p y Table Rows Fit Sum Item (Nat.lt_neq _ _ Q) (Nat.lt_neq _ _ Pc)
      (fetch_in_sum M a g rs c j (vector_at q) _ Q Mult) (fetch_in_sum M a g rs c j (read_active pc) _ Pc Active)
      All Size L Inputs Here)
      as (es & events & mid & f & saved & tree & keys & gen & ys & v & r &
        New & Enc & Good & Result & Cost & Walk & Bill & Through & At).
    destruct r as [ctl|err].
    2: { apply failed_sum. refine (early_close_on coefficient_course coefficient_append coefficient_local course_physical
           i sigma own mid M a gen ys v j q pc f ret K act ms saved cq tree keys
           (Thrown err) New Enc Good _ full initial origin es events Cost Walk Bill Through At).
         right. exists err. reflexivity. }
    destruct ctl as [| | |val].
    2-4: destruct Result as [msg Eq]; try discriminate.
    2: { unfold problem in Eq. injection Eq as E. subst val.
         apply failed_sum. refine (early_close_on coefficient_course coefficient_append coefficient_local course_physical
           i sigma own mid M a gen ys v j q pc f ret K act ms
           saved cq tree keys (Normal (problem msg)) New Enc Good _ full initial origin es events
           Cost Walk Bill Through At).
         left. exists msg. reflexivity. }
    assert (J : fits_size (S j)) by (unfold fits_size in *; lia).
    pose proof (turn_again (actual i) M f a sum_type gen ys v j q pc ret K J) as Again.
    destruct (client_progress i origin es (turn (actual i)) sigma own mid (more_control env CNext)
      F (indexed_sum M a gen ys v j) f (fun _ => cmd) F (State (indexed_sum M a gen ys v (S j)) f)
      (Normal (RVal VUnit)) [] Through At Again)
      as (more & steps & last & Paid & Charged & Next & Together & End).
    assert (Costed : requests (events ++ steps) = requests (es ++ more))
      by (apply charges_app; [exact Bill|now rewrite Paid]).
    eapply (before_scan_tail);

      [exact (coefficient_append _ _ _ _ _ _ _ _ _ _ Walk (coefficient_local _ _ _ _ _ _ Next))|exact Costed|exact Together|].
    exact (IH (S j) gen ys v f last saved tree keys ltac:(lia) New Enc Good Result End).
Qed.

Theorem coefficient_run : forall i sigma own h M n pc q act ms ret K D,
  let cmd := check_call pc q ret in
  let initial := at_host i sigma own h cmd K in
  let origin := (sigma,Running cmd K (State M n)) in
  fetch M (read_active pc) = Some (act_vector act) ->
  fetch M q = Some (sum_input ms) ->
  every constraint_fits act -> fits_size (List.length act) ->
  fits_size (List.length ms) -> fitting_positions ms ->
  client_at i initial origin ->
  NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) ->
  contradiction_on coefficient_finish i sigma own M ret K act ms (next (blocks D)) n
    (placed (table_object Leaf) D) initial origin.
Proof.
  intros * Act Get Valid L Size All Here Bound.
  assert (Nil : through_call i origin (policy i) [] origin)
    by (apply keep_course; [constructor|intros [Bad|Bad]; discriminate]).
  destruct ms as [|m ms].
  - destruct (client_progress i origin [] (turn (actual i)) sigma own h cmd K M n ret K
      (State M (S n)) (empty_outcome (actual i) n) _ Nil Here
      (reject_empty (actual i) M n pc q ret K Get))
      as (es & events & last & Paid & Charged & Steps & Together & End).
    exists es,events,last,(S n),(empty_outcome (actual i) n),(placed (table_object Leaf) D).
    split.
    { unfold empty_outcome. destruct (serve _ _ _ _); [exact I|right; exists empty_diagnostic; reflexivity]. }
    split; [intros Bad; contradiction|]. split; [apply without_scan; exact (coefficient_local _ _ _ _ _ _ Steps)|]. split.
    { rewrite Paid. unfold empty_outcome. destruct (serve _ _ _ _) as [err|] eqn:Denied.
      - intros e Eq _. injection Eq as <-. exists n,0,empty_reason. split; [left; reflexivity|exact Denied].
      - intros e Bad. discriminate. }
    exact (conj (physical_client _ _ _ Steps) (conj (eq_trans Charged (eq_sym Paid)) (conj Together End))).
  - pose proof (running_below i sigma own h cmd K M n Here) as Low.
    assert (Q : root q < n) by exact (NativeCxxLogic.fetch_root _ _ _ _ Get Low).
    assert (Pc : root pc < n) by exact (NativeCxxLogic.fetch_root _ _ _ _ Act Low).
    assert (Mult : fetch M (vector_at q) = Some (row_vector (m::ms)))
      by exact (NativeCxxLogic.fetch_member _ _ F_multipliers _ _ Get eq_refl).
    set (body := outer_turn (index_scope n sum_type q pc)).
    set (F := turn_frames n sum_type q pc ret K).
    set (N := indexed_sum M n 0 [] 0 0).
    destruct (client_progress i origin [] (turn (actual i)) sigma own h cmd K M n (fun _ => body) F
      (State N (S (S (S n)))) (Normal (RVal VUnit)) [] Nil Here
      (start_sum (actual i) M n K pc q m ms ret Get))
      as (es & events & mid & Paid & Charged & Steps & Together & Back).
    assert (Sum : prefix_checked act (m::ms) 0 [] 0).
    { split; [|reflexivity]. exists []. split; [reflexivity|]. split; [exact tabulates_nil|].
      unfold NativeKernelObjects.fits_wide. lia. }
    pose proof (NativeUnrTableRegistrationRange.empty_terms D Bound) as Table.
    assert (Empty : rows_fit []) by constructor.
    eapply (before_scan_tail);
      [exact (coefficient_local _ _ _ _ _ _ Steps)|exact (eq_trans Charged (eq_sym Paid))|exact Together|].
    exact (sum_turns i sigma own M n q pc ret K act (m::ms) (next (blocks D))
      Q Pc Mult Act ltac:(discriminate) All Size L Valid
      (List.length (m::ms)) 0 0 [] 0 (S (S (S n))) mid (placed (table_object Leaf) D) Leaf []
      eq_refl Table eq_refl Empty Sum Back).
Qed.

Theorem contradiction_in_store : forall i sigma own h M n pc q act ms ret K D,
  let cmd := check_call pc q ret in
  let initial := at_host i sigma own h cmd K in
  let origin := (sigma,Running cmd K (State M n)) in
  fetch M (read_active pc) = Some (act_vector act) ->
  fetch M q = Some (sum_input ms) ->
  every constraint_fits act -> fits_size (List.length act) ->
  fits_size (List.length ms) -> fitting_positions ms ->
  client_at i initial origin ->
  NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) ->
  contradiction_finished i sigma own M ret K act ms (next (blocks D)) n
    (placed (table_object Leaf) D) initial origin.
Proof.
  intros * Act Get Valid L Size All Here Bound.
  destruct (coefficient_run i sigma own h M n pc q act ms ret K D Act Get Valid L Size All Here Bound)
    as (es & events & final & f & out & full & Answer & Gone & [[Trace _] _] & Rest).
  exists es,events,final,f,out,full. exact (conj Answer (conj Gone (conj Trace Rest))).
Qed.

Definition sum_table (h : hstore) n :=
  placed (table_object Leaf) (HStore (client h) (autos h) (State [] 0) n 0).

Theorem contradiction_invoked : forall i sigma own h M n pc q ps pl act nodes ms ret K,
  let cmd := check_call pc q ret in
  let initial := at_host i sigma own h cmd K in
  let origin := (sigma,Running cmd K (State M n)) in
  fetch M pc = Some (NativeKernelContradiction.checker_object ps pl act nodes) ->
  fetch M q = Some (sum_input ms) ->
  every constraint_fits act -> fits_size (List.length act) ->
  fits_size (List.length ms) -> fitting_positions ms ->
  client_at i initial origin ->
  contradiction_finished i sigma own M ret K act ms 0 n (sum_table h n) initial origin.
Proof.
  intros * Pc Get Valid L Size All Here.
  pose (D := HStore (client h) (autos h) (State [] 0) n 0).
  exact (contradiction_in_store i sigma own h M n pc q act ms ret K D
    (NativeCxxLogic.fetch_member _ _ F_active_ _ _ Pc eq_refl)
    Get Valid L Size All Here (NativeCxxLogic.below_nil 0)).
Qed.

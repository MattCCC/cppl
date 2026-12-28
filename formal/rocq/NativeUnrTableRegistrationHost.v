(* Preserve the caller's held FrameBuffers across both variable
   insertions, the calls of constrain in Builder::bound and the
   physical selector for Builder::define_division. *)
From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrTableBuilder NativeUnrTableBirth NativeUnrTableArguments NativeUnrTableDepth NativeUnrTableRegistration
  NativeUnrTableRegistrationInput NativeUnrTableRegistrationFlow NativeUnrTableRegistrationBound
  NativeUnrTableRegistrationClient.
From CppL Require Syntax NativeCxxLogic NativeCxxOperands NativeKernelLinear NativeKernelTrees
  NativeUnrBufferAgreement NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferClient
  NativeUnrBufferCalls NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferTags NativeUnrBufferJoin
  NativeUnrRun NativeUnrMarks NativeUnrSpecialSource NativeCxxHeapLogic NativeCxxOrderBridge NativeUnrTableStable
  NativeUnrTableTurns NativeUnrTableInsertCalls NativeUnrTableQuestions NativeUnrTableSites NativeUnrTableStack.
From CppL Require Import NativeUnrTableClientPath NativeUnrTableRegistrationTerms NativeUnrTableRegistrationRange NativeUnrTableRegistrationReads.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation fuel_place a := (NativeCxxValue.member (at_cell a) F_fuel_).
Local Abbreviation shown i sigma own h cmd K s :=
  (client_at i (at_host i sigma own h cmd K) (sigma,Running cmd K s)).
Local Abbreviation whole := NativeUnrBufferHost.whole.
Local Abbreviation client_view := (view NativeUnrBufferSource.kernel_anatomy).
Local Abbreviation tidy := NativeUnrBufferHost.tidy.
Local Abbreviation tagged := NativeUnrBufferTags.tagged.
Local Abbreviation active n ix M :=
  (State ((n,Cell 1 (enc_expression [(ix,1%Z)] 0)) :: M) (S (S (S n)))).
Local Abbreviation row_need T :=
  ([Row (NativeUnrTableMachine.i_key T) (NativeUnrTableMachine.i_value T)]).

Definition replaced a cl d h :=
  HStore (State (update a cl (memory (client h))) d) (autos h) (blocks h) (operation h) (asked h).

Lemma replace_client : forall E own entry M n a cl d,
  tidy E own entry -> client_view own entry = State M n ->
  tagged own M -> own a = false -> n <= d ->
  let h := replaced a cl d entry in
  tidy E own h /\ client_view own h = State (update a cl M) d /\ tagged own (update a cl M).
Proof.
  intros E own [[C c] A [B m] j q] M n a cl d [Keep Low] View Tags Free Time h.
  rewrite NativeUnrBufferAgreement.view_cells in View.
  cbn [client blocks memory next] in View. injection View as <- <-.
  split.
  - assert (Changed : tidy E own (HStore (State (update a cl C) c) A (State B m) j q)).
    { exact (conj (NativeUnrBufferClient.kept_other _ _ _ _ _ _ _ _ _ _ _ Free Keep) Low). }
    pose proof (proj1 (proj2 (digits_preserve _ (d-c))) _ _ Changed) as T.
    rewrite digits_store in T. cbn [client next] in T.
    replace (c + (d-c)) with d in T by lia. exact T.
  - split.
    + rewrite NativeUnrBufferAgreement.view_cells.
      cbn [h replaced client blocks memory next].
      rewrite NativeUnrBufferClient.cells_update, NativeUnrBufferClient.seen_plain by exact Free.
      reflexivity.
    + intros x u Found Held. apply Tags; [|exact Held].
      eapply NativeUnrBufferAgreement.in_update_other; [exact Found|congruence].
Qed.

(* The same projection applies to the single-term map and to bound.
   Suspend the actual caller stack so that local grants disappear on
   either exit. A changed generation is part of the replacement cell. *)
Lemma project_body : forall i pi sigma own entry j args k K M n P a cls fields N d r,
  let c := Invoke j args k in let start := (sigma,Running c K (State M n)) in
  shown i sigma own entry c K (State M n) ->
  fetch M (at_cell a) = Some (VObj cls fields) ->
  (exists cl, N = update a cl M) -> n <= d ->
  reports (replying (environment i) pi) (Invoke j args) (State M n) P (State N d) r ->
  exists es tau cl,
    let target := (tau, ends k K (State N d) r) in
    let h := replaced a cl d entry in
    P (requests es) /\ through_call i start pi es target /\
    client_at i (response_point (actual i) tau own h k K r 0) target /\
    exists fs, es = Action Control :: fs /\
      source i pi (sigma,Running (NativeUnrRun.kernel_enter j args) [] (State M n)) fs
        (tau,Stopped (NativeUnrTableStack.returned (State N d) r)).
Proof.
  intros * Client Read [cl ->] Time Run.
  destruct (entering _ _ _ _ _ _ _ _ _ _ Client) as (T & View & Tags & G & Led & Accounts).
  assert (Free : own a = false).
  { pose proof (reads_value _ _ _ _ Tags Read ltac:(intros; discriminate)) as Plain.
    change (own a && true = false) in Plain. now rewrite andb_true_r in Plain. }
  destruct (invocation_body _ _ _ _ _ _ _ _ Run sigma k K)
    as (es & tau & _ & Paid & Path & Body & Restore).
  destruct (replace_client _ _ _ _ _ _ cl _ T View Tags Free Time) as (Ready & Same & Marked).
  exists (Action Control :: es),tau,cl. split; [exact Paid|]. split; [exact Path|].
  split; [|exists es; exact (conj eq_refl Body)].
  exact (returning _ _ _ _ _ _ _ _ _ Ready Same Marked (Restore own G Led Accounts)).
Qed.

Lemma project_call : forall i pi sigma own entry j args k K M n P a cls fields N d r,
  let c := Invoke j args k in let start := (sigma,Running c K (State M n)) in
  shown i sigma own entry c K (State M n) ->
  fetch M (at_cell a) = Some (VObj cls fields) ->
  (exists cl, N = update a cl M) -> n <= d ->
  reports (replying (environment i) pi) (Invoke j args) (State M n) P (State N d) r ->
  exists es tau cl,
    let target := (tau, ends k K (State N d) r) in
    let h := replaced a cl d entry in
    P (requests es) /\ through_call i start pi es target /\
    client_at i (response_point (actual i) tau own h k K r 0) target.
Proof.
  intros * Client Read Update Time Run.
  destruct (project_body i pi sigma own entry j args k K M n P a cls fields N d r
    Client Read Update Time Run) as (es & tau & cl & Paid & Path & Back & _).
  exists es,tau,cl. exact (conj Paid (conj Path Back)).
Qed.

(* Realize the actual call on the same held store as its caller.
   The final view and the preserved hidden cells identify the store
   uniquely, including the exception case. *)
Lemma project_walk : forall i base sigma own entry j args k K M n rs a cls fields N d r,
  let c := Invoke j args k in let start := (sigma,Running c K (State M n)) in
  shown i sigma own entry c K (State M n) ->
  fetch M (at_cell a) = Some (VObj cls fields) ->
  (exists cl, N = update a cl M) -> n <= d ->
  table_path (actual i) j args (State M n) rs (State N d) r ->
  exists es tau cl,
    let target := (tau, ends k K (State N d) r) in
    let h := replaced a cl d entry in
    requests es = rs /\ through_call i start (table_reply i base) es target /\
    client_at i (response_point (actual i) tau own h k K r 0) target /\
    client_return i sigma own entry j args k K es tau h r.
Proof.
  intros * Client Read [cl ->] Time Run.
  destruct (entering _ _ _ _ _ _ _ _ _ _ Client) as (T & View & Tags & _).
  assert (Free : own a = false).
  { pose proof (reads_value _ _ _ _ Tags Read ltac:(intros; discriminate)) as Plain.
    change (own a && true = false) in Plain. now rewrite andb_true_r in Plain. }
  destruct (replace_client _ _ _ _ _ _ cl _ T View Tags Free Time) as (_ & Same & _).
  assert (Hidden : concealed own (memory (client (replaced a cl d entry))) =
    concealed own (memory (client entry))) by (apply concealed_write; exact Free).
  assert (Kept : keeps_hidden own entry (replaced a cl d entry)).
  { repeat split. exists []. now rewrite Hidden. }
  destruct (walked_path i base _ _ _ _ _ _ _ _ _ _ _ _ _ Client Run Kept Hidden Same) as [es Done].
  exists es,sigma,cl. exact Done.
Qed.

Lemma evaluated_report : forall E j args depth s u r,
  kernel (NativeUnrRun.choosing_as E) j args depth s =
    Some (NativeUnrTableStack.returned u r) ->
  reports E (Invoke j args) s (NativeUnrTableStack.charged E r) u r.
Proof.
  intros * Run k K.
  pose proof (NativeUnrTableStack.kernel_body_runs _ _ _ _ _ _ _ Run) as Body.
  pose proof (NativeUnrTableStack.suspend_leads _ _ _ k K _ _ _ Body) as Suspended.
  rewrite NativeUnrTableStack.suspended_end in Suspended.
  apply NativeUnrMachine.Onward.
  - exists 0,(Action Control),(Running (NativeUnrRun.kernel_enter j args) (Caller k :: K) s).
    reflexivity.
  - intros pick e z First. injection First as <- <-. exact Suspended.
Qed.

Lemma guarded_report : forall E a h M n j args,
  guarded_call a h M n (kernel (NativeUnrRun.choosing_as E) j args) ->
  exists u r, completed a h M n u /\
    reports E (Invoke j args) (State M n) (NativeUnrTableStack.charged E r) u r /\
    forall es, NativeUnrTableStack.charged E r (requests es) -> guarded_result E r es.
Proof.
  intros * ([u v|u e| |] & (depth & Stop) & Post); try contradiction.
  - exists u,(Normal v). split; [exact (proj1 Post)|]. split.
    + eapply evaluated_report. exact (Stop depth (le_n depth)).
    + intros. exact (proj2 Post).
  - exists u,(Thrown e). split; [exact (proj1 Post)|]. split.
    + eapply evaluated_report. exact (Stop depth (le_n depth)).
    + intros es Charge. split; [exact (proj2 Post)|].
      destruct (Charge e eq_refl (proj2 Post)) as (c & j' & ns & In & Fault).
      exists c,j',ns. exact (conj (asked_for _ _ _ _ In) Fault).
Qed.

(* Keep the actual invocation proof so that additional postconditions
   can be established on the same returned state. *)
Definition bound_report i base M f a ty ix u r :=
  let E := replying (environment i) (table_reply i base) in
  reports E (Invoke 455 [RLoc (at_cell a);RLoc (at_cell f);RLoc ty])
    (active f ix M) (NativeUnrTableStack.charged E r) u r.

Theorem invoke_bound_report : forall i base sigma own entry M f K a h cs g k ty w s ix,
  let c := bound_code a ty f k in
  let d := (sigma,Running c K (active f ix M)) in
  NativeCxxLogic.below f M -> lookup a M = Some (Cell g (around h cs)) ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  Syntax.int_ty_ok w s = true -> fits_index ix ->
  client_at i (at_host i sigma own entry c K) d ->
  exists es tau u r cl,
    let target := (tau,ends k K u r) in
    let saved := replaced a cl (next u) entry in
    completed a h (memory (active f ix M)) (S (S (S f))) u /\
    guarded_result (actual i) r es /\ through_call i d (table_reply i base) es target /\
    client_at i (response_point (actual i) tau own saved k K r 0) target /\
    client_return i sigma own entry 455 [RLoc (at_cell a);RLoc (at_cell f);RLoc ty] k K es tau saved r /\
    bound_requests (actual i) f w ix (requests es) r /\
    bound_report i base M f a ty ix u r.
Proof.
  intros * Low Old Ty Apart OK Fit Before.
  set (E := replying (environment i) (table_reply i base)).
  pose proof (Low _ _ Old) as A.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Ty Low) as T.
  pose proof (NativeCxxHeapLogic.lookup_cons_ne a f (Cell 1 (enc_expression [(ix,1%Z)] 0)) M
    (Nat.lt_neq _ _ A)) as Prev. rewrite Old in Prev.
  assert (Frame : guarded_call a h (memory (active f ix M)) (S (S (S f)))
    (kernel (NativeUnrRun.choosing_as E) 455 [RLoc (at_cell a); RLoc (at_cell f); RLoc ty])).
  { eapply (bound_frame _ _ a h cs g _ [(ix,1%Z)] 0%Z ty w s).
    - apply NativeCxxLogic.below_cons; [eapply NativeCxxLogic.below_later; [exact Low|lia]|lia].
    - lia.
    - exact Prev.
    - exact (NativeCxxLogic.fetch_here _ _ _ [] _).
    - split; [split; [exact Fit|cbn [snd];unfold fits_wide;lia]|exact I].
    - constructor; constructor.
    - unfold fits_wide; lia.
    - change (f <> a). lia.
    - cbn [memory]. rewrite NativeCxxLogic.fetch_there; [exact Ty|lia].
    - exact Apart.
    - exact OK. }
  destruct (guarded_report _ _ _ _ _ _ _ Frame) as ([N m] & r & End & Run & Result).
  pose proof End as (g' & cs' & Eq & More).
  pose proof (bound_recorded (actual i) M f a ty w s ix h g cs Low Old Ty Apart OK Fit) as Complete.
  destruct (reported_body (actual i) base 455 _ _ _ _ _ (bound_requests (actual i) f w ix)
      ltac:(vm_compute; reflexivity) Complete Run)
    as (rs & Charge & Schedule & Passage).
  destruct (project_walk i base sigma own entry _ _ k K _ _ _ a _ _ N m r Before
    (NativeCxxHeapLogic.fetch_cell _ _ _ _ Prev) (ex_intro _ _ Eq) More Passage)
    as (es & tau & cl & Paid & Path & Seen).
  rewrite <- Paid in Charge,Schedule.
  exists es,tau,(State N m),r,cl. split; [exact End|].
  split; [destruct r; exact (Result es Charge)|].
  destruct Seen as [Back Walk]. exact (conj Path (conj Back (conj Walk (conj Schedule Run)))).
Qed.

Theorem invoke_bound_host : forall i base sigma own entry M f K a h cs g k ty w s ix,
  let c := bound_code a ty f k in
  let d := (sigma,Running c K (active f ix M)) in
  NativeCxxLogic.below f M -> lookup a M = Some (Cell g (around h cs)) ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  Syntax.int_ty_ok w s = true -> fits_index ix ->
  client_at i (at_host i sigma own entry c K) d ->
  exists es tau u r cl,
    let target := (tau,ends k K u r) in
    let saved := replaced a cl (next u) entry in
    completed a h (memory (active f ix M)) (S (S (S f))) u /\
    guarded_result (actual i) r es /\ through_call i d (table_reply i base) es target /\
    client_at i (response_point (actual i) tau own saved k K r 0) target /\
    client_return i sigma own entry 455 [RLoc (at_cell a);RLoc (at_cell f);RLoc ty] k K es tau saved r /\
    bound_requests (actual i) f w ix (requests es) r.
Proof.
  intros * Low Old Ty Apart OK Fit Before.
  destruct (invoke_bound_report i base sigma own entry M f K a h cs g k ty w s ix
    Low Old Ty Apart OK Fit Before) as (es & tau & u & r & cl & End & Result & Run & Back & Walk & Schedule & _).
  exists es,tau,u,r,cl. exact (conj End (conj Result (conj Run (conj Back (conj Walk Schedule))))).
Qed.

(* Strengthen the existing host result at exactly its original entry.
   The same trace supplies both the projected response of bound and,
   when applicable, the nested physical table execution. *)
Theorem bound_terms_report : forall i base sigma own entry M f K a h cs g k ty w s ix,
  let c := bound_code a ty f k in
  let d := (sigma,Running c K (active f ix M)) in
  NativeCxxLogic.below f M -> lookup a M = Some (Cell g (around h cs)) ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  Syntax.int_ty_ok w s = true -> fits_index ix ->
  client_at i (at_host i sigma own entry c K) d ->
  exists es tau u r cl,
    let target := (tau,ends k K u r) in
    let saved := replaced a cl (next u) entry in
    completed a h (memory (active f ix M)) (S (S (S f))) u /\
    guarded_result (actual i) r es /\ through_call i d (table_reply i base) es target /\
    client_at i (response_point (actual i) tau own saved k K r 0) target /\
    client_return i sigma own entry 455 [RLoc (at_cell a);RLoc (at_cell f);RLoc ty] k K es tau saved r /\
    bound_requests (actual i) f w ix (requests es) r /\
    match w with
    | 0 => requests es = [] /\ u = active f ix M /\ r = Normal (accepted VUnit)
    | S _ => nested_terms i base sigma entry M f K a k ty ix es target /\
             bound_report i base M f a ty ix u r
    end.
Proof.
  intros * Low Old Ty Apart OK Fit Before.
  destruct w as [|w].
  - set (u := active f ix M).
    assert (Prev : lookup a (memory u) = Some (Cell g (around h cs))).
    { cbn [u memory]. rewrite NativeCxxHeapLogic.lookup_cons_ne; [exact Old|].
      exact (Nat.lt_neq _ _ (Low _ _ Old)). }
    pose proof (eq_sym (NativeUnrTableSites.update_same _ _ _ Prev)) as Same.
    assert (Zero : table_path (actual i) 455 [RLoc (at_cell a);RLoc (at_cell f);RLoc ty]
      u [] u (Normal (accepted VUnit))).
    { intros j L. apply passage_call; [intro ow; apply outside_number; vm_compute; reflexivity|].
      exact (zero_body _ _ _ _ _ s _ Low Ty). }
    destruct (project_walk i base sigma own entry 455
        [RLoc (at_cell a); RLoc (at_cell f); RLoc ty] k K (memory u) (next u)
        [] a _ _ (memory u) (next u) (Normal (accepted VUnit))
        Before (NativeCxxHeapLogic.fetch_cell _ _ _ _ Prev)
        (ex_intro _ _ Same) (le_n _) Zero) as (es & tau & cl & Free & Through & Back & Walk).
    exists es,tau,u,(Normal (accepted VUnit)),cl. split.
    + exists g,cs. exact (conj Same (le_n _)).
    + split; [now left|]. split; [exact Through|]. split; [exact Back|]. split; [exact Walk|].
      exact (conj (conj Free eq_refl) (conj Free (conj eq_refl eq_refl))).
  - destruct (invoke_bound_report i base sigma own entry M f K a h cs g k ty (S w) s ix
      Low Old Ty Apart OK Fit Before) as (es & tau & u & r & cl & End & Result & Run & Back & Walk & Schedule & Report).
    exists es,tau,u,r,cl. split; [exact End|]. split; [exact Result|]. split; [exact Run|].
    split; [exact Back|]. split; [exact Walk|]. split; [exact Schedule|].
    split; [|exact Report]. exact (reached_terms i base sigma entry M f K a k ty ix w s es tau u r Low Ty OK Fit (proj1 Run)).
Qed.

Theorem bound_with_terms : forall i base sigma own entry M f K a h cs g k ty w s ix,
  let c := bound_code a ty f k in
  let d := (sigma,Running c K (active f ix M)) in
  NativeCxxLogic.below f M -> lookup a M = Some (Cell g (around h cs)) ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  Syntax.int_ty_ok w s = true -> fits_index ix ->
  client_at i (at_host i sigma own entry c K) d ->
  exists es tau u r cl,
    let target := (tau,ends k K u r) in
    let saved := replaced a cl (next u) entry in
    completed a h (memory (active f ix M)) (S (S (S f))) u /\
    guarded_result (actual i) r es /\ through_call i d (table_reply i base) es target /\
    client_at i (response_point (actual i) tau own saved k K r 0) target /\
    client_return i sigma own entry 455 [RLoc (at_cell a);RLoc (at_cell f);RLoc ty] k K es tau saved r /\
    bound_requests (actual i) f w ix (requests es) r /\
    match w with
    | 0 => requests es = [] /\ u = active f ix M /\ r = Normal (accepted VUnit)
    | S _ => nested_terms i base sigma entry M f K a k ty ix es target
    end.
Proof.
  intros * Low Old Ty Apart OK Fit Before.
  destruct (bound_terms_report i base sigma own entry M f K a h cs g k ty w s ix
    Low Old Ty Apart OK Fit Before)
    as (es & tau & u & r & cl & End & Result & Run & Back & Walk & Schedule & Answer).
  exists es,tau,u,r,cl. split; [exact End|]. split; [exact Result|]. split; [exact Run|].
  split; [exact Back|]. split; [exact Walk|]. split; [exact Schedule|].
  destruct w; [exact Answer|exact (proj1 Answer)].
Qed.

Local Ltac next_command :=
  lazymatch goal with |- paired ?cmd ?K ?s ?last ?F ?u =>
    let cmd := eval hnf in cmd in change (paired cmd K s last F u)
  end.

Local Ltac normalize_pair :=
  lazymatch goal with |- context [in_any_order ?n ?us ?fn ?k] =>
    let head := eval hnf in us in
    let args := lazymatch head with ?x :: ?tail =>
       let rest := eval hnf in tail in
       lazymatch rest with ?y :: ?endargs => constr:([x;y]) end end in
    change us with args;
    assert (Order : n mod 2 = 0 \/ n mod 2 = 1)
      by (pose proof (Nat.mod_upper_bound n 2 ltac:(discriminate)); lia);
    unfold in_any_order;
    cbn [map List.length NativeCxxOperands.indexed NativeCxxOperands.ordered];
    destruct Order as [-> | ->]; cbn [NativeCxxOperands.taken_out]; reflexivity
  end.

Lemma paired_single_call : forall a index key frame t ty factors kind cur tail cont ret q K M f,
  let c := after_variables a index key frame t ty factors kind cur tail cont ret q in
  let k := with_bound a index key frame t ty factors kind cur tail cont ret q f in
  let s := born (enc_expression [] 0) (State M f) in
  paired c K (State M f) (single_call f index k) (Automatic f :: K) (tick s).
Proof.
  intros. next_command. apply paired_begin. next_command.
  refine (paired_step _ _ _ Tick _ _ _ _ _ _ _ _ eq_refl (paired_rest _ _ _)).
  - split; [reflexivity|intros; exact (conj I eq_refl)].
  - intros E pick. cbn [step NativeUnrMachine.perform born next].
    assert (Mark : NativeUnrMarks.table_here NativeUnrRun.kernel_marks division_scope
       (EMember (EId "single" []) "terms") = true) by (vm_compute; reflexivity).
    rewrite Mark.
    normalize_pair.
Qed.

Local Abbreviation starting f M := (tick (born (enc_expression [] 0) (State M f))).

Definition single_result i M f ix : state * ending rv :=
  match serve (actual i) (S (S f)) 0 (row_need T_terms) with
  | Some e => (tick (starting f M),Thrown e)
  | None => (active f ix M, Normal (put_answer (stamped 1 (terms f)) 0 true))
  end.

Lemma singleton_projection : forall i base sigma own entry M f K index ix k,
  let c := single_call f index k in
  let src := (sigma,Running c K (starting f M)) in
  NativeCxxLogic.below f M -> fetch M index = Some (V_index ix) -> fits_index ix ->
  client_at i (at_host i sigma own entry c K) src ->
  let '(u,r) := single_result i M f ix in
  exists es tau cl,
    let target := (tau, ends (fun _ => k) K u r) in
    let h := replaced f cl (next u) entry in
    requests es = [(S (S f),0,row_need T_terms)] /\
    through_call i src (table_reply i base) es target /\
    client_at i (response_point (actual i) tau own h (fun _ => k) K r 0) target /\
    client_return i sigma own entry 137 [RLoc (terms f);RLoc index;RVal (V_wide 1)]
      (fun _ => k) K es tau h r.
Proof.
  intros * Low Ix Fit Client.
  assert (Index : fetch (memory (starting f M)) index = Some (V_index ix)).
  { cbn [tick born memory next]. rewrite NativeCxxLogic.fetch_there; [exact Ix|].
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Ix Low)). }
  pose proof (coefficient_passage (actual i) (starting f M) f index ix (RVal (V_wide 1)) 1
    (NativeCxxHeapLogic.lookup_cons_eq _ _ _) Index Fit (or_introl eq_refl)
    ltac:(unfold fits_wide; lia)) as Put.
  unfold coefficient_result in Put. cbn [tick born memory next] in Put.
  change (serve (actual i) (S (S f)) 0 [Row (RInt (KU 32)) (RInt (KI 128))]) with
    (serve (actual i) (S (S f)) 0 (row_need T_terms)) in Put.
  assert (Read : fetch (memory (starting f M)) (at_cell f) = Some (enc_expression [] 0))
    by exact (NativeCxxLogic.fetch_here _ _ _ [] _).
  unfold single_result. destruct (serve _ _ _ _) as [err|].
  - refine (project_walk i base sigma own entry 137
      [RLoc (terms f); RLoc index; RVal (V_wide 1)] (fun _ => k) K _ _
      [(S (S f),0,row_need T_terms)] f _ _ _ _ (Thrown err)
      Client Read _ _ Put).
    + exists (Cell 0 (enc_expression [] 0)). cbn [tick born memory update]. now rewrite Nat.eqb_refl.
    + exact (Nat.le_succ_diag_r _).
  - rewrite NativeUnrTableTree.update_cons_eq in Put.
    refine (project_walk i base sigma own entry 137
      [RLoc (terms f); RLoc index; RVal (V_wide 1)] (fun _ => k) K _ _
      [(S (S f),0,row_need T_terms)] f _ _ _ _
      (Normal (put_answer (stamped 1 (terms f)) 0 true)) Client Read _ _ Put).
    + exists (Cell 1 (enc_expression [(ix,1%Z)] 0)). cbn [tick born memory update]. now rewrite Nat.eqb_refl.
    + exact (Nat.le_succ_diag_r _).
Qed.

(* The actual singleton supplies the row read by the range-for in
   scaled. The host clock, source iterator and successful or failed
   allocation belong to the very same call of emplace. *)
Definition single_table i entry M f index ix ns u r :=
  let n := S (S f) in
  let C := memory (client entry) in
  let H := memory (starting f M) in
  let B := blocks (placed (table_object Leaf) (header_storage n)) in
  let h := HStore (State C n) (State H n) B 0 0 in
  let args := [HLoc (Slot (at_cell 0));HLoc (Auto index);HVal (V_wide 1)] in
  let call := TRunning (TCall false T_terms 137 args TReturn) [] h in
  let denial := serve (actual i) n 0 (row_need T_terms) in
  exists physical h' answer,
    truns (actual i) NativeUnrSpecialSource.kernel_special call physical
      [Acquired n (row_need T_terms) denial] (table_end h' answer) /\
    Forall defined physical /\ requests physical = requests ns /\
    memory (autos h') = H /\ client h' = State C (next u) /\
    match denial with
    | Some err => answer = Thrown err /\ r = Thrown err /\ blocks h' = B /\ memory u = H
    | None =>
        answer = Normal (made_answer (next B)) /\ next (blocks h') = S (next B) /\
        exists t, NativeUnrTableSites.natural_table T_terms h' 0 0 t [ix] /\
          rows t = [(V_index ix,V_wide 1)] /\ cells t = [next B] /\
          map_at T_terms (rows t) 1 u (terms f) /\
          ends_alike t (stamped 1 (terms f)) answer r
    end.

Lemma run_single_table : forall i entry M f index ix,
  NativeCxxLogic.below f M -> fetch M index = Some (V_index ix) -> fits_index ix ->
  let '(u,r) := single_result i M f ix in
  forall ns, requests ns = [(S (S f),0,row_need T_terms)] ->
    single_table i entry M f index ix ns u r.
Proof.
  intros * Low Read Fit.
  set (n := S (S f)).
  set (C := memory (client entry)).
  set (H := memory (starting f M)).
  assert (Below : NativeCxxLogic.below n H).
  { unfold H,n. cbn [tick born memory next].
    apply NativeCxxLogic.below_cons; [eapply NativeCxxLogic.below_later; [exact Low|lia]|lia]. }
  assert (Index : fetch H index = Some (V_index ix)).
  { unfold H. cbn [tick born memory next]. rewrite NativeCxxLogic.fetch_there; [exact Read|].
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Read Low)). }
  destruct (literal_coefficient (actual i) C H n index ix 1 Below Index Fit ltac:(unfold fits_wide; lia))
    as (physical & h' & answer & Walk & Clock & Autos & Done).
  change (serve (actual i) n 0 [Row (RInt (KU 32)) (RInt (KI 128))]) with
    (serve (actual i) n 0 (row_need T_terms)) in Walk, Done.
  unfold single_result, single_table. cbv zeta.
  fold n C H. destruct (serve (actual i) n 0 (row_need T_terms)) as [err|] eqn:Serve.
  all: intros ns Cost; exists physical,h',answer; split; [exact Walk|]; split;
    [apply (truns_defined _ _ _ _ _ _ Walk); destruct answer; discriminate|];
    split; [rewrite Cost; exact (truns_questions _ _ _ _ _ _ Walk)|];
    split; [exact Autos|]; split; [exact Clock|].
  - destruct Done as [-> Blocks]. exact (conj eq_refl (conj eq_refl (conj Blocks eq_refl))).
  - destruct Done as (-> & More & t & Table & Rows & Cells).
    split; [reflexivity|]. split; [exact More|]. exists t.
    split; [exact Table|]. split; [exact Rows|]. split; [exact Cells|]. split.
    + rewrite Rows. exists (enc_expression [(ix,1%Z)] 0). split.
      * exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _).
      * split; [now left|reflexivity].
    + exact (proj2 (put_handed (stamped 1 (terms f)) 0 _ t ltac:(rewrite Cells; reflexivity))).
Qed.

Lemma paired_bound : forall a index key frame t ty factors kind cur conversion result yes no rest cont ret
    b f K s fields,
  fetch (memory s) (at_cell a) = Some (VObj C_Builder fields) ->
  let tail := SSeq (division_selection conversion result yes no) rest in
  let c := with_bound a index key frame t ty factors kind cur tail cont ret (at_cell b) f in
  let dest := select_code a index key frame t ty factors (at_cell b) (at_cell f) kind cur
    conversion result yes no (fun env => run_statement kind cur env rest cont) (fun u => Leave (Leave (ret u))) in
  exists k,
    paired c K s (bound_code a ty f k) K s /\
    (forall H d, paired (k (accepted VUnit)) K (State H d) dest K (State H (S d))) /\
    forall H d err, core_error err ->
      let v := VExp RUnit (RClass C_CoreError) false err in
      let failure := handle_error a index key frame t ty factors kind cur tail cont ret b f d in
      paired (k (rejected err)) K (State H d) failure (Automatic d :: K) (born v (State H d)).
Proof.
  intros * Builder tail c dest.
  eexists. split.
  - next_command. eapply paired_peek; [exact Builder|intros; discriminate|apply paired_rest].
  - split.
    + intros H d. next_command. apply paired_begin. next_command.
      eapply paired_load;
        [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|intros; discriminate|].
      next_command. apply paired_leave. apply paired_rest.
    + intros H d err Error v failure. next_command. apply paired_begin. next_command.
      eapply paired_load;
        [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|intros; discriminate|].
      apply paired_rest.
Qed.

Definition division_started i origin pre base sigma own h H d K a b c factors
    op w s x y fuel cq A B method j gq tree dt pending :=
  let v := enc_of_term (Syntax.Prim op w s [x;y]) in
  let area := Site (divisions_field a) cq A B method j in
  exists cl k es saved gen,
    let p := prim_at (at_cell b) (generation cl) in
    let N := (d,Cell 0 (VPtr (Some p))) :: H in
    let n := selector_clock d op in let L := Automatic d :: K in
    let call := division_entry a p k in let entry := (sigma,Running call L (State N n)) in
    lookup b H = Some cl /\ requests es = [] /\
    physical i sigma own h c K factors es saved call L /\
    (whole own factors = true -> forall pi, NativeUnrBufferCalls.amissed i pi (sigma,Running c K (State H d))) /\
    through_call i origin (table_reply i base) (pre ++ es) entry /\
    client_at i (at_host i sigma own saved call L) entry /\
    linked area saved gq tree dt gen /\ retained a tree pending b v N /\
    division_use i origin (pre ++ es) base sigma own saved N n L a p k fuel w s x y
       cq A B method j gq tree dt gen pending.

(* With the actual selector client in hand the two traces can be
   chosen together. There is no existential choice of a second entry. *)
Lemma activate_division : forall i origin pre base sigma own h H d K a b index key frame t ty factors single
    kind cur conversion result yes no cont ret op w s x y fuel factor fields
    cq A B method j gq tree dt pending old gen,
  let c := select_code a index key frame t ty factors (at_cell b) single kind cur
    conversion result yes no cont ret in
  let area := Site (divisions_field a) cq A B method j in
  source i (table_reply i base) origin pre (sigma,Running c K (State H d)) ->
  shown i sigma own h c K (State H d) ->
  retained a tree pending b (enc_of_term (Syntax.Prim op w s [x;y])) H ->
  linked area old gq tree dt gen ->
  fetch H factors = Some (VVec (RClass C_Term) [factor]) ->
  fetch H ty = Some (type_value w s) ->
  fetch H (at_cell a) = Some (VObj C_Builder fields) ->
  fetch H (fuel_place a) = Some (enc_fuel fuel) -> (Z.of_nat fuel < 4294967296)%Z ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
  (op = Syntax.OQuot \/ op = Syntax.ORem) ->
  division_started i origin pre base sigma own h H d K a b c factors
    op w s x y fuel cq A B method j gq tree dt pending.
Proof.
  intros * Before Client Keep Link Factors Ty Builder Fuel Small OK X Y Ops.
  pose proof (running_below _ _ _ _ _ _ _ _ Client) as Low.
  pose proof (proj1 (proj2 Keep)) as Term.
  assert (Cell : exists cl, lookup b H = Some cl).
  { unfold fetch in Term. cbn [root at_cell] in Term.
    destruct (lookup b H); [eauto|discriminate]. }
  destruct Cell as (cl & Look).
  destruct (selection_crosses a index key frame t ty factors (at_cell b) single kind cur
    conversion result yes no cont ret H d K cl op w s x y factor fields
    Look Term Factors Ty Builder Low Ops) as (k & Cross).
  destruct (read_factors _ _ _ _ _ _ _ Cross _ _ _ _ Client)
    as (es & saved & Cost & At & Path & Walk & Faulted).
  set (p := prim_at (at_cell b) (generation cl)).
  set (N := (d,Cell 0 (VPtr (Some p))) :: H).
  pose proof (retained_fresh _ _ _ _ _ _ _ (Cell 0 (VPtr (Some p))) Low Keep) as Still.
  destruct (retained_link i area old gq tree dt gen sigma own saved _ _ N (selector_clock d op)
    a pending b _ eq_refl Link Still At)
    as (new & Here).
  pose proof (course_app _ _ _ _ _ _ _ _ _ _ _ Before (Path _)) as Steps.
  assert (Prim : fetch N p = Some (NativeKernelLinear.enc_prim op w s [x;y])).
  { unfold N. rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ (Low _ _ Look)).
    unfold p, prim_at. eapply NativeCxxLogic.fetch_extend with
      (v := VAlt 3 (NativeKernelLinear.enc_prim op w s [x;y])); [exact Look| |reflexivity].
    eapply NativeCxxLogic.fetch_member; [exact Term|reflexivity]. }
  assert (Read : fetch N (fuel_place a) = Some (enc_fuel fuel)).
  { unfold N. rewrite NativeCxxLogic.fetch_there; [exact Fuel|].
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Fuel Low)). }
  exists cl,k,es,saved,new. split; [exact Look|]. split; [exact Cost|].
  split; [exact Walk|]. split; [exact Faulted|]. split.
  { apply keep_course; [exact Steps|intros [Bad|Bad]; discriminate]. }
  split; [exact At|]. split; [exact Here|]. split; [exact Still|].
  exact (use_registration _ _ _ _ _ _ _ _ _ _ _ _ _ _ op _ _ _ _
    _ _ _ _ _ _ _ _ _ _ Steps At Here (proj1 Still) Read Small Prim OK X Y).
Qed.

(* The marked call, both of its continuations and the first call of
   define_division. The replacement affects only the projected Builder,
   preserving the held buffers and the just-copied local term. *)
Definition bound_response i origin pre base sigma own held M f ix a b h K index key frame t ty factors
    kind cur conversion result yes no rest cont ret op w s x y fuel cq A B method j gq tree dt pending :=
  let v := enc_of_term (Syntax.Prim op w s [x;y]) in
  let pi := table_reply i base in
  let tail := SSeq (division_selection conversion result yes no) rest in
  let run := with_bound a index key frame t ty factors kind cur tail cont ret (at_cell b) f in
  let selected := select_code a index key frame t ty factors (at_cell b) (at_cell f) kind cur
    conversion result yes no (fun env => run_statement kind cur env rest cont) (fun u => Leave (Leave (ret u))) in
  exists k es entry ns tau H d r cl,
    let code := bound_code a ty f k in
    let invoke := at_host i sigma own entry code K in
    let called := (sigma,Running code K (active f ix M)) in
    let after := replaced a cl d entry in
    let returned := response_point (actual i) tau own after k K r 0 in
    let target := (tau, ends k K (State H d) r) in
    let trace := (pre ++ es) ++ ns in
    requests es = [] /\ host_walk (at_host i sigma own held run K) es invoke /\
    through_call i origin pi (pre ++ es) called /\ client_at i invoke called /\
    completed a h (memory (active f ix M)) (S (S (S f))) (State H d) /\
    retained a tree pending b v H /\ through_call i called pi ns target /\
    through_call i origin pi trace target /\ client_at i returned target /\
    client_return i sigma own entry 455 [RLoc (at_cell a);RLoc (at_cell f);RLoc ty] k K ns tau after r /\
    bound_requests (actual i) f w ix (requests ns) r /\
    (match w with
     | 0 => requests ns = [] /\ State H d = active f ix M /\ r = Normal (accepted VUnit)
     | S _ => nested_terms i base sigma entry M f K a k ty ix ns target
     end) /\
    match r with
    | Thrown e => NativeCxxLogic.only_allocation e /\ caused (actual i) ns e
    | Normal value => exists fs saved, requests fs = [] /\
        ((value = accepted VUnit /\
          let final := at_host i tau own saved selected K in
          let z := (tau,Running selected K (State H (S d))) in
          host_walk returned fs final /\ through_call i origin pi (trace ++ fs) z /\
          client_at i final z /\
          division_started i origin (trace ++ fs) base tau own saved H (S d) K
            a b selected factors op w s x y fuel cq A B method j gq tree dt pending) \/
         (exists err, value = rejected err /\ core_error err /\
          let failure := handle_error a index key frame t ty factors kind cur tail cont ret b f d in
          let u := born (VExp RUnit (RClass C_CoreError) false err) (State H d) in
          let final := at_host i tau own saved failure (Automatic d :: K) in
          let z := (tau,Running failure (Automatic d :: K) u) in
          retained a tree pending b v (memory u) /\
          host_walk returned fs final /\ through_call i origin pi (trace ++ fs) z /\
          client_at i final z))
    end.

Lemma run_bound : forall i origin pre base sigma own held M f ix a b h g cs K index key frame t ty factors
    kind cur conversion result yes no rest cont ret op w s x y fuel factor
    cq A B method j gq tree dt pending old gen,
  let v := enc_of_term (Syntax.Prim op w s [x;y]) in
  let pi := table_reply i base in
  let tail := SSeq (division_selection conversion result yes no) rest in
  let run := with_bound a index key frame t ty factors kind cur tail cont ret (at_cell b) f in
  let area := Site (divisions_field a) cq A B method j in
  source i pi origin pre (sigma,Running run K (active f ix M)) ->
  shown i sigma own held run K (active f ix M) ->
  retained a tree pending b v M -> linked area old gq tree dt gen ->
  NativeCxxLogic.below f M -> lookup a M = Some (Cell g (around h cs)) ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> fits_index ix ->
  fetch M factors = Some (VVec (RClass C_Term) [factor]) -> root factors <> a ->
  fetch M (fuel_place a) = Some (enc_fuel fuel) -> (Z.of_nat fuel < 4294967296)%Z ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
  (op = Syntax.OQuot \/ op = Syntax.ORem) ->
  bound_response i origin pre base sigma own held M f ix a b h K index key frame t ty factors
    kind cur conversion result yes no rest cont ret op w s x y fuel cq A B method j gq tree dt pending.
Proof.
  intros * Before Client Keep Link Low Old Ty Apart Fit Factors Other Fuel Small OK X Y Ops.
  pose proof (NativeCxxHeapLogic.lookup_cons_ne a f (Cell 1 (enc_expression [(ix,1%Z)] 0)) M
    (Nat.lt_neq _ _ (Low _ _ Old))) as Lookup. rewrite Old in Lookup.
  pose proof (NativeCxxHeapLogic.fetch_cell _ _ _ _ Lookup) as Builder.
  destruct (paired_bound a index key frame t ty factors kind cur conversion result yes no rest
    cont ret b f K (active f ix M) _ Builder) as (k & Start & Yes & No).
  destruct (Start i sigma own held Client) as (es & entry & Free & Walk & Path & Seen).
  pose proof (course_app _ _ _ _ _ _ _ _ _ _ _ Before (Path pi)) as Invoke.
  destruct (bound_with_terms i base sigma own entry M f K a h cs g k ty w s ix
    Low Old Ty Apart OK Fit Seen) as (ns & tau & [H d] & r & cl & End & Result & Body & Back & Walk455 & Schedule & Nested).
  pose proof (course_app _ _ _ _ _ _ _ _ _ _ _ Invoke (proj1 Body)) as Return.
  assert (Diff : b <> a).
  { intros ->. pose proof (proj1 (proj2 Keep)) as Term.
    rewrite (NativeCxxHeapLogic.fetch_cell _ _ _ _ Old) in Term. discriminate. }
  pose proof (completed_view _ _ _ _ _ _ _ Lookup End) as View.
  pose proof (viewed_retained _ _ _ _ _ _ _ View Diff
    (retained_fresh _ _ _ _ _ _ _ _ Low Keep)) as Still.
  exists k,es,entry,ns,tau,H,d,r,cl.
  split; [exact Free|]. split; [exact Walk|]. split.
  { apply keep_course; [exact Invoke|intros [Bad|Bad]; discriminate]. }
  split; [exact Seen|]. split; [exact End|]. split; [exact Still|]. split; [exact Body|]. split.
  { apply keep_course; [exact Return|destruct r; intros [Bad|Bad]; discriminate]. }
  split; [exact Back|]. split; [exact Walk455|]. split; [exact Schedule|]. split; [exact Nested|].
  destruct r as [value|err]; [|exact Result].
  destruct Result as [->|(err & -> & Error)].
  - destruct (Yes H d i tau own _ Back) as (fs & saved & Cost & Physical & Exit & At).
    pose proof (course_app _ _ _ _ _ _ _ _ _ _ _ Return (Exit pi)) as Steps.
    exists fs,saved. split; [exact Cost|]. left. split; [reflexivity|]. split; [exact Physical|]. split.
    { apply keep_course; [exact Steps|intros [Bad|Bad]; discriminate]. }
    split; [exact At|].
    destruct View as (Away & _ & _ & Current & fields & New).
    cbn [memory] in Away, Current, New.
    assert (Preserve : forall q val, root q <> a -> fetch M q = Some val -> fetch H q = Some val).
    { intros q val Ne Get. rewrite Away by exact Ne.
      rewrite NativeCxxLogic.fetch_there; [exact Get|].
      exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Get Low)). }
    rewrite NativeCxxLogic.fetch_there in Current by exact (Nat.lt_neq _ _ (Low _ _ Old)).
    rewrite Fuel in Current.
    eapply activate_division; [exact Steps|exact At|exact Still|exact Link|exact (Preserve _ _ Other Factors)|
      exact (Preserve _ _ Apart Ty)|exact New|exact Current|exact Small|exact OK|exact X|exact Y|exact Ops].
  - destruct (No H d err Error i tau own _ Back) as (fs & saved & Cost & Physical & Exit & At).
    exists fs,saved. split; [exact Cost|]. right. exists err.
    split; [reflexivity|]. split; [exact Error|]. split.
    + exact (retained_fresh _ _ _ _ _ _ _ _ (running_below _ _ _ _ _ _ _ _ Back) Still).
    + split; [exact Physical|]. split; [|exact At].
      apply keep_course; [eapply course_app; [exact Return|exact (Exit _)]|intros [Bad|Bad]; discriminate].
Qed.

Definition insertion_response i origin pre base sigma own held M f ix a b h K index key frame t ty factors
    kind cur conversion result yes no rest cont ret op w s x y fuel cq A B method j gq tree dt pending :=
  let v := enc_of_term (Syntax.Prim op w s [x;y]) in
  let pi := table_reply i base in
  let tail := SSeq (division_selection conversion result yes no) rest in
  let c := after_variables a index key frame t ty factors kind cur tail cont ret (at_cell b) in
  let initial := at_host i sigma own held c K in
  let F := Automatic f :: K in
  let resume := with_bound a index key frame t ty factors kind cur tail cont ret (at_cell b) f in
  let call := single_call f index resume in
  let called := (sigma,Running call F (starting f M)) in
  exists es entry ns tau cl,
    let invoke := at_host i sigma own entry call F in
    let trace := (pre ++ es) ++ ns in
    requests es = [] /\ host_walk initial es invoke /\
    through_call i origin pi (pre ++ es) called /\ client_at i invoke called /\
    requests ns = [(S (S f),0,row_need T_terms)] /\
    let '(u,r) := single_result i M f ix in
    let target := (tau, ends (fun _ => resume) F u r) in
    let saved := replaced f cl (next u) entry in
    through_call i called pi ns target /\ through_call i origin pi trace target /\
    client_at i (response_point (actual i) tau own saved (fun _ => resume) F r 0) target /\
    client_return i sigma own entry 137 [RLoc (terms f);RLoc index;RVal (V_wide 1)]
      (fun _ => resume) F ns tau saved r /\
    single_table i entry M f index ix ns u r /\
    retained a tree pending b v (memory u) /\
    match r with
    | Thrown e => caused (actual i) ns e
    | Normal _ =>
        bound_response i origin trace base tau own saved M f ix a b h F index key frame t ty factors
          kind cur conversion result yes no rest cont ret op w s x y fuel cq A B method j gq tree dt pending /\
        match w with
        | 0 => True
        | S _ => paired_insertions i origin trace base tau entry M f F a ty index ix ns /\
                 bound_tables i origin trace base tau own entry M f F a ty index ix ns
        end
    end.

(* The successful variable-map return is the only client input. The
   local singleton, both calls of constrain, the restored caller and
   the selection of define_division need no further host witnesses. *)
Theorem after_variable_insert : forall i origin pre base sigma own held M f ix a b h g cs K
    index key frame t ty factors kind cur conversion result yes no rest cont ret
    op w s x y fuel factor cq A B method j gq tree dt pending old gen,
  let v := enc_of_term (Syntax.Prim op w s [x;y]) in
  let pi := table_reply i base in
  let tail := SSeq (division_selection conversion result yes no) rest in
  let c := after_variables a index key frame t ty factors kind cur tail cont ret (at_cell b) in
  let initial := at_host i sigma own held c K in
  let start := (sigma,Running c K (State M f)) in
  let area := Site (divisions_field a) cq A B method j in
  source i pi origin pre start -> client_at i initial start ->
  retained a tree pending b v M -> linked area old gq tree dt gen ->
  lookup a M = Some (Cell g (around h cs)) ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  fetch M index = Some (V_index ix) -> fits_index ix ->
  fetch M factors = Some (VVec (RClass C_Term) [factor]) -> root factors <> a ->
  fetch M (fuel_place a) = Some (enc_fuel fuel) -> (Z.of_nat fuel < 4294967296)%Z ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
  (op = Syntax.OQuot \/ op = Syntax.ORem) ->
  insertion_response i origin pre base sigma own held M f ix a b h K index key frame t ty factors
    kind cur conversion result yes no rest cont ret op w s x y fuel cq A B method j gq tree dt pending.
Proof.
  intros * Before Client Keep Link Old Ty Apart Index Fit Factors Other Fuel Small OK X Y Ops.
  unfold insertion_response. cbv zeta.
  set (F := Automatic f :: K).
  set (resume := with_bound a index key frame t ty factors kind cur tail cont ret (at_cell b) f).
  pose proof (running_below _ _ _ _ _ _ _ _ Client) as Low.
  destruct (paired_single_call a index key frame t ty factors kind cur tail cont ret (at_cell b)
    K M f i sigma own held Client) as (es & entry & Free & Walk & Path & Seen).
  pose proof (course_app _ _ _ _ _ _ _ _ _ _ _ Before (Path pi)) as Invoke.
  pose proof (singleton_projection i base sigma own entry M f F index ix resume Low Index Fit Seen) as Answer.
  pose proof (run_single_table i entry M f index ix Low Index Fit) as Table.
  unfold single_result in Answer, Table |- *.
  destruct (serve (actual i) (S (S f)) 0 (row_need T_terms)) as [err|] eqn:Serve.
  all: destruct Answer as (ns & tau & cl & Cost & Run & Back & Walk137);
    pose proof (course_app _ _ _ _ _ _ _ _ _ _ _ Invoke (proj1 Run)) as Return;
    exists es,entry,ns,tau,cl;
    split; [exact Free|]; split; [exact Walk|]; split;
    [apply keep_course; [exact Invoke|intros [Bad|Bad]; discriminate]|];
    split; [exact Seen|]; split; [exact Cost|]; split; [exact Run|]; split;
    [apply keep_course; [exact Return|intros [Bad|Bad]; discriminate]|];
    split; [exact Back|]; split; [exact Walk137|]; split; [exact (Table ns Cost)|];
    split; [exact (retained_fresh _ _ _ _ _ _ _ _ Low Keep)|].
  - exists (S (S f)),0,(row_need T_terms). split; [apply asked_for; rewrite Cost; now left|exact Serve].
  - pose proof (run_bound i origin ((pre ++ es) ++ ns) base tau own
      (replaced f cl (S (S (S f))) entry) M f ix a b h g cs F index key frame t ty factors
      kind cur conversion result yes no rest cont ret op w s x y fuel factor
      cq A B method j gq tree dt pending old gen
      Return Back Keep Link Low Old Ty Apart Fit Factors Other Fuel Small OK X Y Ops) as Bound.
    split; [exact Bound|]. destruct w as [|w]; [exact I|].
    destruct Bound as (k & path & inside & full & picks & H & d & r & cell &
      Quiet & _ & _ & _ & _ & _ & Body & Whole & Here & Returned & Schedule & Nested & _).
    specialize (Table ns Cost). unfold single_table in Table. cbv zeta in Table.
    rewrite Serve in Table.
    destruct Table as (physical & prior & answer & Steps & _ & Same & _ & _ &
      -> & _ & tree' & Input & Rows & Cells & _).
    split.
    + eapply pair_emplacements; [exact Steps|exact Same|exact Input|exact Cells|exact Rows|
        exact Fit|exact Quiet|exact Whole|exact Body|exact Nested].
    + eapply finish_bound; [exact Steps|exact Same|exact Input|exact Cells|exact Rows|exact Fit|
        exact Quiet|exact Whole|exact Body|exact Here|exact Returned|exact Schedule|exact Nested].
Qed.

Local Abbreviation store := NativeUnrBufferClient.assigned.

Lemma plain_store : forall E own entry M c b p v N,
  tidy E own entry -> client_view own entry = State M c -> tagged own M ->
  own (root p) = false -> assign b M p v = Some N ->
  exists saved, store own b entry p v = Some saved /\ tidy E own saved /\
    client_view own saved = State N c /\ tagged own N.
Proof.
  intros * T View Tags Free Put.
  pose proof (NativeUnrBufferClient.assigned_shows E own b entry p v
    (proj1 T) (or_introl Free)) as Same.
  rewrite View in Same. cbn [memory] in Same. rewrite Put in Same.
  destruct (store own b entry p v) as [saved|] eqn:SetAt; [|discriminate].
  assert (Write : assign b (memory (client_view own entry)) p v = Some N) by (rewrite View; exact Put).
  destruct (NativeUnrBufferHost.tidy_assigned _ _ _ _ _ _ _ N T Free SetAt Write) as (New & End).
  rewrite View in New. exists saved. split; [reflexivity|]. split; [exact End|].
  split; [exact New|exact (NativeUnrBufferTags.tagged_assign _ _ _ _ _ _ Tags Free Put)].
Qed.

Definition variable_writes own entry saved a addr t kv ix :=
  saved = entry \/ exists moved j,
    store own false entry (at_cell addr) (moved_from kv) = Some moved /\
    store own true moved (vars a) (map_value T_variables (insert_at j (kv,V_index ix) (rows t))) = Some saved.

Lemma record_client : forall E own entry M c a addr t kv ix N f fields,
  tidy E own entry -> client_view own entry = State M c -> tagged own M ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M (at_cell addr) = Some (VObj C_TypedTerm kv) ->
  recorded a addr t (VObj C_TypedTerm kv) ix M N -> c <= f ->
  exists saved, variable_writes own entry saved a addr t (VObj C_TypedTerm kv) ix /\
    tidy E own (at_clock saved f) /\ client_view own (at_clock saved f) = State N f /\ tagged own N.
Proof.
  intros * T View Tags Builder Key Put Time.
  assert (Write : exists saved,
    variable_writes own entry saved a addr t (VObj C_TypedTerm kv) ix /\
    tidy E own saved /\ client_view own saved = State N c /\ tagged own N).
  { destruct Put as [->|(P & j & Move & SetAt)].
    - exists entry. split; [now left|exact (conj T (conj View Tags))].
    - assert (Free : own a = false).
      { pose proof (reads_value _ _ _ _ Tags Builder ltac:(intros; discriminate)) as Plain.
        change (own a && true = false) in Plain. now rewrite andb_true_r in Plain. }
      assert (Other : own addr = false).
      { pose proof (reads_value _ _ _ _ Tags Key ltac:(intros; discriminate)) as Plain.
        change (own addr && true = false) in Plain. now rewrite andb_true_r in Plain. }
      destruct (plain_store _ _ _ _ _ false (at_cell addr) _ _ T View Tags Other Move)
        as (moved & First & T' & View' & Tags').
      destruct (plain_store _ _ _ _ _ true (vars a) _ _ T' View' Tags' Free SetAt)
        as (saved & Second & Done).
      exists saved. split; [right; exists moved,j; now split|exact Done]. }
  destruct Write as (saved & Change & Ready & Same & Marked).
  destruct (digits_preserve saved (f-c)) as (_ & End & Last).
  specialize (End E own Ready). specialize (Last own). rewrite digits_store in End, Last.
  assert (Clock : next (client saved) + (f-c) = f).
  { rewrite <- (NativeUnrBufferHost.view_next own saved), Same. cbn [next]. lia. }
  rewrite Clock in End, Last. rewrite Same in Last.
  exists saved. exact (conj Change (conj End (conj Last Marked))).
Qed.

(* variables_.emplace uses Arrange, so the first machine pick is
   consumed. The singleton's Choose step instead advances its clock. *)
Lemma arrange_client : forall i sigma own h k K s,
  let c := Arrange k in let next := k (sigma 0) in let picks n := sigma (S n) in
  shown i sigma own h c K s ->
  NativeUnrBufferEndpoint.stepP (at_host i sigma own h c K) =
    Some (Action Control,at_host i picks own h next K) /\
  (forall r, stepping i r (sigma,Running c K s) = Some (Action Control,(picks,Running next K s))) /\
  shown i picks own h next K s.
Proof.
  intros * ((_ & Seen) & (G & Lead & Accounts & Tags) & _).
  split; [reflexivity|]. split; [reflexivity|].
  cbn [snd] in Seen. inversion Seen as [cmd L held entry T| | |]; subst.
  split; [split; [reflexivity|constructor; exact T]|]. split; [|exact I].
  eexists. split; [exact (NativeUnrBufferJoin.LedNext _ _ _ (reply_at (actual i) 0) _ _ Lead eq_refl)|].
  split; [apply NativeUnrBufferSteps.accounts_step; [exact Accounts|exact I]|exact Tags].
Qed.

Lemma variable_client : forall i sigma own h a index key frame t ty factors kind cur tail cont ret q K s,
  let c := term_live a index key frame t ty factors (variable_tail kind cur tail cont) ret q in
  let next := after_variables a index key frame t ty factors kind cur tail cont ret q in
  let call := vars_call a index key next in let picks n := sigma (S n) in
  shown i sigma own h c K s ->
  NativeUnrBufferEndpoint.stepP (at_host i sigma own h c K) =
    Some (Action Control,at_host i picks own h call K) /\
  (forall r, stepping i r (sigma,Running c K s) = Some (Action Control,(picks,Running call K s))) /\
  shown i picks own h call K s.
Proof.
  intros * Client.
  assert (Head : exists k, c = Arrange k /\ k (sigma 0) = call).
  { eexists. split; [reflexivity|]. cbv beta.
    assert (Mark : NativeUnrMarks.table_here NativeUnrRun.kernel_marks division_scope
       (EId "variables_" []) = true) by (vm_compute; reflexivity).
    rewrite Mark.
    normalize_pair. }
  destruct Head as (k & Start & Eq). rewrite Start in Client |- *. rewrite <- Eq.
  exact (arrange_client _ _ _ _ _ _ _ Client).
Qed.

Local Abbreviation table_in := NativeUnrTableSites.table_in.
Local Abbreviation table_clock := NativeUnrTableQuestions.table_clock.
Local Abbreviation outside := NativeUnrTableTurns.outside.

(* The successful local copy in registration_input supplies this initial
   client. Keep the actual variable-table search and its fresh turn
   policy. Both roots written by emplace are still ordinary caller cells. *)
Theorem registration_from_copy : forall i origin pre base sigma own held M b K a idx addr frame t ty factors
    kind cur conversion result yes no rest cont ret ix h g cs w s op x y factor fuel
    cq A B method j gq tree dt gen pending C D m action part slot_id root_id vars_tree vt resume stack,
  let u := Syntax.Prim op w s [x;y] in
  let v := enc_of_term u in
  let index := at_cell idx in let key := at_cell addr in let kv := enc_typed w s u in
  let tail := SSeq (division_selection conversion result yes no) rest in
  let live := term_live a index key frame t ty factors (variable_tail kind cur tail cont) ret in
  let initial := (sigma,Running (Begin v live) K (State M b)) in
  let first := at_host i sigma own held (Begin v live) K in
  let area := Site (divisions_field a) cq A B method j in
  source i (table_reply i base) origin pre initial -> client_at i first initial ->
  linked area held gq tree dt gen -> registered a tree M (S pending) ->
  lookup a M = Some (Cell g (around h cs)) ->
  fetch M key = Some kv -> fetch M index = Some (V_index ix) -> fits_index ix ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> root ty <> addr ->
  fetch M factors = Some (VVec (RClass C_Term) [factor]) -> root factors <> a -> root factors <> addr ->
  fetch M (fuel_place a) = Some (enc_fuel fuel) -> (Z.of_nat fuel < 4294967296)%Z ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
  (op = Syntax.OQuot \/ op = Syntax.ORem) ->
  table_in D slot_id root_id vars_tree -> (depth vars_tree < 2 ^ 28)%Z ->
  rows vars_tree = map var_row vt -> every Keys.key_fits (map key_of vt) ->
  fetch M (vars a) = Some (map_value T_variables (rows vars_tree)) ->
  let p := vars a in let c := S b in let L := (b,Cell 0 v) :: M in
  let F := Automatic b :: K in let picks n := sigma (S n) in
  let after := after_variables a index key frame t ty factors kind cur tail cont ret (at_cell b) in
  let entry := NativeUnrBufferClient.declared v held in let call := vars_call a index key after in
  let start := (picks,Running call F (State L c)) in
  let before := [BeginCell v;Action Control] in let prefix := pre ++ before in
  let ks := Auto key in let vs := Auto index in
  let host := HStore (State C c) (State L c) (State D m) action part in
  let enter := TRunning (TCall false T_variables 137
    [HLoc (Slot (at_cell slot_id)); HMove ks; HLoc vs] resume) stack host in
  exists vg marks stop earlier notes res d policy qs last extra N f r es tau saved,
    let search := search_trace (actual i) L (List.length (cells vars_tree)) p key vg c qs last d in
    let returned := (tau, ends (fun _ : rv => after) F (State N f) r) in
    let response := response_point (actual i) tau own (at_clock saved f) (fun _ => after) F r 0 in
    let trace := prefix ++ es in
    NativeUnrTableInsertCalls.insert_stop (actual i) T_variables L c D m action part ks (eq (Some kv))
      slot_id root_id vars_tree (HMove ks) (HLoc vs) TReturn (TCaller resume :: stack) marks stop /\
    picked_walk (actual i) ks vars_tree L p key vg c enter marks stop /\
    marks = earlier ++ noting notes /\ search_result ks (eq (Some kv)) vars_tree earlier res /\
    (notes = [] /\ table_clock stop = Some d \/ exists ds denial, notes = [Acquired d ds denial]) /\
    map_at T_variables (rows vars_tree) vg (State L c) p /\
    fetch L key = Some kv /\ fetch L index = Some (V_index ix) /\
    taken_script (actual i) policy L (List.length (cells vars_tree)) p key vg c qs last d /\
    variable_turns (actual i) policy L key vars_tree kv res d f /\
    (exists body, es = Action Control :: body /\
      source i (table_reply i policy)
        (picks,Running (NativeUnrRun.kernel_enter 137 [RLoc p;RMove key;RLoc index]) [] (State L c)) body
        (tau,Stopped (NativeUnrTableStack.returned (State N f) r))) /\
    script ks (cells vars_tree) earlier qs last /\ outside c f base policy /\
    host_walk first before (at_host i picks own entry call F) /\
    through_call i origin (table_reply i policy) prefix start /\
    client_at i (at_host i picks own entry call F) start /\
    request_suffix search extra (requests es) /\ NativeUnrTableStack.charged (actual i) r (requests es) /\
    variable_result (actual i) L a addr vars_tree kv ix vg res d extra N f r /\
    variable_writes own entry saved a addr vars_tree kv ix /\
    variable_count a vars_tree M N /\ retained a tree pending b v N /\
    through_call i start (table_reply i policy) es returned /\
    through_call i origin (table_reply i policy) trace returned /\ client_at i response returned /\
    match r with
    | Thrown e => storage_failure e = true -> caused (actual i) es e
    | Normal _ => exists g' h', lookup a N = Some (Cell g' (around h' cs)) /\
        insertion_response i origin trace policy tau own (at_clock saved f) N f ix a b h' F
          index key frame t ty factors kind cur conversion result yes no rest cont ret
          op w s x y fuel cq A B method j gq tree dt pending
    end.
Proof.
  intros * Prior Client Link Count Old Read Index Fit Ty Apart TKey Factors Other FKey Fuel Small
    OK X Y Ops Table Depth Rows Fitted Vars p c L F picks after entry call start before prefix ks vs host enter.
  pose proof (running_below _ _ _ _ _ _ _ _ Client) as Bound.
  pose proof (Bound _ _ Old) as Low.
  assert (Builder : exists fields, fetch M (at_cell a) = Some (VObj C_Builder fields)).
  { eexists. exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Old). }
  destruct Builder as (fields & Builder).
  destruct (declares_cell _ _ _ _ _ _ _ _ _ Client) as (Step & BeginStep & Seen).
  destruct (variable_client i sigma own entry a index key frame t ty factors kind cur tail cont ret
    (at_cell b) F (State L c) Seen) as (Arranged & Shift & Placed).
  pose proof (running_below _ _ _ _ _ _ _ _ Seen) as Below.
  assert (Safe : forall q val, fetch M q = Some val -> fetch L q = Some val).
  { intros q val Get. unfold L. rewrite NativeCxxLogic.fetch_there; [exact Get|].
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Get Bound)). }
  pose proof (Safe _ _ Builder) as Have.
  pose proof (Safe _ _ Read) as Key.
  pose proof (Safe _ _ Index) as Ix.
  pose proof (projected_view i sigma (fun _ => Begin v live) K own held M b (Normal (RVal VUnit)) Client) as View.
  assert (Tidy : tidy (actual i) own held).
  { destruct Client as ([_ Sh] & _). cbn [first initial snd] in Sh. inversion Sh. assumption. }
  pose proof (linked_view _ _ _ _ _ _ _ _ _ Link Tidy View) as Map.
  assert (Keep : retained a tree pending b v L).
  { split; [exact (registered_fresh _ _ _ _ _ _ Low Count)|]. split.
    - exact (NativeCxxLogic.fetch_here _ _ _ [] _).
    - exact (Safe _ _ (map_fetch _ _ _ _ _ Map)). }
  destruct (NativeUnrTableStable.current_map T_variables (rows vars_tree) (State L c) p eq_refl)
    as [[vg Located]|Gone]; [|exact (False_rect _ (Gone (Safe _ _ Vars)))].
  assert (Fits : Keys.key_fits (w,s,u)).
  { pose proof (Keys.int_ty_ok_width _ _ OK) as Width.
    split; [exact Width|]. cbn [u NativeKernelTrees.term_fits every List.length].
    split; [exact Width|]. split; [vm_compute; reflexivity|exact (conj X (conj Y I))]. }
  destruct (variable_search (actual i) C L c D m action part slot_id root_id vars_tree vt w s u
    a addr index vg resume stack Table Depth Rows Fitted Fits Below Key Located)
    as (marks & stop & End & Walk & earlier & notes & res & d & Split & Result & Done & Search).
  destruct (variables_policy (actual i) L c a addr idx ix fields w s u vars_tree vg ks
    (eq (Some kv)) earlier res d base Have Key Ix Fit Located Result Search)
    as (policy & qs & last & extra & N & f & r & Out & Le & Script & Taken & Quiet & Change & Paid & Run).
  pose proof (result_writes _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change) as Put.
  rewrite <- (reply_table i policy) in Run.
  pose proof (NativeUnrTableStack.invoke_body _ _ _ _ _ _ _ _ _ (Run Return [])) as Lead.
  destruct (leads_course _ _ _ _ _ Lead picks) as (ns & tau & BodyRun & Cost).
  destruct (scheduled_invocation _ _ _ _ _ _ _ _ _ _ BodyRun (fun _ => after) F) as [Invoke Restore].
  set (es := Action Control :: ns).
  destruct (entering _ _ _ _ _ _ _ _ _ _ Placed) as (T & Same & Tags & G & Led & Accounts).
  destruct (record_client _ _ _ _ _ _ _ _ _ _ _ _ _ T Same Tags Have Key Put Le)
    as (saved & Written & Ready & New & Marked).
  pose proof (returning _ _ _ _ _ _ _ _ _ Ready New Marked (Restore own G Led Accounts)) as Back.
  assert (Reached : source i (table_reply i policy) origin prefix start).
  { eapply course_app.
    - eapply (proj2 (proj2 (course_interval _ _ _ _ _ Prior ltac:(intros [Bad|Bad]; discriminate)))).
      intros z [_ Z]. unfold table_reply,reply_at. cbn [NativeCxxOrderBridge.turning turn].
      rewrite Out; [reflexivity|left; change (z < b) in Z; unfold c; lia].
    - econstructor; [exact (BeginStep _)|]. econstructor; [exact (Shift _)|constructor]. }
  pose proof (course_app _ _ _ _ _ _ _ _ _ _ _ Reached (proj1 Invoke)) as Return.
  destruct (recording_keeps _ _ _ _ _ _ b _ _ _ _ _ _ f _ pending _ Put Below Le Have Key Ix Keep)
    as (_ & _ & _ & Stored).
  exists vg,marks,stop,earlier,notes,res,d,policy,qs,last,extra,N,f,r,es,tau,saved.
  split; [exact End|]. split; [exact Walk|]. split; [exact Split|]. split; [exact Result|].
  split; [exact Done|]. split; [exact Located|]. split; [exact Key|]. split; [exact Ix|].
  split; [exact Taken|]. split; [exact Quiet|]. split; [exists ns; exact (conj eq_refl BodyRun)|].
  split; [exact Script|]. split; [exact Out|]. split.
  { econstructor; [exact Step|]. econstructor; [exact Arranged|constructor]. }
  split; [apply keep_course; [exact Reached|intros [Bad|Bad]; discriminate]|].
  split; [exact Placed|]. split; [exact Cost|]. split; [exact (Paid _ Cost)|].
  split; [exact Change|]. split; [exact Written|]. split.
  { destruct (recorded_count _ _ _ _ _ _ _ _ _ Put Below Have Key (Safe _ _ Vars))
      as (rs & Next & Len & Transfer).
    exists rs. split; [exact Next|]. split; [exact Len|].
    intros tree' k Rows' Before. apply (Transfer _ _ Rows').
    exact (registered_fresh _ _ _ _ _ _ Low Before). }
  split; [exact Stored|]. split; [exact Invoke|]. split.
  { apply keep_course; [exact Return|destruct r; intros [Bad|Bad]; discriminate]. }
  split; [exact Back|].
  destruct r as [value|err].
  2: { intros Storage. destruct (Paid _ Cost err eq_refl Storage) as (clock & j' & ns' & In & Sv).
       exists clock,j',ns'. exact (conj (asked_for _ _ _ _ In) Sv). }
  assert (Body : source i (table_reply i policy) (sigma,Running (live (at_cell b)) F (State L c))
           (Action Control :: es) (tau,Running after F (State N f))).
  { econstructor; [exact (Shift _)|exact (proj1 Invoke)]. }
  destruct (recorded_arguments i (table_reply i policy) sigma own held v live K M b a addr idx g h cs
    _ ix vars_tree vg res d extra N f (Normal value) _ tau (fun _ => after)
    Client Old Read Index Change Body) as (_ & (g' & h' & Now) & Still & Current & Preserve).
  exists g',h'. split; [exact Now|]. rewrite Fuel in Current.
  eapply after_variable_insert; [exact Return|exact Back|exact Stored|exact Link|exact Now|
    exact (Preserve _ _ Apart TKey Ty)|exact Apart|exact Still|exact Fit|
    exact (Preserve _ _ Other FKey Factors)|exact Other|exact Current|exact Small|
    exact OK|exact X|exact Y|exact Ops].
Qed.

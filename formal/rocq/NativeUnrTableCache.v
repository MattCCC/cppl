(* Builder::value tests the actual iterator returned by the typed lookup.
   On a hit the mapped Expression is copied, leaving its keys and owner in
   the cache. *)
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
From CppL Require NativeUnrTablePathRepeat NativeKernelSubtractDiagnostic NativeKernelCells.
From CppL Require Import NativeUnrTableSubtractText NativeUnrTableSubtractCopy NativeUnrTableQueries
  NativeUnrTableIterators NativeUnrTableBuildEmpty NativeUnrTablePathRecurse NativeUnrTablePathFind
  NativeUnrTableIndexGuard NativeUnrTableRegistrationOwnership.
From CppL Require NativeUnrTableCombination.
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
Local Abbreviation marks := NativeUnrRun.kernel_marks.

Definition cache_test :=
  SIf false
    (SDecl (TyConst TyAuto) "cached"
      (IEq (ECall (EMember (EId "values_" []) "find") [EId "key" []])))
    (CExpr (EBin BNe (EId "cached" []) (ECall (EMember (EId "values_" []) "end") [])))
    (SBlock (SReturn (Some (EArrow (EId "cached" []) "second")))) SSkip.
Definition cache_body := Eval vm_compute in
  match kernel_function 440 with
  | Some f => match fn_body f with
    | Some (SBlock (SSeq _ (SSeq _ (SSeq _ (SSeq _ (SSeq _ rest)))))) => rest
    | _ => SSkip end
  | _ => SSkip end.
Definition cache_tail := Eval vm_compute in match cache_body with SSeq _ s => s | _ => SSkip end.
Lemma cache_site : cache_body = SSeq cache_test cache_tail.
Proof. reflexivity. Qed.

Definition cache_env a ty term frame norm key ft nt :=
  [("key",LObj (RClass C_TypedTerm) (at_cell key)); ("normalized",LObj nt norm);
   ("frame",LObj ft frame);("type",LRef (RClass C_IntType) ty);
   ("term",LRef (RClass C_Term) term); ("this",LRef RAny (at_cell a))].
Definition cache_cmd env ret :=
  run_statement subtract_kind None env cache_body (fun _ => done CNext) ret.
Definition cache_missing env ret :=
  run_statement subtract_kind None env cache_tail (fun _ => done CNext) ret.
Definition cache_resume env ret := resolver (cache_cmd env ret).
Definition cache_find a key k := Invoke 135 [RLoc (values_field a); RLoc (at_cell key)] k.
Definition cache_end a k := Invoke 134 [RLoc (values_field a)] k.

Lemma cache_mark : NativeUnrMarks.table_here marks division_scope (EId "values_" []) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma cache_arrow : NativeUnrMarks.iterator_here marks division_scope (EId "cached" []) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma follows_cache : NativeUnrMarks.table_entry marks NativeUnrMarks.Follows
  (NativeUnrSource.forms []) = Some 124%positive.
Proof. vm_compute. reflexivity. Qed.
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.iterator_here NativeUnrMarks.table_entry.

Lemma enter_cache : forall a ty term frame norm key ft nt ret,
  let env := cache_env a ty term frame norm key ft nt in
  cache_cmd env ret = cache_find a key (cache_resume env ret).
Proof.
  intros. unfold cache_resume.
  lazymatch goal with |- ?c = _ => let hd := eval hnf in c in change c with hd end.
  rewrite cache_mark.
  lazymatch goal with |- ?c = _ => let hd := eval hnf in c in change c with hd end.
  rewrite NativeUnrTableDispatch.find_entry. reflexivity.
Qed.

Definition cached_value a g ix := VIter (stamped g (values_field a)) ix.
Definition cache_memory M (c : nat) a g ix := (c,Cell 0 (cached_value a g ix)) :: M.
Definition cache_clock M c a g ix := State (cache_memory M c a g ix) (S (S c)).
Definition cached_arrow c k := Invoke 124 [RLoc (at_cell c)] k.
Definition reads_cached (ret : control -> command) (k : rv -> command) :=
  forall selected, exists load, k (RLoc selected) = Load (NativeCxxValue.member selected F_second) load /\
    forall rs x, load (enc_expression rs x) =
      copy (enc_expression rs x) (fun v =>
        initialize kernel_layout (RExp (RClass C_Expression) (RClass C_CoreError)) v (fun out => Leave (ret (CReturn (RVal out))))).

Local Lemma remember_recording : forall E k K s rs z,
  recording E rs (Running (k (memory s)) K s) z ->
  recording E rs (Running (Remember k) K s) z.
Proof.
  intros * Tail. refine (seen_crossing ask_event write_event _ _ (Action Access) _ _ _ _ _ Tail);
    [split; [reflexivity|intros; exact (conj I eq_refl)]|intros; reflexivity].
Qed.

Lemma cache_branch_observed : forall E a ty term frame norm key ft nt ret M c K rs g ix,
  let env := cache_env a ty term frame norm key ft nt in
  let top := Automatic c :: K in let s := cache_clock M c a g ix in
  map_at T_values rs g (State M c) (values_field a) -> a < c ->
  exists k,
    recording E [] (Running (cache_resume env ret (RVal (cached_value a g ix))) K (State M c))
      (Running (cache_end a k) top s) /\
    let cmd := k (RVal (cached_value a g (List.length rs))) in
    if Nat.eqb ix (List.length rs)
    then passage E [] (Running cmd top s) (Running (cache_missing env ret) K (State M (S (S c))))
    else exists next, passage E [] (Running cmd top s) (Running (cached_arrow c next) top s) /\
      reads_cached ret next.
Proof.
  intros * Map Bound. unfold cache_resume.
  eexists. split.
  - lazymatch goal with |- context [resolver ?cmd] =>
      let hd := eval hnf in cmd in change cmd with hd end.
    rewrite cache_mark. expose_source. rewrite NativeUnrTableDispatch.find_entry.
    expose_source. apply (seen_pass_begin ask_event write_event). expose_source. apply (seen_pass_order ask_event write_event). intro ticket. binary_arguments.
    expose_source. apply remember_recording. expose_source. rewrite cache_mark. expose_source.
    assert (Past : NativeUnrMarks.table_entry marks (NativeUnrMarks.Calls "end")
      (NativeUnrSource.forms []) = Some 134%positive)
      by exact (proj1 (proj2 (proj2 (proj2 range_marks)))).
    rewrite Past. apply (seen_resting ask_event write_event).
  - cbv zeta. destruct (Nat.eqb ix (List.length rs)) eqn:Test; [|eexists; split].
    1,2: expose_source; apply pass_unchanged; [reflexivity|].
    1,2: expose_source; eapply pass_load;
        [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
    1,2: expose_source; eapply pass_peek;
        [unfold s,cache_clock,cache_memory; cbn [memory]; rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Bound);
          exact (map_fetch _ _ _ _ _ (map_stamped _ _ _ _ _ Map))|reflexivity|].
    1,2: expose_source; eapply pass_peek;
        [unfold s,cache_clock,cache_memory; cbn [memory]; rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Bound);
          exact (map_fetch _ _ _ _ _ (map_stamped _ _ _ _ _ Map))|reflexivity|].
    1,2: expose_source; rewrite NativeKernelCells.same_place_refl; expose_source; rewrite Test; expose_source.
    + apply pass_leave. apply resting.
    + rewrite cache_arrow. expose_source. rewrite follows_cache. apply resting.
    + intro selected. eexists. split; [reflexivity|]. intros. reflexivity.
Qed.

Lemma cache_branch : forall E a ty term frame norm key ft nt ret M c K rs g ix,
  let env := cache_env a ty term frame norm key ft nt in
  let top := Automatic c :: K in let s := cache_clock M c a g ix in
  map_at T_values rs g (State M c) (values_field a) -> a < c ->
  exists k,
    passage E [] (Running (cache_resume env ret (RVal (cached_value a g ix))) K (State M c))
      (Running (cache_end a k) top s) /\
    let cmd := k (RVal (cached_value a g (List.length rs))) in
    if Nat.eqb ix (List.length rs)
    then passage E [] (Running cmd top s) (Running (cache_missing env ret) K (State M (S (S c))))
    else exists next, passage E [] (Running cmd top s) (Running (cached_arrow c next) top s) /\
      reads_cached ret next.
Proof.
  intros * Map Bound.
  destruct (cache_branch_observed E a ty term frame norm key ft nt ret M c K rs g ix Map Bound)
    as (k & Start & Branch).
  exists k. split;[exact (recording_cost _ _ _ _ Start)|exact Branch].
Qed.

Definition cache_result E n rs x : ending control :=
  match copy_refusal E n rs x with
  | Some e => Thrown e | None => Normal (CReturn (successful rs x)) end.
Lemma cache_return : forall E M n c cl selected k ret K name rs x,
  reads_cached ret k ->
  fetch ((c,cl)::M) selected = Some (VPair name (enc_expression rs x)) ->
  passage E (copy_questions n rs x)
    (Running (k (RLoc selected)) (Automatic c :: K) (State ((c,cl)::M) n))
    (step_finish ret K (State M (copied_clock n rs x)) (cache_result E n rs x)).
Proof.
  intros * Read Row. destruct (Read selected) as (load & Next & To). rewrite Next.
  eapply pass_load; [exact (NativeCxxLogic.fetch_member _ _ F_second _ _ Row eq_refl)|reflexivity|reflexivity|].
  rewrite To. unfold cache_result,copy_refusal,copied_clock,copy_questions.
  unfold copy at 1. rewrite expression_copies. destruct (owns_storage (enc_expression rs x)).
  - apply pass_acquire. cbn [next]. destruct (serve E n 0 _); [apply pass_drop; apply resting|].
    expose_source. apply pass_leave. apply resting.
  - expose_source. apply pass_leave. apply resting.
Qed.

Lemma cache_checked : forall i u sigma own a ty term frame norm key ft nt ret K M c rs g ix
    B m cq gq t (A : state) (op : nat) (j : nat),
  let env := cache_env a ty term frame norm key ft nt in
  let top := Automatic c :: K in let s := cache_clock M c a g ix in
  let cmd := cache_resume env ret (RVal (cached_value a g ix)) in
  map_at T_values rs g (State M c) (values_field a) -> a < c ->
  table_in B cq gq t -> values_kept B t rs -> NativeCxxLogic.below m B ->
  if Nat.eqb ix (List.length (cells t)) then
    reads_to i u sigma own cmd K (State M c) (cache_missing env ret) K (State M (S (S c)))
  else forall node, nth_error (cells t) ix = Some node ->
    exists k, reads_cached ret k /\
      reads_to i u sigma own cmd K (State M c)
        (k (RLoc (NativeUnrSource.row_at (stamped g (values_field a)) ix))) top s.
Proof.
  intros i u sigma own a ty term frame norm key ft nt ret K M c rs g ix B m cq gq t A op j env top s cmd Map Bound Table Kept Low.
  pose proof (shown_length _ _ _ _ (proj1 Kept)) as Len.
  pose proof (fresh_map _ _ _ _ _ (values_field a) c (Cell 0 (cached_value a g ix)) (S (S c))
    (Nat.lt_neq _ _ Bound) Map) as Fresh.
  destruct (cache_branch (actual i) a ty term frame norm key ft nt ret M c K rs g ix Map Bound)
    as (k & Start & Branch).
  assert (To : reads_to i u sigma own cmd K (State M c)
      (k (RVal (cached_value a g (List.length rs)))) top s).
  { eapply reads_join; [apply reads_client; exact Start|].
    cbv beta delta [reads_to]. intros origin target h At.
    destruct (query_segment i u sigma T_values rs g (values_field a) (cache_memory M c a g ix)
      (S (S c)) 134 t cq gq A B m op j k top own h
      (or_intror (or_intror eq_refl)) Len Fresh Table At)
      as (events & es & Walk & _ & Free & No & Run & Linked).
    unfold target. rewrite Len. exists es,events,(at_clock h (S (S c))).
    split; [exact (physical_member _ _ _ _ _ Walk)|]. exact (conj No (conj Free (conj Run Linked))). }
  cbv zeta in Branch. rewrite <- Len. destruct (Nat.eqb ix (List.length rs)).
  - eapply reads_join; [exact To|now apply reads_client].
  - intros node AtNode. destruct Branch as (next & Path & Get).
    exists next. split; [exact Get|]. eapply reads_join; [exact To|].
    eapply reads_join; [apply reads_client; exact Path|].
    cbv beta delta [reads_to]. intros origin target h At.
    destruct (iterator_segment i u sigma T_values rs g (values_field a) (cache_memory M c a g ix)
      (S (S c)) 124 t cq gq A B m op j next top own h (at_cell c) ix node
      (or_intror (or_introl eq_refl)) Len Fresh Low Table AtNode
      (fun _ => NativeCxxLogic.fetch_here _ _ _ [] _) At)
      as (events & es & Walk & _ & Free & No & Run & Linked).
    exists es,events,(at_clock h (S (S c))).
    split; [exact (physical_member _ _ _ _ _ Walk)|]. exact (conj No (conj Free (conj Run Linked))).
Qed.

Definition cache_store M d a g ix B m op j :=
  let locals := cache_clock M d a g ix in
  HStore locals locals (State B (S m)) op j.
Definition mapped node :=
  Slot (NativeCxxValue.member (NativeCxxValue.member (at_cell node) s_row) F_second).
Lemma cache_selected : forall E M d a g ix B m op j node name te ys x,
  a < d -> NativeCxxLogic.below m B ->
  holds_terms B te ys ->
  fetch B (NativeCxxValue.member (at_cell node) s_row) = Some (VPair name (expression_at te x)) ->
  fetch M (NativeUnrSource.row_at (stamped g (values_field a)) ix) = Some (VPair name (enc_expression ys x)) ->
  let D := cache_store M d a g ix B m op j in
  (exists final, copied_to E D (mapped node) te ys x final) /\
  forall k ret K, reads_cached ret k ->
    let cmd := k (RLoc (NativeUnrSource.row_at (stamped g (values_field a)) ix)) in
    let r := cache_result E (S (S d)) ys x in
    let out := State M (copied_clock (S (S d)) ys x) in
    charged E r (copy_questions (S (S d)) ys x) /\
    passage E (copy_questions (S (S d)) ys x)
      (Running cmd (Automatic d :: K) (cache_clock M d a g ix))
      (ends (NativeUnrTableCombination.sum_resumed ret r) K out (NativeUnrTableCombination.sum_reply r)).
Proof.
  intros * Bound Low Held Node Row D. split.
  - apply copy_result.
    + exact (NativeCxxLogic.fetch_member _ _ F_second _ _ Node eq_refl).
    + exact Held.
    + exact (NativeCxxLogic.below_later _ (S m) _ Low (Nat.le_succ_diag_r _)).
  - intros k ret K Read cmd r out. split.
    + unfold r,cache_result,copy_refusal,copy_questions. destruct (owns_storage (enc_expression ys x)).
      * destruct (serve E (S (S d)) 0 _) as [e|] eqn:Serve; [|intros e Bad; discriminate].
        intros err Eq _. injection Eq as <-. do 3 eexists. split; [left; reflexivity|exact Serve].
      * intros e Bad. discriminate.
    + assert (Seen : fetch (cache_memory M d a g ix)
        (NativeUnrSource.row_at (stamped g (values_field a)) ix) = Some (VPair name (enc_expression ys x))).
      { unfold cache_memory. rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Bound). exact Row. }
      pose proof (cache_return E M (S (S d)) d _ _ k ret K name ys x Read Seen) as Steps.
      fold r in Steps. destruct r; exact Steps.
Qed.

Definition cache_continue env ret c :=
  match c with CNext => cache_missing env ret | _ => ret c end.

(* Continue at the real polynomial read on a miss. On a hit the copy
   starts at the selected physical node, after the cursor has been read. *)
Definition decision E M a g B m op j t d (res : ending (nat * bool)) n r :=
  match res with
  | Thrown e => n = d /\ r = Thrown e
  | Normal (_,false) => n = S (S d) /\ r = Normal CNext
  | Normal (ix,true) =>
      exists node name te ys x final,
        nth_error (cells t) ix = Some node /\
        fetch B (NativeCxxValue.member (at_cell node) s_row) = Some (VPair name (expression_at te x)) /\
        fetch M (NativeUnrSource.row_at (stamped g (values_field a)) ix) = Some (VPair name (enc_expression ys x)) /\
        holds_terms B te ys /\
        copied_to E (cache_store M d a g ix B m op j) (mapped node) te ys x final /\
        n = copied_clock (S (S d)) ys x /\ r = cache_result E (S (S d)) ys x
  end.

From CppL Require NativeUnrTableBuildCacheModel NativeUnrTableRegistrationNext
  NativeKernelLinearValue NativeKernelLinearConstraints Linear.

Definition cache_read St w s v result :=
  match result with
  | Normal CNext => Linear.find_value (Linear.svalues St) w s v = None
  | Normal (CReturn answer) =>
      exists ys z e, answer = successful ys z /\
        Linear.find_value (Linear.svalues St) w s v = Some e /\
        expr_same ys z e /\ rows_fit ys /\ fits_wide z
  | Thrown _ => True
  | _ => False
  end.

Lemma read_position : forall E M c a g B m op j t d res n result
    ds L G budget St rs w s v,
  NativeKernelLinear.builder_at M a ds L G budget St ->
  values_kept B t rs -> map_at T_values rs g (State M c) (values_field a) ->
  NativeKernelLinearValues.key_fits (w,s,v) ->
  (exists ks ms, search_result ks (eq (Some (enc_typed w s v))) t ms res /\
    Forall NativeUnrTableRegistrationNext.typed_mark ms) ->
  decision E M a g B m op j t d res n result ->
  cache_read St w s v result.
Proof.
  intros * Builder [Shown _] Map Fit (ks & ms & Search & Typed) Case.
  destruct (NativeKernelLinearValues.builder_at_parts _ _ _ _ _ _ _ Builder)
    as (gen & pc & pl & lv & hints & vt & xt & dt & rt & At & Parts & Keep).
  assert (Names : rs = map value_row xt).
  { pose proof (map_fetch _ _ _ _ _ Map) as Read. cbn [memory] in Read.
    unfold fetch in Read. change (root (values_field a)) with a in Read. rewrite At in Read.
    change (Some (map_value T_values (map value_row xt)) =
            Some (map_value T_values rs)) in Read.
    injection Read as Eq. exact (eq_sym Eq). }
  destruct Parts as (_ & _ & Order & _ & _ & _ & Tables & _).
  assert (Keys : map fst (rows t) = map NativeKernelLinearValues.enc_key (map key_of xt))
    by (rewrite (NativeUnrTableBuildCacheModel.shown_order _ _ _ _ Shown),Names;
        apply NativeKernelLinearValues.value_rows_keys).
  destruct res as [[ix hit]|err].
  2: { rewrite (proj2 Case). exact I. }
  pose proof (NativeUnrTableBuildCacheModel.cache_position St xt t w s v ix hit ks ms
    Order Keys Fit (NativeKernelLinearValues.value_keys_fit _ _ _ _ Tables) Search Typed) as Read.
  destruct hit.
  - destruct Read as (zs & z & e & Here & Found & Same).
    destruct Case as (node & name & te & ys & x & final & _ & _ & Row & _ & _ & _ & ->).
    unfold cache_result. destruct (copy_refusal E (S (S d)) ys x); [exact I|].
    assert (R : nth_error rs ix = Some (enc_typed w s v,enc_expression zs z))
      by (rewrite Names,nth_error_map,Here;reflexivity).
    pose proof (map_row _ _ _ _ _ _ _ _ Map R) as Chosen.
    change (fetch M (NativeUnrSource.row_at (stamped g (values_field a)) ix) =
      Some (VPair (enc_typed w s v) (enc_expression zs z))) in Chosen.
    assert (Eq : enc_expression ys x = enc_expression zs z).
    { rewrite Row in Chosen.
      exact (f_equal (fun p => match p with Some (VObj _ [_; (_,y)]) => y | _ => VUnit end) Chosen). }
    exists zs,z,e. split; [unfold successful; now rewrite Eq|].
    split; [exact Found|]. split; [exact Same|].
    exact (NativeKernelLinearValue.value_row_fits _ _ _ _ _ _ _ _ _ Tables Here).
  - rewrite (proj2 Case). exact (proj1 Read).
Qed.

Theorem inspect_cache_ordered : forall i a ds L G budget st rs (A : state) M c B m (op j : nat) cq gq t w s v key g
    sigma own h ty term frame norm ft nt ret K base,
  let p := values_field a in let env := cache_env a ty term frame norm key ft nt in
  let cmd := cache_cmd env ret in let start := (sigma,Running cmd K (State M c)) in
  let initial := at_host i sigma own h cmd K in
  NativeKernelLinear.builder_at M a ds L G budget st ->
  table_in B cq gq t -> values_kept B t rs -> NativeCxxLogic.below m B ->
  map_at T_values rs g (State M c) p ->
  NativeKernelLinearValues.key_fits (w,s,v) -> fetch M (at_cell key) = Some (enc_typed w s v) ->
  client_at i initial start ->
  exists full physical res policy tau es fs last n r,
    let d := next (client full) in
    let finish := cache_continue env ret in
    let target := (tau,step_finish finish K (State M n) r) in
    let dest := step_client i tau own last finish K r in
    (exists prefix suffix, fs = prefix ++ suffix /\
      walk segment event segment_step (AtSite (Site p cq A (State B m) op j) initial) prefix
        (AtClient (Site p cq A (blocks full) (operation full) (asked full))
          (response_point (actual i) tau own (at_clock h d) (cache_resume env ret) K (found_at t g p res) 0))) /\
    blocks full = State B m /\ memory (autos full) = M /\
    NativeUnrTableTurns.outside c d base policy /\ c <= d /\ d <= n /\
    ends_alike t (stamped g p) physical (found_at t g p res) /\
    decision (actual i) M a g B m (operation full) (asked full) t d res n r /\
    cache_read st w s v r /\ charged (actual i) r (requests es) /\
    physical_path initial fs dest /\ requests fs = requests es /\
    through_call i start (table_reply i policy) es target /\ client_at i dest target.
Proof.
  intros i a ds L G budget st rs A M c B m op j cq gq t w s v key g
    sigma own h ty term frame norm ft nt ret K base p env cmd start initial Builder Table Kept Low Map Fit Key At.
  assert (Bound : a < c).
  { pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
    exact (NativeCxxLogic.fetch_root M c p _ (map_fetch _ _ _ _ _ Map) Below). }
  assert (Open : cmd = cache_find a key (cache_resume env ret)) by apply enter_cache.
  unfold initial,start in *. rewrite Open in At |- *.
  destruct (values_segment_ordered i a ds L G budget st rs A M c B m op j cq gq t w s v key g
    sigma own h (cache_resume env ret) K base Builder Table Kept Map Fit Key At)
    as (full & physical & res & policy & es & fs & tau & Walk & _ & Same & Alike &
        Blocks & Autos & Range & Later & Charge & Through & Back & Holds & (ms & Search & Typed) & Hit).
  assert (Meaning : forall n r,
      decision (actual i) M a g B m (operation full) (asked full) t (next (client full)) res n r ->
      cache_read st w s v r).
  { intros * Case. exact (read_position _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Builder Kept Map Fit (ex_intro _ _ (ex_intro _ _ (conj Search Typed))) Case). }
  set (d := next (client full)) in *.
  pose proof (physical_member _ _ _ _ _ Walk) as Opened.
  exists full,physical,res,policy,tau.
  assert (Now : a < d) by exact (Nat.lt_le_trans _ _ _ Bound Later).
  pose proof (cache_checked i policy tau own a ty term frame norm key ft nt ret K M d rs g
    (List.length (cells t)) B m cq gq t A (operation full) (asked full)
    (map_clock _ _ _ _ _ d Map) Now Table Kept Low) as Absent.
  destruct res as [[ix [|]]|e].
  - destruct (Hit ix eq_refl) as (node & name & raw & encoded & Here & Shown & Node & Row).
    destruct Shown as (te & ys & x & -> & -> & Held).
    pose proof (cache_checked i policy tau own a ty term frame norm key ft nt ret K M d rs g
      ix B m cq gq t A (operation full) (asked full)
      (map_clock _ _ _ _ _ d Map) Now Table Kept Low) as Found.
    assert (Earlier : ix < List.length (cells t)) by (apply nth_error_Some; rewrite Here; discriminate).
    rewrite (proj2 (Nat.eqb_neq _ _) (Nat.lt_neq _ _ Earlier)) in Found.
    destruct (Found node Here) as (k & Read & Route).
    destruct (Route _ Back) as (pre & first & mid & Path & Free & No & Report & Ready).
    destruct (cache_selected (actual i) M d a g ix B m (operation full) (asked full) node name te ys x
      Now Low Held Node Row) as ((final & Copy) & Resume).
    destruct (Resume k (cache_continue env ret) K Read) as (Cost & Tail).
    set (r := cache_result (actual i) (S (S d)) ys x) in *.
    set (n := copied_clock (S (S d)) ys x) in *.
    destruct (client_progress i _ pre policy tau own mid _ _ _ _ _ _ _ _ _ Report Ready Tail)
      as (more & rest & last & Paid & Bill & Closed & Combined & End).
    exists (es ++ (pre ++ more)),(fs ++ (first ++ rest)),last,n,r.
    split; [do 2 eexists; split; [reflexivity|exact Walk]|].
    split; [exact Blocks|]. split; [exact Autos|]. split; [exact Range|]. split; [exact Later|].
    split; [unfold n,copied_clock; destruct (owns_storage _); lia|]. split; [exact Alike|].
    assert (Case : decision (actual i) M a g B m (operation full) (asked full) t d
        (Normal (ix,true)) n r).
    { exists node,name,te,ys,x,final.
      exact (conj Here (conj Node (conj Row (conj Held (conj Copy (conj eq_refl eq_refl)))))). }
    split; [exact Case|]. split; [exact (Meaning _ _ Case)|].
    split; [apply paid_tail,paid_tail; now rewrite Paid|].
    pose proof (physical_join _ _ _ _ _ Opened
      (physical_join _ _ _ _ _ Path (physical_client _ _ _ Closed))) as All.
    split; [destruct r; exact All|]. split.
    + apply charges_app; [exact Same|apply charges_app; [now rewrite No|now rewrite Bill]].
    + split.
      * apply keep_course.
        -- eapply course_app; [exact (proj1 Through)|destruct r; exact (proj1 Combined)].
        -- intros [Bad|Bad]; destruct r; discriminate.
      * destruct r; exact End.
  - rewrite Nat.eqb_refl in Absent.
    destruct (Absent _ Back) as (more & rest & last & Path & Free & No & Report & End).
    exists (es ++ more),(fs ++ rest),last,(S (S d)),(Normal CNext).
    split; [do 2 eexists; split; [reflexivity|exact Walk]|].
    split; [exact Blocks|]. split; [exact Autos|]. split; [exact Range|]. split; [exact Later|].
    split; [lia|]. split; [exact Alike|]. split; [now split|].
    split; [exact (Meaning _ _ (conj eq_refl eq_refl))|]. split; [intros e Bad; discriminate|].
    split; [exact (physical_join _ _ _ _ _ Opened Path)|].
    split; [apply charges_app; [exact Same|now rewrite No]|]. split; [|exact End].
    apply keep_course; [eapply course_app; [exact (proj1 Through)|exact (proj1 Report)]|intros [Bad|Bad]; discriminate].
  - exists es,fs,(at_clock h d),d,(Thrown e).
    split; [exists fs,[]; split; [now rewrite app_nil_r|exact Walk]|].
    split; [exact Blocks|]. split; [exact Autos|]. split; [exact Range|]. split; [exact Later|].
    split; [reflexivity|]. split; [exact Alike|]. split; [now split|].
    split; [exact I|].
    split; [rewrite <- Same; intros err Eq Failure; injection Eq as <-; exact (Charge e eq_refl Failure)|].
    exact (conj Opened (conj Same (conj Through Back))).
Qed.

Theorem inspect_cache : forall i a ds L G budget st rs (A : state) M c B m (op j : nat) cq gq t w s v key g
    sigma own h ty term frame norm ft nt ret K base,
  let p := values_field a in let env := cache_env a ty term frame norm key ft nt in
  let cmd := cache_cmd env ret in let start := (sigma,Running cmd K (State M c)) in
  let initial := at_host i sigma own h cmd K in
  NativeKernelLinear.builder_at M a ds L G budget st ->
  table_in B cq gq t -> values_kept B t rs -> NativeCxxLogic.below m B ->
  map_at T_values rs g (State M c) p ->
  NativeKernelLinearValues.key_fits (w,s,v) -> fetch M (at_cell key) = Some (enc_typed w s v) ->
  client_at i initial start ->
  exists full physical res policy tau es fs last n r,
    let d := next (client full) in
    let finish := cache_continue env ret in
    let target := (tau,step_finish finish K (State M n) r) in
    let dest := step_client i tau own last finish K r in
    (exists prefix suffix, fs = prefix ++ suffix /\
      walk segment event segment_step (AtSite (Site p cq A (State B m) op j) initial) prefix
        (AtClient (Site p cq A (blocks full) (operation full) (asked full))
          (response_point (actual i) tau own (at_clock h d) (cache_resume env ret) K (found_at t g p res) 0))) /\
    blocks full = State B m /\ memory (autos full) = M /\
    NativeUnrTableTurns.outside c d base policy /\ c <= d /\ d <= n /\
    ends_alike t (stamped g p) physical (found_at t g p res) /\
    decision (actual i) M a g B m (operation full) (asked full) t d res n r /\
    charged (actual i) r (requests es) /\
    physical_path initial fs dest /\ requests fs = requests es /\
    through_call i start (table_reply i policy) es target /\ client_at i dest target.
Proof.
  intros * Builder Table Kept Low Map Fit Key At.
  destruct (inspect_cache_ordered i a ds L G budget st rs A M c B m op j cq gq t w s v key g
    sigma own h ty term frame norm ft nt ret K base Builder Table Kept Low Map Fit Key At)
    as (full & physical & res & policy & tau & es & fs & last & n & r &
        Walk & Blocks & Autos & Range & Begun & Clock & Same & Case & _ & Tail).
  exists full,physical,res,policy,tau,es,fs,last,n,r.
  exact (conj Walk (conj Blocks (conj Autos (conj Range (conj Begun (conj Clock
    (conj Same (conj Case Tail)))))))).
Qed.

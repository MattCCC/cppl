(* The end of Builder::value inserts a copy in values_ before returning
   the local expression by move. A refusal unwinds its original table. *)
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
From CppL Require Import NativeUnrTableCache NativeUnrTableSubtractRelease
  NativeUnrTableValuesDispatch NativeUnrTableValuesReceipt NativeUnrTableValuesClient.
From CppL Require NativeUnrTablePathCoverage NativeUnrTableCombination NativeKernelOrderedTableRotate.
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

Definition save_env a ty term frame norm key read idx ft nt rt :=
  ("expression", LObj (RClass C_Expression) (at_cell idx)) ::
  ("read", LObj rt read) :: cache_env a ty term frame norm key ft nt.
Definition save_tail := Eval vm_compute in
  match cache_tail with SSeq _ (SSeq _ (SSeq _ (SSeq _ rest))) => rest | _ => SSkip end.
Definition save_cache env ret :=
  run_statement subtract_kind None env save_tail (fun _ => done CNext) (fun c => Leave (ret c)).
Definition save_call a key idx k :=
  Invoke 137 [RLoc (values_field a); RLoc (at_cell key); RLoc (at_cell idx)] k.

Lemma save_site : save_tail =
  SSeq (SExpr (ECall (EMember (EId "values_" []) "emplace")
         [EId "key" []; EId "expression" []]))
       (SReturn (Some (EId "expression" []))).
Proof. reflexivity. Qed.

Lemma save_mark : forall key idx,
  NativeUnrMarks.table_entry marks (NativeUnrMarks.Calls "emplace")
   (NativeUnrSource.forms [RLoc (at_cell key); RLoc (at_cell idx)]) = Some 137%positive.
Proof. reflexivity. Qed.
Lemma save_move : NativeUnrMarks.given_here marks division_scope "expression" = true.
Proof. vm_compute. reflexivity. Qed.
Lemma save_give : NativeUnrMarks.table_entry marks NativeUnrMarks.Gives [true] = Some 129%positive.
Proof. vm_compute. reflexivity. Qed.
Local Opaque NativeUnrMarks.given_here NativeUnrMarks.table_here NativeUnrMarks.table_entry.
Definition save_resume env ret := resolver (save_cache env ret).
Lemma save_begin : forall a ty term frame norm key read idx ft nt rt ret,
  let env := save_env a ty term frame norm key read idx ft nt rt in
  save_cache env ret = save_call a key idx (save_resume env ret).
Proof.
  intros. unfold save_resume.
  lazymatch goal with |- ?c = _ => let hd := eval hnf in c in change c with hd end.
  rewrite cache_mark.
  lazymatch goal with |- ?c = _ => let hd := eval hnf in c in change c with hd end.
  rewrite save_mark. reflexivity.
Qed.

Definition saved_return ys x (r : ending rv) :=
  match r with Normal _ => Normal (CReturn (successful ys x)) | Thrown e => Thrown e end.
Lemma saved_move_call : forall a ty term frame norm key read idx ft nt rt ret ys x y,
  let env := save_env a ty term frame norm key read idx ft nt rt in
  exists k, save_resume env ret y = Invoke 129 [RMove (at_cell idx)] k /\
    k (RVal (enc_expression ys x)) = Leave (ret (CReturn (successful ys x))).
Proof.
  intros *. eexists. split.
  - unfold save_resume.
    lazymatch goal with |- context [resolver ?cmd] =>
        let hd := eval hnf in cmd in change cmd with hd end.
    rewrite cache_mark.
    lazymatch goal with |- ?cmd = _ => let hd := eval hnf in cmd in change cmd with hd end.
    rewrite save_mark.
    lazymatch goal with |- ?cmd = _ => let hd := eval hnf in cmd in change cmd with hd end.
    rewrite save_move, save_give. reflexivity.
  - reflexivity.
Qed.

Lemma save_end : forall E M n a ty term frame norm key read idx ft nt rt ret K tag ys x r,
  let env := save_env a ty term frame norm key read idx ft nt rt in
  let s := State ((idx,Cell tag (enc_expression ys x)) :: M) n in
  let out := saved_return ys x r in
  passage E [] (ends (save_resume env ret) (Automatic idx :: K) s r)
    (ends (NativeUnrTableCombination.sum_resumed ret out) K (State M n)
      (NativeUnrTableCombination.sum_reply out)).
Proof.
  intros *. destruct r as [y|e]; [|apply pass_drop; apply resting].
  destruct (saved_move_call a ty term frame norm key read idx ft nt rt ret ys x y) as (k & Start & Give).
  unfold env. cbn [ends]. rewrite Start. apply pass_invoke; [vm_compute; reflexivity|].
  rewrite (NativeUnrRun.kernel_tabled _ _ _ (NativeUnrMarks.table_entry_found _ _ _ _ save_give)).
  expose_source. eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
  step_control. rewrite Give. apply pass_leave. apply resting.
Qed.

Definition save_heap (idx : nat) tag ys x M := (idx, Cell tag (enc_expression ys x)) :: M.

Lemma returned_head : forall own h saved rs t idx cl M a g row rs' t' N g' f full r,
  root (values_field a) <> idx ->
  values_saved own h saved rs t ((idx,cl) :: M) (values_field a) g row rs' t' N g' f full r ->
  exists L, N = (idx,cl) :: L /\
    values_saved own h saved rs t M (values_field a) g row rs' t' L g' f full r.
Proof.
  intros * Away Saved.
  destruct r as [v|e].
  - destruct Saved as (j & [|] & -> & Store).
    + destruct Store as (Assigned & Rows & Stamp & Write & Clock & Node).
      rewrite assign_beside in Write by exact Away.
      destruct (assign true M (values_field a) (map_value T_values rs')) as [L|] eqn:Update; [|discriminate].
      injection Write as <-. exists L. split; [reflexivity|]. exists j,true.
      split; [reflexivity|]. exact (conj Assigned (conj Rows (conj Stamp (conj Update (conj Clock Node))))).
    + destruct Store as (-> & -> & -> & -> & -> & ->).
      exists M. split; [reflexivity|]. exists j,false. repeat split.
  - destruct Saved as (-> & -> & -> & -> & -> & ->). exists M. repeat split.
Qed.

Lemma returned_locals : forall own h saved rs t idx tag ys x M a g row rs' t' N g' f full r c,
  map_at T_values rs g (State (save_heap idx tag ys x M) c) (values_field a) ->
  values_saved own h saved rs t (save_heap idx tag ys x M) (values_field a) g row rs' t' N g' f full r ->
  exists L, N = save_heap idx tag ys x L /\
    values_saved own h saved rs t M (values_field a) g row rs' t' L g' f full r.
Proof.
  intros * Map Saved.
  assert (Away : root (values_field a) <> idx).
  { change (a <> idx). intro Eq. subst a. pose proof (map_fetch _ _ _ _ _ Map) as Seen.
    unfold save_heap,values_field,NativeCxxValue.member,at_cell in Seen. cbn [memory] in Seen.
    rewrite NativeCxxLogic.fetch_here in Seen. discriminate. }
  exact (returned_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Away Saved).
Qed.

Definition save_storage E full te ys x (r : ending rv) :=
  let q := next (blocks full) in let D := placed (table_object te) full in
  match r with
  | Normal _ => transferred E D q te ys x
  | Thrown e => released E D q te (Thrown e)
  end.

Lemma saved_storage : forall E full te ys x r,
  NativeCxxLogic.below (next (blocks full)) (memory (blocks full)) ->
  holds_terms (memory (blocks full)) te ys ->
  save_storage E full te ys x r.
Proof.
  intros * Low Held.
  pose proof (local_header _ _ _ Held (unique_terms _ _ _ Held) Low) as Table.
  assert (Kept : holds_terms (memory (blocks (placed (table_object te) full))) te ys).
  { split; [exact (NativeKernelOrderedTableRotate.nodes_in_cons _ _ _ _ _ (proj1 Held) Low)|exact (proj2 Held)]. }
  destruct r as [v|e].
  - exact (transfer_result E _ _ _ _ _ x Table Kept).
  - exact (release_result E _ _ _ _ _ (Thrown e) Table Kept).
Qed.

Lemma save_charge : forall E ys x r es,
  charged E r es -> charged E (saved_return ys x r) es.
Proof.
  intros * Paid. destruct r; [intros e Bad; discriminate|].
  intros err Eq Storage. injection Eq as <-. exact (Paid _ eq_refl Storage).
Qed.

Theorem write_cache_ranked : forall i a ds L G budget st rs M c B m (op part : nat) cq gq t w s v key idx g
    x te ys tag sigma own h ty term frame norm read ft nt rt ret K base count,
  let p := values_field a in let row := (enc_typed w s v,enc_expression ys x) in
  let env := save_env a ty term frame norm key read idx ft nt rt in
  let cmd := save_cache env ret in let F := Automatic idx :: K in
  let P := save_heap idx tag ys x M in
  let start := (sigma,Running cmd F (State P c)) in
  let initial := at_host i sigma own h cmd F in
  NativeKernelLinear.builder_at P a ds L G budget st ->
  NativeUnrTablePathCoverage.cache_room count st -> (Z.of_nat count <= 3 * 2 ^ 63)%Z ->
  table_in B cq gq t -> values_kept B t rs ->
  map_at T_values rs g (State P c) p -> NativeCxxLogic.below m B ->
  NativeKernelLinearValues.key_fits (w,s,v) -> fetch P (at_cell key) = Some (fst row) ->
  holds_terms B te ys -> client_at i initial start ->
  exists full physical policy es fs tau saved N f r rs' t' g' last,
    let result := saved_return ys x r in
    let dest := step_client i tau own last ret K result in
    let target := (tau,step_finish ret K (State N f) result) in
    value_position t (enc_typed w s v) r /\
    (exists first rest back, fs = first ++ rest /\
      let A := State (expression_locals P idx te x) c in
      walk segment event segment_step (AtSite (Site p cq A (State B m) op part) initial)
        first (AtClient (Site p cq A (blocks full) (operation full) (asked full)) back) /\
      NativeUnrTableRangeSteps.physical_path back rest dest) /\
    physical_path initial fs dest /\
    copy_cost (actual i) es fs /\ (forall e, caused (actual i) es e -> caused (actual i) fs e) /\
    ends_alike t' (stamped g' p) physical r /\
    NativeCxxLogic.below (next (blocks full)) (memory (blocks full)) /\
    NativeUnrTableTurns.outside c f base policy /\ c <= f /\
    charged (actual i) result (requests es) /\ charged (actual i) result (requests fs) /\
    through_call i start (table_reply i policy) es target /\ client_at i dest target /\
    table_in (memory (blocks full)) cq gq t' /\ values_kept (memory (blocks full)) t' rs' /\
    map_at T_values rs' g' (State (save_heap idx tag ys x N) f) p /\
    values_saved own h saved rs t M p g row rs' t' N g' f full r /\
    save_storage (actual i) full te ys x r.
Proof.
  intros i a ds L G budget st rs M c B m op part cq gq t w s v key idx g
    x te ys tag sigma own h ty term frame norm read ft nt rt ret K base count
    p row env cmd F P start initial Builder Room Bound Table Kept Map Small Fit Key Terms At.
  assert (Open : cmd = save_call a key idx (save_resume env ret)) by apply save_begin.
  unfold initial,start in *. rewrite Open in At |- *.
  destruct (values_insert_segment_ranked i a ds L G budget st rs P c B m op part cq gq t w s v key idx g
    x te ys sigma own h (save_resume env ret) F base count Builder Room Bound Table Kept Map Small Fit Key
    (NativeCxxLogic.fetch_here _ _ _ [] _) Terms At)
    as (full & physical & policy & es & fs & tau & saved & Q & f & r & rs' & t' & g' &
        Position & _ & _ & Walk & Ticks & _ & Price & Cause & Same & _ & _ & Low & Keep & Out & Time & Charged & Paid &
        Call & Back & Table' & Kept' & Map' & Store).
  destruct (returned_locals own h saved rs t idx tag ys x M a g row rs' t' Q g' f full r c Map Store) as (N & -> & Store').
  pose proof (save_end (actual i) N f a ty term frame norm key read idx ft nt rt ret K tag ys x r) as Text.
  destruct (response_progress i _ es policy tau own _ _ _ _ _ r _ _ _ _ _ Call Back Text)
    as (more & tail & last & Free & Empty & Steps & Together & End).
  set (d := next (client full)) in *.
  set (ticks := List.repeat Tick (f - d)) in *.
  set (sent := fs ++ exit_event physical :: ticks) in *.
  assert (TrueCost : requests (es ++ more) = requests es)
    by (unfold requests in *; now rewrite flat_map_app,Free,app_nil_r).
  assert (EndCost : requests (sent ++ tail) = requests sent)
    by (unfold requests in *; now rewrite flat_map_app,Empty,app_nil_r).
  exists full,physical,policy,(es ++ more),(sent ++ tail),tau,saved,N,f,r,rs',t',g',last. split; [exact Position|].
  pose proof (physical_join _ _ _ _ _ (physical_client _ _ _ Ticks) (physical_client _ _ _ Steps)) as Rest.
  split.
  { exists (fs ++ [exit_event physical]),(ticks ++ tail). eexists.
    split; [unfold sent; rewrite <- !app_assoc; reflexivity|].
    split; [exact Walk|destruct r; exact Rest]. }
  split.
  { replace (sent ++ tail) with ((fs ++ [exit_event physical]) ++ (ticks ++ tail))
      by (unfold sent; rewrite <- !app_assoc; reflexivity).
    eapply physical_join; [exact (physical_member _ _ _ _ _ Walk)|destruct r; exact Rest]. }
  split; [unfold copy_cost; now rewrite TrueCost,EndCost|].
  split; [intros e Err; eapply causes_transfer; [exact EndCost|apply Cause; eapply causes_transfer; [symmetry; exact TrueCost|exact Err]]|].
  split; [exact Same|]. split; [exact Low|]. split; [exact Out|]. split; [exact Time|].
  split; [rewrite TrueCost; now apply save_charge|]. split; [rewrite EndCost; now apply save_charge|].
  split; [destruct r; exact Together|]. split; [destruct r; exact End|].
  split; [exact Table'|]. split; [exact Kept'|]. split; [exact Map'|]. split; [exact Store'|].
  exact (saved_storage _ _ _ _ _ _ Low (Keep te ys Terms)).
Qed.

Theorem write_cache : forall i a ds L G budget st rs M c B m (op part : nat) cq gq t w s v key idx g
    x te ys tag sigma own h ty term frame norm read ft nt rt ret K base count,
  let p := values_field a in let row := (enc_typed w s v,enc_expression ys x) in
  let env := save_env a ty term frame norm key read idx ft nt rt in
  let cmd := save_cache env ret in let F := Automatic idx :: K in
  let P := save_heap idx tag ys x M in
  let start := (sigma,Running cmd F (State P c)) in
  let initial := at_host i sigma own h cmd F in
  NativeKernelLinear.builder_at P a ds L G budget st ->
  NativeUnrTablePathCoverage.cache_room count st -> (Z.of_nat count <= 3 * 2 ^ 63)%Z ->
  table_in B cq gq t -> values_kept B t rs ->
  map_at T_values rs g (State P c) p -> NativeCxxLogic.below m B ->
  NativeKernelLinearValues.key_fits (w,s,v) -> fetch P (at_cell key) = Some (fst row) ->
  holds_terms B te ys -> client_at i initial start ->
  exists full physical policy es fs tau saved N f r rs' t' g' last,
    let result := saved_return ys x r in
    let dest := step_client i tau own last ret K result in
    let target := (tau,step_finish ret K (State N f) result) in
    (exists first rest back, fs = first ++ rest /\
      let A := State (expression_locals P idx te x) c in
      walk segment event segment_step (AtSite (Site p cq A (State B m) op part) initial)
        first (AtClient (Site p cq A (blocks full) (operation full) (asked full)) back) /\
      NativeUnrTableRangeSteps.physical_path back rest dest) /\
    physical_path initial fs dest /\
    copy_cost (actual i) es fs /\ (forall e, caused (actual i) es e -> caused (actual i) fs e) /\
    ends_alike t' (stamped g' p) physical r /\
    NativeCxxLogic.below (next (blocks full)) (memory (blocks full)) /\
    NativeUnrTableTurns.outside c f base policy /\ c <= f /\
    charged (actual i) result (requests es) /\ charged (actual i) result (requests fs) /\
    through_call i start (table_reply i policy) es target /\ client_at i dest target /\
    table_in (memory (blocks full)) cq gq t' /\ values_kept (memory (blocks full)) t' rs' /\
    map_at T_values rs' g' (State (save_heap idx tag ys x N) f) p /\
    values_saved own h saved rs t M p g row rs' t' N g' f full r /\
    save_storage (actual i) full te ys x r.
Proof.
  intros * Builder Room Bound Table Kept Map Small Fit Key Terms At.
  destruct (write_cache_ranked i a ds L G budget st rs M c B m op part cq gq t w s v key idx g
    x te ys tag sigma own h ty term frame norm read ft nt rt ret K base count
    Builder Room Bound Table Kept Map Small Fit Key Terms At)
    as (full & physical & policy & es & fs & tau & saved & N & f & r & rs' & t' & g' & last & _ & Run).
  exists full,physical,policy,es,fs,tau,saved,N,f,r,rs',t',g',last. exact Run.
Qed.

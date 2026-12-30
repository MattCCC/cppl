From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTablePickedHost NativeUnrTableCallbacks NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableRank NativeUnrTableValues NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTableDispatch NativeUnrTableSource
  NativeUnrTablePathStep NativeUnrTableClientPath NativeUnrTableRangeSteps.
From CppL Require Import NativeUnrTableSubtractRange NativeUnrTableSubtractText NativeUnrTableSubtractCopy NativeUnrTableQueries.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

From CppL Require Import NativeUnrTableBuildEmpty NativeUnrTableArguments.
From CppL Require Import NativeUnrTableBirth NativeUnrTableRegistrationInput NativeUnrTableRegistrationHost
  NativeUnrTableRegistrationNext NativeUnrTableRegistrationClient NativeUnrTableRegistrationConstrain
  NativeUnrTablePathRecurse NativeUnrTablePathFind NativeUnrTablePathBorrow NativeUnrTablePathGuard
  NativeUnrTablePathRepeat NativeUnrTablePathProduct NativeUnrTablePathCoverage
  NativeUnrTableBuildPrefix NativeUnrTableBuildPrefixExit NativeUnrTableBuildPrefixKey.
From CppL Require NativeKernelLinearFactors NativeKernelLinearConstraints NativeKernelLinearLevels
  NativeKernelSubtractDiagnostic NativeUnrBufferFuel Normalize NativeUnrTablePathValue NativeKernelCheckRefinement.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation charged := NativeUnrTableStack.charged.
Local Abbreviation frame_heap a M n := (memory (frame_at a M n true)).
From CppL Require Import NativeUnrTableVariableEntry NativeUnrTablePathMove NativeUnrTableClientCalls NativeUnrTableSubtractResult.
From CppL Require NativeUnrBufferReview.
Import BodySteps.
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry
  NativeUnrMarks.given_here NativeUnrMarks.iterator_here NativeCxxInteger.convert.

(* render_factors reaches no container members. Its physical helper
   walk ends before the key cell is installed and the find dispatches. *)
Lemma render_path : forall i sigma own h k K M n ty q w s parts a ds limits G r St,
  let c := call_render ty q k in let origin := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in
  owed i -> fit (environment i) -> client_at i first origin ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M ty = Some (type_value w s) -> fetch M q = Some (factor_vector parts) ->
  Syntax.int_ty_ok w s = true -> parts <> [] -> fits_size (List.length parts) ->
  every NativeKernelTrees.term_fits parts ->
  exists es tau held d result,
    let target := (tau, ends k K (State M d) result) in
    let final := response_point (actual i) tau own held k K result 0 in
    followed first es final /\
    walk NativeUnrBufferEndpoint.point event non_table_step first es final /\
    through_call i origin (table_reply i (turn (actual i))) es target /\
    client_at i final target /\ n <= d /\ charged (actual i) result (requests es) /\
    match result with
    | Normal v => v = RVal (enc_of_term (Normalize.rfactors w s parts)) /\
        NativeKernelLinearValues.key_fits (w,s,Normalize.rfactors w s parts)
    | Thrown e => NativeCxxLogic.only_allocation e
    end.
Proof.
  intros * Ow Fit At Builder Ty Get OK Nonempty Size Good.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
  pose proof (NativeKernelLinearMembers.moved_refl _ _ _ _ _ _ _ Builder) as Same.
  set (pi := table_reply i (turn (actual i))).
  set (E := replying (environment i) pi).
  pose proof (NativeKernelLinearFactors.render_factors_refines_holds
    (NativeUnrRun.choosing_as E) (RLoc ty) (RLoc q) w s parts M n Low Ty Get
    OK Nonempty Size Good) as WP.
  assert (Client : NativeUnrBufferReview.client_number 311 = true) by (vm_compute; reflexivity).
  destruct WP as ([[P f] v|[P f] e| |] & (depth & Stop) & Post); try contradiction.
  all: destruct Post as (Equal & Later & Hold); cbn [memory] in Equal; subst P.
  - pose proof (evaluated_report E 311 [RLoc ty; RLoc q] depth (State M n)
      (State M f) (Normal v) (Stop depth (le_n _))) as Report.
    destruct (project_client i pi sigma own h 311 _ k K M n _ a _ _ M f _
      At Obj Same Later Client Report) as (es & tau & cl & Charge & Run & Seen & Walk).
    exists es,tau,(replaced a cl f h),f,(Normal v).
    split; [exists es; exact (conj (physical_client _ _ _ (Walk Ow Fit eq_refl)) eq_refl)|].
    split;[exact (Walk Ow Fit eq_refl)|].
    split; [exact Run|]. split; [exact Seen|]. split; [exact Later|]. split; [exact Charge|].
    exact (conj (proj1 Hold) (conj (NativeKernelLinearValues.int_ty_ok_width _ _ OK) (proj2 Hold))).
  - pose proof (evaluated_report E 311 [RLoc ty; RLoc q] depth (State M n)
      (State M f) (Thrown e) (Stop depth (le_n _))) as Report.
    destruct (project_client i pi sigma own h 311 _ k K M n _ a _ _ M f _
      At Obj Same Later Client Report) as (es & tau & cl & Charge & Run & Seen & Walk).
    exists es,tau,(replaced a cl f h),f,(Thrown e).
    split; [exists es; exact (conj (physical_client _ _ _ (Walk Ow Fit eq_refl)) eq_refl)|].
    split;[exact (Walk Ow Fit eq_refl)|].
    exact (conj Run (conj Seen (conj Later (conj Charge Hold)))).
Qed.

Lemma render_refused : forall i origin first plan es sigma own h k K M n a ds limits G r St
    L f ret e,
  let N := frame_heap a L n in let F := division_stack n k K in
  let response := response_point (actual i) sigma own h ret F (Thrown e) 0 in
  let target := (sigma,ends ret F (State N f) (Thrown e)) in
  a < n -> n <= f -> NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  took_level a M (S r) L -> NativeKernelLinear.level_at L a r ->
  followed first es response -> through_call i origin (table_reply i plan) es target ->
  client_at i response target -> NativeCxxLogic.only_allocation e ->
  charged (actual i) (Thrown e : ending rv) (requests es) ->
  variable_failure i origin first own M n k K /\
  exists events final,
    walk NativeUnrBufferEndpoint.point event non_table_step response events (response_point (actual i) sigma own final k K (Thrown e) 0) /\
    client_at i (response_point (actual i) sigma own final k K (Thrown e) 0)
      (sigma,ends k K (State M f) (Thrown e)).
Proof.
  intros * Low Later Builder Put Level Prior Run Seen Err Charge.
  pose proof (undo_level _ _ _ _ _ _ _ _ Builder Put) as Undo.
  destruct (response_progress i origin es plan sigma own h ret (division_stack n k K)
    (frame_heap a L n) f (Thrown e) k K (State M f) (Thrown e) []
    Run Seen (release_raised _ _ _ _ _ _ _ _ _ _ Low Level Undo))
    as (more & events & final & Cost & Paid & Walk & Done & Back).
  split;[|exists events,final;exact (conj Walk Back)].
  exists plan,(es ++ more),sigma,final,f,(Thrown e).
  split; [eapply follow_part; [exact Prior|exact (physical_client _ _ _ Walk)|now rewrite Cost]|].
  split; [exact Done|]. split; [exact Back|]. split; [exact Later|]. split; [|exact Err].
  unfold requests in Cost |- *. now rewrite flat_map_app,Cost,app_nil_r.
Qed.

Definition variable_prepared i origin first own k K M n a D m slot gen vt cq gq t dt g A B method j
    ty q w s parts ds limits G fuel St :=
  let plan := turn (actual i) in
  exists es tau held L r f tail,
    let u := Normalize.rfactors w s parts in
    let N := (f,Cell 0 (enc_typed w s u)) :: frame_heap a L n in
    let F := Automatic f :: division_stack n k K in
    let arg := borrowed ty q in
    let cmd := find_call a f (found_after a arg n tail w s u f) in
    kernel_function 443 = Some (variable_method (SSeq find_stmt tail)) /\
    fuel = S r /\ a < n /\ S (S n) <= f /\ took_level a M (S r) L /\
    NativeKernelLinear.level_at L a r /\ NativeKernelLinear.builder_at N a ds limits G r St /\
    NativeKernelLinearValues.key_fits (w,s,u) /\
    fetch N ty = Some (type_value w s) /\ root ty <> f /\
    fetch N q = Some (factor_vector parts) /\ root q <> f /\
    followed first es (at_host i tau own held cmd F) /\
    walk NativeUnrBufferEndpoint.point event non_table_step first es (at_host i tau own held cmd F) /\
    carrying i origin plan es tau own held cmd F N (S f)
      a 0 D m slot gen vt cq gq t dt g A B method j.

Theorem variable_key_lookup : forall i sigma own h k K M n
    a D m slot gen vt cq gq t dt g A B method j ty q w s parts ds limits G fuel St,
  let c := borrow_call a ty q k in let origin := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in let plan := turn (actual i) in
  owed i -> fit (environment i) ->
  carrying i origin plan [] sigma own h c K M n
    a 0 D m slot gen vt cq gq t dt g A B method j ->
  NativeKernelLinear.builder_at M a ds limits G fuel St ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  fetch M q = Some (factor_vector parts) -> root q <> a -> NativeCxxValue.path q <> [] ->
  Syntax.int_ty_ok w s = true -> parts <> [] -> fits_size (List.length parts) ->
  every NativeKernelTrees.term_fits parts ->
  (variable_failure i origin first own M n k K /\
   (fuel = 0 \/ exists events tau held d e,
     let final := response_point (actual i) tau own held k K (Thrown e) 0 in
     n <= d /\ NativeCxxLogic.only_allocation e /\
     walk NativeUnrBufferEndpoint.point event non_table_step first events final /\
     client_at i final (tau,ends k K (State M d) (Thrown e)))) \/
  variable_prepared i origin first own k K M n a D m slot gen vt cq gq t dt g A B method j
    ty q w s parts ds limits G fuel St.
Proof.
  intros i sigma own h k K M n a D m slot gen vt cq gq t dt g A B method j ty q w s parts ds limits G
    fuel St c origin first plan Ow Well Input Builder Ty Apart Get Away Field OK Nonempty Size Fit.
  pose proof (variable_entry i plan sigma own h k K M n a D m slot gen vt cq gq t dt g A B method j
    ty q w s parts ds limits G fuel St Input Builder Ty Apart Get Away Field) as Entry.
  destruct fuel as [|r]; [left;split;[exact Entry|now left]|].
  destruct Entry as (L & tail & ret & pre & before & Site & Call & Low & Put & Level & Scoped &
      TyP & GetP & Body & Enter & Through & At & Link & Count & Live).
  set (P := frame_heap a L n). set (F := division_stack n k K). set (u := Normalize.rfactors w s parts).
  destruct (render_path i sigma own before ret F P (S (S n)) ty q w s parts a ds limits G r St
    Ow Well At Scoped TyP GetP OK Nonempty Size Fit)
    as (es & tau & held & f & answer & (events & Walk & Price) & Render & Run & Back & Later & Charge & Post).
  pose proof (follow_part _ _ _ _ _ _ Body Walk Price) as Rendered.
  assert (Full : through_call i origin (table_reply i plan) (pre ++ es) (tau, ends ret F (State P f) answer)).
  { apply keep_course; [eapply course_app; [exact (proj1 Through)|exact (proj1 Run)]|].
    destruct answer; intros [Bad|Bad]; discriminate. }
  destruct answer as [v|e].
  2: { left.
       destruct (render_refused i origin first plan (pre ++ es) tau own held k K M n a ds limits G r St
         L f ret e Low ltac:(lia) Builder Put Level Rendered Full Back Post (paid_tail _ _ _ _ _ Charge))
         as [Fail (trail & last & Drop & Done)].
       split;[exact Fail|]. right. exists (pre ++ es ++ trail),tau,last,f,e.
       split;[lia|]. split;[exact Post|]. split;[|exact Done].
       exact (walks_together _ _ _ Enter _ _ (walks_together _ _ _ Render _ _ Drop)). }
  destruct Post as [-> Good].
  set (arg := borrowed ty q).
  destruct (resolve_key a arg n tail w s u f ret Call) as [search Resume].
  pose proof (found_with _ _ _ _ _ _ _ _ _ _ Call Resume) as Search. subst search.
  set (after := found_after a arg n tail w s u f).
  destruct (install_key a ty w s u P f ret after F Resume TyP i tau own held Back)
    as (more & final & _ & Into & Steps & Seen).
  set (kv := enc_typed w s u). set (N := (f,Cell 0 kv) :: P).
  pose proof (running_below _ _ _ _ _ _ _ _ Back) as Below.
  assert (Fresh : NativeCxxLogic.extends P N).
  { unfold N. eapply NativeCxxLogic.extends_cons; [apply NativeCxxLogic.extends_refl|exact Below|apply le_n]. }
  right. exists ((pre ++ es) ++ more),tau,final,L,r,f,tail.
  split; [exact Site|]. split; [reflexivity|]. split; [exact Low|]. split; [exact Later|]. split; [exact Put|].
  split; [exact Level|]. split; [exact (NativeKernelLinearConstraints.builder_at_extends _ _ _ _ _ _ _ _ Scoped Fresh)|].
  split; [exact Good|]. split; [exact (NativeCxxLogic.fetch_extends _ _ _ _ TyP Fresh)|].
  split; [exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ TyP Below))|].
  split; [exact (NativeCxxLogic.fetch_extends _ _ _ _ GetP Fresh)|].
  split; [exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ GetP Below))|].
  split; [exact (follow_client _ _ _ _ _ Rendered Into)|].
  split; [exact (walks_together _ _ _ (walks_together _ _ _ Enter _ _ Render) _ _ Into)|].
  refine (fresh_client i origin plan (pre ++ es) sigma own before F P (S (S n)) (call_render ty q ret)
    a 0 D m slot gen vt cq gq t dt g A B method j more tau final (find_call a f after)
    (Automatic f :: F) f kv At Link Count Live Later _ Seen).
  apply keep_course; [|intros [Bad|Bad]; discriminate].
  eapply course_app; [exact (proj1 Full)|exact (Steps _)].
Qed.

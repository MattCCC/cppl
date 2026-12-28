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

From CppL Require Import NativeUnrTableArguments.
From CppL Require Import NativeUnrTableBirth NativeUnrTableRegistrationInput NativeUnrTableRegistrationHost
  NativeUnrTableRegistrationNext NativeUnrTableRegistrationClient NativeUnrTableRegistrationConstrain
  NativeUnrTablePathRecurse NativeUnrTablePathFind NativeUnrTablePathBorrow NativeUnrTablePathGuard
  NativeUnrTablePathRepeat NativeUnrTablePathProduct NativeUnrTablePathCoverage
  NativeUnrTablePathWrite.
From CppL Require NativeKernelLinearFactors NativeKernelLinearConstraints NativeKernelLinearLevels
  NativeKernelSubtractDiagnostic NativeUnrBufferFuel Normalize NativeUnrTablePathValue NativeKernelCheckRefinement.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation charged := NativeUnrTableStack.charged.
Local Abbreviation frame_heap a M n := (memory (frame_at a M n true)).
From CppL Require Import NativeUnrTablePathMove.
From CppL Require Import NativeUnrTablePathEmplace NativeUnrTableCompared NativeUnrTablePickedWalk
  NativeUnrTablePickedPolicy NativeUnrTableBuilder NativeUnrTableDepth NativeUnrTableRegistrationFlow.
From CppL Require Linear NativeKernelLinearValueModel NativeKernelLinearSteps NativeUnrBufferStack NativeUnrBufferClosures.
From CppL Require Import NativeUnrTablePathValue NativeUnrTablePathReturn NativeUnrTablePathState.
Local Abbreviation progress_at ds L G prior w s ms :=
  (NativeKernelLinearValueModel.gathered (signature_of ds) (body_of ds) G (S (max_term_depth L))
    prior w s ms).
From CppL Require Import NativeUnrBufferReview.
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation route := (@NativeUnrBufferClosures.in_frames unobserved ClientRegion).
Local Abbreviation staged i sigma own h x :=
  ((actual i,(sigma,replay own h x)) : NativeUnrBufferEndpoint.point).
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry
  NativeUnrMarks.given_here NativeUnrMarks.iterator_here NativeCxxInteger.convert.


Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).
From CppL Require Import NativeUnrTableRegistrationBound NativeUnrTableRegistrationRange NativeUnrTableRegistrationReads NativeUnrTablePathBound NativeUnrTablePathRank NativeUnrTablePathConversion NativeUnrTablePathContinuation.
Local Abbreviation ranges_field a := (NativeCxxValue.member (at_cell a) F_ranges_) (only parsing).


Import NativeUnrTableBirth NativeUnrMachine.
From CppL Require NativeUnrTableRegistrationClient.
Import NativeUnrTableRegistrationClient.SelectorSteps.
Local Abbreviation node_of p := (NativeCxxValue.member p F_node) (only parsing).

Lemma unequal_arity : forall (args : list Syntax.term) n,
  fits_size (List.length args) -> (n = 1 \/ n = 2) -> List.length args <> n ->
  (NativeCxxInteger.convert (KU 64) (Z.of_nat (List.length (map enc_of_term args))) =?
   NativeCxxInteger.convert (KU 64) (Z.of_nat n))%Z = false.
Proof.
  intros * Size Options Apart. apply Z.eqb_neq.
  rewrite length_map. rewrite !NativeCxxInteger.convert_in_kind.
  - lia.
  - destruct Options as [-> | ->]; vm_compute; reflexivity.
  - apply NativeCxxHeapLogic.in_kind_size. unfold fits_size in Size. unfold NativeCxxHeapLogic.word. lia.
Qed.

Lemma skipped_primitive : forall op w s args,
  branch w s [Syntax.Prim op w s args] = Direct ->
  ((Z.of_nat (op_number op) =? 16)%Z = true -> List.length args <> 1) /\
  ((Z.of_nat (op_number op) =? 14)%Z = true \/ (Z.of_nat (op_number op) =? 15)%Z = true ->
    List.length args <> 2).
Proof.
  intros * Step. cbn [branch] in Step. rewrite Nat.eqb_refl,Bool.eqb_reflx in Step.
  split.
  - intros Test Eq. destruct args as [|u [|v rest]]; try discriminate Eq.
    destruct op; discriminate.
  - intros [Test|Test] Eq; destruct args as [|u [|v [|z rest]]]; try discriminate Eq.
    all: destruct op; discriminate.
Qed.

Local Ltac finish_selection index marks :=
  next_command; apply paired_leave;
  next_command;
  let NoIndex := fresh "NoIndex" in
  assert (NoIndex : NativeUnrMarks.given_here NativeUnrRun.kernel_marks division_scope "index" = false)
    by (vm_compute; reflexivity);
  rewrite NoIndex; subst marks; next_command;
  eapply paired_load; [exact index|reflexivity|intros; discriminate|];
  next_command; apply paired_rest.

Local Ltac read_arity ptr marks eqmarks root_bound prim arguments size n len :=
  next_command; rewrite ptr; local_pointer; local_pointer;
  let Args := fresh "Args" in
  assert (Args : NativeUnrMarks.table_here marks division_scope
       (EArrow (EId "primitive" []) "arguments") = false) by (rewrite eqmarks; vm_compute; reflexivity);
  next_command; rewrite Args; next_command; eapply paired_vector;
    [discriminate|cbn [born memory next tick]; rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ root_bound);
      exact (NativeCxxLogic.fetch_member _ _ F_arguments _ (factor_vector arguments) prim eq_refl)|];
  next_command; change (if (32 <=? 64)%Z then KU 64 else KI 32) with (KU 64);
  let Eq := fresh "Arity" in pose proof (unequal_arity arguments n size ltac:(first [left; reflexivity | right; reflexivity]) len) as Eq;
  let num := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with num in Eq; rewrite Eq.

Local Ltac to_factors :=
  let marks := fresh "classMap" in let Marks := fresh "sameMarks" in
  let Plain := fresh "Plain" in let Vector := fresh "Vector" in
  remember NativeUnrRun.kernel_marks as marks eqn:Marks;
  next_command;
  assert (Plain : NativeUnrMarks.declared_class marks division_scope "factors" = None)
    by (rewrite Marks; vm_compute; reflexivity);
  assert (Vector : NativeUnrMarks.table_here marks division_scope (EId "factors" []) = false)
    by (rewrite Marks; vm_compute; reflexivity);
  lazymatch goal with |- context [NativeUnrSource.object_class _ _ ?env ?e] =>
    change (NativeUnrSource.object_class marks division_scope env e) with
      (NativeUnrMarks.declared_class marks division_scope "factors")
  end; rewrite Plain,Vector; subst marks; next_command; apply paired_rest.

Local Ltac after_begin factors bound :=
  split;
  [cbn [born memory next]; rewrite NativeCxxLogic.fetch_there by exact
    (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ factors bound)); exact factors|].

Lemma without_primitive : forall a ty q n f c b sf finish cv result yes no M d K tag payload item ix,
  let arg := ArgumentsAt ty q finish in
  let cont := after_selected a arg n f final_index c in
  let ret := index_exit finish n in
  let cmd := select_code a (at_cell c) (at_cell f) (at_cell (S n)) (RClass 9%positive) ty q
    (at_cell b) (at_cell sf) variable_kind None cv result yes no
    (fun env => run_statement variable_kind None env SSkip cont) (fun v => Leave (Leave (ret v))) in
  let out := Leave (Leave (ret (CReturn (as_index ix)))) in
  NativeCxxLogic.below d M ->
  fetch M (node_of (at_cell b)) = Some (VAlt tag payload) -> has_type (RClass C_Prim) payload = false ->
  fetch M q = Some (factor_vector [item]) -> fetch M (at_cell c) = Some (V_index ix) -> fits_index ix ->
  exists h, crosses_factors q cmd K (State M d) out K (State M h).
Proof.
  intros * Below Node No Factors Index Fit.
  eexists. do 4 eexists. split.
  { next_command. eapply paired_load; [exact Node|reflexivity|intros; discriminate|].
    next_command. rewrite No. next_command. apply paired_begin.

    to_factors. }
  after_begin Factors Below.
  remember NativeUnrRun.kernel_marks as marks eqn:Marks.
  local_pointer. finish_selection Index marks.
Qed.

Lemma primitive_checks : forall a ty q n f c b sf finish cv result yes no M d K op pw ps args w s cl ix,
  let arg := ArgumentsAt ty q finish in
  let cont := after_selected a arg n f final_index c in
  let ret := index_exit finish n in
  let cmd := select_code a (at_cell c) (at_cell f) (at_cell (S n)) (RClass 9%positive) ty q
    (at_cell b) (at_cell sf) variable_kind None cv result yes no
    (fun env => run_statement variable_kind None env SSkip cont) (fun v => Leave (Leave (ret v))) in
  let out := Leave (Leave (ret (CReturn (as_index ix)))) in
  let p := prim_at (at_cell b) (generation cl) in
  NativeCxxLogic.below d M ->
  lookup b M = Some cl -> fetch M (at_cell b) = Some (enc_of_term (Syntax.Prim op pw ps args)) ->
  fetch M q = Some (factor_vector [Syntax.Prim op pw ps args]) -> fetch M (at_cell c) = Some (V_index ix) ->
  fetch M ty = Some (type_value w s) -> fits_index ix -> fits_size (List.length args) ->
  branch w s [Syntax.Prim op pw ps args] = Direct ->
  exists h, crosses_factors q cmd K (State M d) out K (State M h).
Proof.
  intros * p Below Get Term Factors Index Ty Fit Size DirectCase.
  assert (Node : fetch M (node_of (at_cell b)) = Some (VAlt 3 (NativeKernelLinear.enc_prim op pw ps args))).
  { eapply NativeCxxLogic.fetch_member; [exact Term|].
    unfold enc_of_term. cbn [enc_term native_of_term enc_term_node at_cell member field_get path_get step_get].
    rewrite map_map. reflexivity. }
  pose proof (NativeCxxLogic.fetch_extend M (node_of (at_cell b)) (PAlt 3) _
      (NativeKernelLinear.enc_prim op pw ps args) cl Get Node eq_refl) as Primitive.
  assert (Root : root p < d) by exact (Below _ _ Get).
  destruct (NativeKernelValues.int_compares pw (sign_number ps) w (sign_number s)) as (same & B & [Yes No]).
  exists (if same then if (Z.of_nat (op_number op) =? 14)%Z then S (S (S (S d))) else S (S (S (S (S d)))) else S (S d)).
  do 4 eexists. split.
  { next_command. eapply paired_load; [exact Node|reflexivity|intros; discriminate|].
    next_command. eapply paired_part; [exact Get|reflexivity|].
    next_command. apply paired_begin.
    to_factors. }
  after_begin Factors Below.
  remember NativeUnrRun.kernel_marks as marks eqn:Marks.
  assert (Ptr : NativeUnrMarks.iterator_here marks division_scope (EId "primitive" []) = false)
    by (rewrite Marks; vm_compute; reflexivity).
  local_pointer.
  scalar_order. read_pointer Ptr.
  next_command. eapply paired_load;
    [cbn [born memory next tick]; rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Root);
      exact (NativeCxxLogic.fetch_member _ _ F_type _ (type_value pw ps) Primitive eq_refl)|reflexivity|intros; discriminate|].
  next_command. eapply paired_load;
    [cbn [born memory next tick]; rewrite NativeCxxLogic.fetch_there by exact
      (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Ty Below)); exact Ty|reflexivity|intros; discriminate|].
  next_command. unfold type_value. rewrite B.
  destruct same; [|finish_selection Index marks].
  destruct (Yes eq_refl) as [-> Sign]. assert (ps = s) by (destruct ps,s; now try discriminate).
  subst ps. destruct (skipped_primitive _ _ _ _ DirectCase) as [Conversion Division].
  scalar_order. read_pointer Ptr. read_operation Root Primitive.
  next_command. destruct (Z.of_nat (op_number op) =? 16)%Z eqn:C.
  1: read_arity Ptr marks Marks Root Primitive args Size 1 (Conversion eq_refl).
  all: scalar_order; read_pointer Ptr; read_operation Root Primitive.
  all: next_command; destruct (Z.of_nat (op_number op) =? 14)%Z eqn:Q.
  1,3: read_arity Ptr marks Marks Root Primitive args Size 2 (Division (or_introl eq_refl)); finish_selection Index marks.
  all: scalar_order; read_pointer Ptr; read_operation Root Primitive.
  all: next_command; destruct (Z.of_nat (op_number op) =? 15)%Z eqn:R.
  1,3: read_arity Ptr marks Marks Root Primitive args Size 2 (Division (or_intror eq_refl)).
  all: finish_selection Index marks.
Qed.

Lemma multiple_factors : forall a ty q n f c b sf finish cv result yes no M d K op pw ps args fs cl ix,
  let arg := ArgumentsAt ty q finish in
  let cont := after_selected a arg n f final_index c in
  let ret := index_exit finish n in
  let cmd := select_code a (at_cell c) (at_cell f) (at_cell (S n)) (RClass 9%positive) ty q
    (at_cell b) (at_cell sf) variable_kind None cv result yes no
    (fun env => run_statement variable_kind None env SSkip cont) (fun v => Leave (Leave (ret v))) in
  let out := Leave (Leave (ret (CReturn (as_index ix)))) in
  let p := prim_at (at_cell b) (generation cl) in
  NativeCxxLogic.below d M ->
  lookup b M = Some cl -> fetch M (at_cell b) = Some (enc_of_term (Syntax.Prim op pw ps args)) ->
  fetch M q = Some (factor_vector fs) -> fetch M (at_cell c) = Some (V_index ix) ->
  fits_index ix -> fits_size (List.length fs) -> List.length fs <> 1 ->
  exists h, crosses_factors q cmd K (State M d) out K (State M h).
Proof.
  intros * p Below Get Term Factors Index Fit Size Many.
  assert (Node : fetch M (node_of (at_cell b)) = Some (VAlt 3 (NativeKernelLinear.enc_prim op pw ps args))).
  { eapply NativeCxxLogic.fetch_member; [exact Term|].
    unfold enc_of_term. cbn [enc_term native_of_term enc_term_node at_cell member field_get path_get step_get].
    rewrite map_map. reflexivity. }
  pose proof (NativeCxxLogic.fetch_extend M (node_of (at_cell b)) (PAlt 3) _
      (NativeKernelLinear.enc_prim op pw ps args) cl Get Node eq_refl) as Primitive.
  assert (Root : root p < d) by exact (Below _ _ Get).
  exists (S d). do 4 eexists. split.
  { next_command. eapply paired_load; [exact Node|reflexivity|intros; discriminate|].
    next_command. eapply paired_part; [exact Get|reflexivity|].
    next_command. apply paired_begin.
    to_factors. }
  after_begin Factors Below.
  remember NativeUnrRun.kernel_marks as marks eqn:Marks.
  next_command. change (if (32 <=? 64)%Z then KU 64 else KI 32) with (KU 64).
  pose proof (unequal_arity fs 1 Size (or_introl eq_refl) Many) as Eq. change (Z.of_nat 1) with 1%Z in Eq. rewrite Eq. finish_selection Index marks.
Qed.

Lemma rendered_product : forall w s x y fs,
  exists args, Normalize.rfactors w s (x::y::fs) = Syntax.Prim Syntax.MulWrap w s args.
Proof.
  intros *.
  change (exists args, Normalize.rmul w s (Syntax.Prim Syntax.MulWrap w s [x;y]) fs =
    Syntax.Prim Syntax.MulWrap w s args).
  generalize [x;y]. induction fs as [|z fs IH]; intro acc.
  - now exists acc.
  - cbn [Normalize.rmul]. apply IH.
Qed.

Theorem direct_selection : forall a ty q n f c b sf finish cv result yes no M d K w s fs ix,
  let arg := ArgumentsAt ty q finish in
  let cont := after_selected a arg n f final_index c in
  let ret := index_exit finish n in
  let cmd := select_code a (at_cell c) (at_cell f) (at_cell (S n)) (RClass 9%positive) ty q
    (at_cell b) (at_cell sf) variable_kind None cv result yes no
    (fun env => run_statement variable_kind None env SSkip cont) (fun v => Leave (Leave (ret v))) in
  let out := Leave (Leave (ret (CReturn (as_index ix)))) in
  NativeCxxLogic.below d M ->
  fetch M (at_cell b) = Some (enc_of_term (Normalize.rfactors w s fs)) ->
  fetch M q = Some (factor_vector fs) -> fetch M (at_cell c) = Some (V_index ix) ->
  fetch M ty = Some (type_value w s) -> fits_index ix ->
  fs <> [] -> fits_size (List.length fs) -> every NativeKernelTrees.term_fits fs ->
  branch w s fs = Direct ->
  exists h, crosses_factors q cmd K (State M d) out K (State M h).
Proof.
  intros * Below Term Factors Index Ty Fit Nonempty Size Good DirectCase.
  assert (Known : exists cl, lookup b M = Some cl).
  { unfold fetch in Term. change (root (at_cell b)) with b in Term.
    destruct (lookup b M); [eexists; reflexivity|discriminate]. }
  destruct Known as [cl Get]. destruct fs as [|u [|v fs]]; [contradiction| |].
  - change (fetch M (at_cell b) = Some (enc_of_term u)) in Term.
    assert (Node : fetch M (node_of (at_cell b)) = Some (enc_term_node (native_of_term u)))
      by (eapply NativeCxxLogic.fetch_member; [exact Term|reflexivity]).
    destruct u as [| | |op pw ps args| | | |].
    4: exact (primitive_checks a ty q n f c b sf finish cv result yes no M d K op pw ps args w s cl ix
       Below Get Term Factors Index Ty Fit (proj1 (proj2 (proj1 Good))) DirectCase).
    all: eapply (without_primitive a ty q n f c b sf finish cv result yes no M d K);
      [exact Below|exact Node|reflexivity|exact Factors|exact Index|exact Fit].
  - destruct (rendered_product w s u v fs) as (args & Product).
    rewrite Product in Term.
    exact (multiple_factors a ty q n f c b sf finish cv result yes no M d K
        Syntax.MulWrap w s args (u::v::fs) cl ix Below Get Term Factors Index Fit Size ltac:(discriminate)).
Qed.

Theorem variable_direct : forall i origin first history base sigma own held a ty q n f c b sf finish
    cv result yes no M d K w s fs ix,
  let arg := ArgumentsAt ty q finish in
  let cont := after_selected a arg n f final_index c in
  let ret := index_exit finish n in
  let cmd := select_code a (at_cell c) (at_cell f) (at_cell (S n)) (RClass 9%positive) ty q
    (at_cell b) (at_cell sf) variable_kind None cv result yes no
    (fun env => run_statement variable_kind None env SSkip cont) (fun v => Leave (Leave (ret v))) in
  let out := Leave (Leave (ret (CReturn (as_index ix)))) in
  let here := at_host i sigma own held cmd K in let site := (sigma,Running cmd K (State M d)) in
  followed first history here -> through_call i origin (table_reply i base) history site ->
  client_at i here site -> NativeUnrBufferHost.whole own q = false ->
  fetch M (at_cell b) = Some (enc_of_term (Normalize.rfactors w s fs)) ->
  fetch M q = Some (factor_vector fs) -> fetch M (at_cell c) = Some (V_index ix) ->
  fetch M ty = Some (type_value w s) -> fits_index ix ->
  fs <> [] -> fits_size (List.length fs) -> every NativeKernelTrees.term_fits fs ->
  branch w s fs = Direct ->
  exists es saved clock,
    let target := (sigma,Running out K (State M clock)) in let point := at_host i sigma own saved out K in
    requests es = [] /\ followed first (history ++ es) point /\
    through_call i origin (table_reply i base) (history ++ es) target /\ client_at i point target.
Proof.
  intros * Prior Run Seen Open Term Factors Index Ty Fit Nonempty Size Good DirectCase.
  destruct (direct_selection a ty q n f c b sf finish cv result yes no M d K w s fs ix
    (running_below _ _ _ _ _ _ _ _ Seen) Term Factors Index Ty Fit Nonempty Size Good DirectCase)
    as (clock & Text).
  destruct (read_factors _ _ _ _ _ _ _ Text i sigma own held Seen)
    as (es & saved & Quiet & At & Step & Walk & _).
  unfold physical in Walk. rewrite Open in Walk.
  exists es,saved,clock. split; [exact Quiet|].
  split; [exact (follow_client _ _ _ _ _ Prior Walk)|]. split; [|exact At].
  apply keep_course; [|intros [Bad|Bad]; discriminate].
  eapply course_app; [exact (proj1 Run)|exact (Step _)].
Qed.

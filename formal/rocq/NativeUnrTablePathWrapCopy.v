(* Clone the real operand, use the copied root for the insertion,
   then pass the updated expression and the original converted value to
   Builder::equal. The policy covers copy refusal and refusal of the row. *)
From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Sorted.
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
  NativeUnrTableRegistrationClient NativeUnrTableRegistrationConstrain NativeUnrTableRegistrationTerms
  NativeUnrTableRegistrationHost NativeUnrTableRegistrationPhysical NativeUnrTableRegistrationNext
  NativeUnrTableClientPath
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableInsertCalls NativeUnrTableParked NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Linear Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferAgreement NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource NativeUnrTableDispatch
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeKernelSubtractDiagnostic.
From CppL Require Import NativeUnrTablePathStep NativeUnrTablePathRecurse NativeUnrTablePathFind
  NativeUnrTablePathMove NativeUnrTablePathEmplace NativeUnrTablePathWrite NativeUnrTablePathRepeat.
From CppL Require NativeKernelLinearConstraints NativeKernelLinearMembers NativeKernelLinearFactors
  NativeCxxOrderBridge NativeKernelCheckRefinement Normalize.
From CppL Require Import NativeUnrTablePathBorrow NativeUnrTablePathCoverage NativeUnrTablePathState.
From CppL Require Import NativeUnrTablePathProduct NativeUnrTableRegistrationReads NativeUnrTableRegistrationRange.
From CppL Require NativeUnrTablePathValue NativeKernelLinearVariable NativeKernelLinearLevels NativeKernelLinearSteps
  NativeKernelLinearValueModel NativeKernelLinearConversion.
From CppL Require Import NativeUnrTablePathConversion NativeUnrTablePathBound NativeUnrTableRangeSteps
  NativeUnrTablePathRank NativeUnrTablePathReturn.
From CppL Require Import NativeUnrTablePathPrepared NativeUnrTablePathGuard NativeUnrTablePathContinuation.
From CppL Require Import NativeUnrTablePathConvertScope NativeUnrTablePathOutcome.
From CppL Require Import NativeUnrTablePathConvertReturn.
From CppL Require Typing.
From CppL Require Import NativeUnrTablePathConvertText.
From CppL Require Import NativeUnrTablePathConvertValue NativeUnrTablePathSingleton.
From CppL Require Import NativeUnrTablePathConverted NativeUnrTablePathRangeInsert NativeUnrTablePathRanges
  NativeUnrTableStaticTypes.
From CppL Require Semantics.
From CppL Require Import NativeUnrTablePathConvertTarget NativeUnrTablePathConvertLift.
From CppL Require Import NativeUnrTablePathConvertMachine NativeUnrTablePathWrapTerm
  NativeUnrTableSubtractLoop NativeUnrTableSubtractResult NativeUnrTableSubtractCopy
  NativeUnrTableSubtractText NativeUnrTableSubtractRelease.
From CppL Require Import NativeUnrTablePathWrapText NativeUnrTablePathConvertEqual.
From CppL Require NativeKernelLinearTranslation NativeKernelLogic.
From CppL Require Import NativeUnrTableNaturalInsert.
Import BodySteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).


Local Abbreviation anchored n K := (In (S n) (NativeUnrBufferStack.automatics K)).
Local Abbreviation settled := (Normal (RVal VUnit)).
Definition wrap_clock b := S (S (S b)).

Definition appended_row i M b rs x ix z get cq tree j put full t g answer :=
  let c := S (S b) in let L := working b M 0 rs x in
  let stored := HStore (State [] c) (State L c) (State (memory (blocks get)) (next (blocks get)))
    (operation get) (asked get) in
  exists physical fs ns,
    truns (actual i) kernel_special
      (TRunning (TCall false T_terms (range_method put) (insertion cq (at_cell j) [RVal (V_wide z)]) TReturn)
        [] stored) fs ns (table_end full physical) /\
    put_natural (actual i) T_terms ix (V_wide z) (fun a => HVal (emplaced (Some (at_cell a)) 0)) made_answer
      stored cq 0 tree (map fst rs) ns full physical /\
    ends_alike t (stamped g (result_terms b)) physical answer /\
    requests fs = [(c,0,[Row (i_key T_terms) (i_value T_terms)])].

Definition after_row i entry first plan sigma own K M a d b cont cq rs x ix w op
    ds limits G r St var (done : closing) get tree j put :=
  let z := negative_modulus w in let c := wrap_clock b in let F := Automatic b :: K in
  exists history final answer full t g keys,
    let each := reduced_rows rs ix z answer in
    let N := working b M g each x in
    appended_row i M b rs x ix z get cq tree j put full t g answer /\
    natural_table T_terms full cq 0 t keys /\ holds_terms (memory (blocks full)) t each /\
    expr_same each x (reduced_expression op ix z answer) /\
    (forall result, released (actual i) full cq t result) /\
    match answer with
    | Thrown e => gate_end i entry first own done plan history sigma final Return F N c (Thrown e)
    | Normal _ => exists call,
        reduced_return cont call /\
        gate_end i entry first own done plan history sigma final
          (fun _ => reduced_equality a d b call) F N c settled /\
        NativeKernelLinear.builder_at N a ds limits G r St /\
        fetch N (at_cell (S d)) = Some (enc_expression [(var,1%Z)] 0) /\ S d <> a /\ fits_wide x /\
        member_result i entry history plan sigma own final N c a equal_method
          [RLoc (at_cell (S d));RLoc (at_cell b)] call F ds limits G r RUnit
          (equal_post St var (Linear.eplus op ix z)) done
    end.

Lemma reduced_reply : forall i entry first plan head sigma own h K M a d b cont cq rs x ix w op
    ds limits G r St var done stamp n p f put lo hi j get get_tree,
  let z := negative_modulus w in let c := S (S b) in let F := Automatic b :: K in
  let L := working b M 0 rs x in let cmd := ask_wrap a n p f d put lo hi j cont b w in
  let node := at_host i sigma own h cmd F in let site := (sigma,Running cmd F (State L c)) in
  following first head node -> through_call i entry (table_reply i plan) head site ->
  client_at i node site -> resumes i entry stamp done -> anchored stamp K ->
  a < d -> S d < b -> j < b ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M (at_cell (S d)) = Some (enc_expression [(var,1%Z)] 0) -> fits_index var ->
  fetch M (at_cell j) = Some (V_index ix) -> fits_index ix ->
  expr_same rs x op -> rows_fit rs -> fits_wide x -> Linear.bounded ix op ->
  NativeKernelLinear.machine_width w ->
  natural_table T_terms get cq 0 get_tree (map fst rs) -> rows get_tree = enc_terms rs ->
  after_row i entry first plan sigma own K M a d b cont cq rs x ix w op ds limits G r St var done get get_tree j put.
Proof.
  intros i entry first plan head sigma own h K M a d b cont cq rs x ix w op
    ds limits G r St var done stamp n p f put lo hi j get get_tree z c F L cmd node site.
  intros Walk Run At Finish Slot Low Older Past Model Read Fit Key Index Value Rows Constant Bound Width Table Names.
  assert (Ix : fetch L (at_cell j) = Some (V_index ix)).
  { unfold L,working. rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Past). exact Key. }
  set (ret := reduced_then a n p f d put lo hi j cont b).
  destruct (reduced_insert i plan sigma own h ret F M c get cq get_tree b (at_cell j) ix rs x z put op
    Table Names Value Rows Bound Ix Index (negative_modulus_fits _ Width) At) as
    (full & physical & es & fs & ns & held & result & t & g & keys &
      Path & _ & Price & Cost & Physical & Put & Alike & _ & Charged & Steps & End & New & Held & Same & Release).
  assert (Stored : appended_row i M b rs x ix z get cq get_tree j put full t g result).
  { exists physical,fs,ns. exact (conj Physical (conj Put (conj Alike (eq_trans Price Cost)))). }
  pose proof (extend_part _ _ _ _ _ _ Walk (physical_member _ _ _ _ _ Path) Price) as Follow.
  pose proof (course_app _ _ _ _ _ _ _ _ _ _ _ (proj1 Run) (proj1 Steps)) as Along.
  pose proof (keep_course _ _ _ _ _ Along ltac:(destruct result; intros [Bad|Bad]; discriminate)) as Whole.
  destruct result as [v|e].
  2: { exists (head ++ es),held,(Thrown e),full,t,g,keys.
    split; [exact Stored|]. split; [exact New|]. split; [exact Held|]. split; [exact Same|]. split; [exact Release|].
    split; [exact Follow|]. split; [exact Whole|]. split; [exact End|].
    exact (Finish _ _ _ Whole (or_intror Slot)). }
  set (each := rs ++ [(ix,z)]). set (N := working b M g each x).
  assert (Builder : NativeKernelLinear.builder_at N a ds limits G r St)
    by (apply builder_above; [exact Model|lia]).
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & ReadBuilder).
  destruct (call_reduced (actual i) a n p f d put lo hi j cont b F N (wrap_clock b) fields ReadBuilder)
    as (call & Accepted & Text).
  set (code := after_reduced a n p f d put lo hi j cont b reduced_equal).
  set (execute := reduced_equality a d b call).
  destruct (client_progress i entry (head ++ es) plan sigma own held code F N (wrap_clock b)
    (fun _ => execute) F (State N (wrap_clock b)) settled [] Whole End Text)
    as (tail & events & final & Quiet & Free & Trace & Through & Ready).
  exists ((head ++ es) ++ tail),final,(Normal v),full,t,g,keys.
  split; [exact Stored|]. split; [exact New|]. split; [exact Held|]. split; [exact Same|]. split; [exact Release|].
  exists call. split; [exact Accepted|]. split.
  { split; [eapply extend_part; [exact Follow|exact (physical_client _ _ _ Trace)|now rewrite Quiet]|].
    split; [exact Through|]. split; [exact Ready|]. exact (Finish _ _ _ Through (or_intror Slot)). }
  assert (Original : fetch N (at_cell (S d)) = Some (enc_expression [(var,1%Z)] 0)).
  { unfold N,working. rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Older). exact Read. }
  split; [exact Builder|]. split; [exact Original|]. split; [lia|]. split; [exact Constant|].
  assert (Left : NativeKernelLinear.expression_at N a (RLoc (at_cell (S d))) (Linear.evar var)).
  { exists [(var,1%Z)],0%Z. split; [exact Original|].
    split; [change (S d <> a); lia|]. split; [|split; [now apply NativeKernelLinearVariable.evar_rows_fit|
      unfold fits_wide; lia]]. apply NativeKernelLinearTranslation.same_equiv. apply NativeKernelLinearVariable.evar_same. }
  assert (Right : NativeKernelLinear.expression_at N a (RLoc (at_cell b)) (Linear.eplus op ix z)).
  { exists each,x. split; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|].
    split; [change (b <> a); lia|]. split; [apply NativeKernelLinearTranslation.same_equiv; exact Same|].
    split; [exact (proj1 (proj2 (proj2 (proj2 (proj2 Held)))))|exact Constant]. }
  exact (project_member i entry _ plan sigma own final N (wrap_clock b) a equal_method
    [RLoc (at_cell (S d));RLoc (at_cell b)] call F ds limits G r RUnit
    (equal_post St var (Linear.eplus op ix z)) St stamp done Through Ready Builder Finish (or_intror Slot)
    (fun E => NativeKernelLinearConstraints.equal_at ds limits G N (wrap_clock b) a r St _ _ _ _
       (NativeUnrRun.choosing_as E) (running_below _ _ _ _ _ _ _ _ Ready) ltac:(unfold wrap_clock;lia)
       Builder Left Right)).
Qed.

Definition reduction_result i entry first plan sigma own K M a d cont rs x ix w op
    ds limits G r St var (done : closing) j put c store vs tree :=
  let b := copied_clock c rs x in
  exists ready,
    copied_to (actual i) store vs tree rs x ready /\
    match copy_refusal (actual i) c rs x with
    | Some e => exists history final,
        gate_end i entry first own done plan history sigma final Return K M b (Thrown e)
    | None => exists get cq copied,
        ready = ready_header get cq /\ next (client get) = b /\
        NativeKernelOrderedTableCopy.copy_of tree copied /\
        natural_table T_terms get cq 0 copied (map fst rs) /\ rows copied = enc_terms rs /\
        after_row i entry first plan sigma own K M a d b cont cq rs x ix w op
          ds limits G r St var done get copied j put
    end.

Theorem copy_operand : forall i entry first plan head sigma own h K M a d cont rs x ix w sign op
    ds limits G r St var done stamp n p f put lo hi j c store vs tree,
  let cmd := reduced_source a n p f d put lo hi j cont in
  let node := at_host i sigma own h cmd K in let site := (sigma,Running cmd K (State M c)) in
  following first head node -> through_call i entry (table_reply i plan) head site ->
  client_at i node site -> resumes i entry stamp done -> anchored stamp K ->
  a < d -> NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M (at_cell (S d)) = Some (enc_expression [(var,1%Z)] 0) -> fits_index var ->
  fetch M (at_cell j) = Some (V_index ix) -> fits_index ix ->
  lookup d M = Some (Cell 0 (operand_box true (enc_expression rs x))) ->
  fetch M (target_place p) = Some (type_value w sign) ->
  expr_same rs x op -> rows_fit rs -> fits_wide x -> Linear.bounded ix op ->
  NativeKernelLinear.machine_width w ->
  spot_fetch store vs = Some (expression_at tree x) -> next (client store) = c ->
  holds_terms (memory (blocks store)) tree rs ->
  NativeCxxLogic.below (next (blocks store)) (memory (blocks store)) ->
  reduction_result i entry first plan sigma own K M a d cont rs x ix w op
    ds limits G r St var done j put c store vs tree.
Proof.
  intros i entry first plan head sigma own h K M a d cont rs x ix w sign op
    ds limits G r St var done stamp n p f put lo hi j c store vs tree cmd node site.
  intros Walk Run At Finish Slot Low Model Read Fit Key Index CellAt Target
    Value Rows Constant Bound Width Get Clock Held Below.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Old.
  destruct (copy_result (actual i) _ _ _ _ _ Get Held Below) as [ready Copy].
  exists ready. split; [exact Copy|].
  destruct Copy as (copy_events & ns & CopyRun & CopySafe & Paid & Outcome).
  rewrite Clock in Outcome.
  pose proof (reduced_prefix (actual i) a n p f d put lo hi j cont K M c rs x w sign CellAt Target Width Old) as Text.
  set (b := copied_clock c rs x) in *.
  destruct (copy_refusal (actual i) c rs x) as [e|] eqn:Serve.
  - destruct (client_progress i entry head plan sigma own h cmd K M c Return K (State M b)
      (Thrown e) _ Run At Text)
      as (es & events & final & Cost & Free & Trace & Through & End).
    exists (head ++ es),final.
    split; [eapply extend_part; [exact Walk|exact (physical_client _ _ _ Trace)|now rewrite Cost]|].
    split; [exact Through|]. split; [exact End|]. exact (Finish _ _ _ Through Slot).
  - destruct Outcome as (get & cq & copied & Active & Cost & Same & Table & Names).
    exists get,cq,copied. split; [exact Active|]. split; [exact Cost|]. split; [exact Same|].
    split; [exact Table|]. split; [exact Names|].
    assert (Later : c <= b) by (unfold b,copied_clock; destruct (owns_storage _);lia).
    set (next_call := ask_wrap a n p f d put lo hi j cont b w).
    destruct (client_progress i entry head plan sigma own h cmd K M c (fun _ => next_call)
      (Automatic b :: K) (State (working b M 0 rs x) (S (S b))) settled _ Run At Text)
      as (es & events & final & Bill & Free & Trace & Through & End).
    pose proof (extend_part _ _ _ _ _ _ Walk (physical_client _ _ _ Trace) (eq_trans Free (eq_sym Bill))) as Follow.
    exact (reduced_reply i entry first plan (head ++ es) sigma own final K M a d b cont cq rs x ix w op
      ds limits G r St var done stamp n p f put lo hi j get copied Follow Through End Finish Slot Low
      (Nat.lt_le_trans _ _ _ (NativeCxxLogic.fetch_root _ _ _ _ Read Old) Later)
      (Nat.lt_le_trans _ _ _ (NativeCxxLogic.fetch_root _ _ _ _ Key Old) Later)
      Model Read Fit Key Index Value Rows Constant Bound Width Table Names).
Qed.

(* A conversion can use the copy returned by #440 in either equality or
   wrap. Keep its header, the actual selector policy, and the complete
   suffix of the request stream after that copy. *)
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
From CppL Require Import NativeUnrTablePathWrapCopy.
From CppL Require NativeUnrTableFactory.
From CppL Require Import NativeUnrTablePathWrapPush.
From CppL Require Import NativeUnrTablePathWrapStore.
From CppL Require Import NativeUnrTablePathWrapIndex.
From CppL Require Import NativeUnrTablePathWrapExit NativeUnrTablePathWrapEntry NativeUnrTablePathWrapDonor
  NativeUnrTablePathWrapSources NativeUnrTablePathEqualityCall.
From CppL Require Import NativeUnrTablePathWrapFinish NativeUnrTablePathFloorReturn
  NativeUnrTablePathEqualityText NativeUnrTablePathEquality NativeUnrTablePathConvertDispatch NativeUnrTablePathConvertInsert.
Import BodySteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Definition returned_to i entry start own k K a r :=
  exists plan history tau held H f result,
    let target := (tau,ends k K (State H f) result) in
    let final := response_point (actual i) tau own held k K result 0 in
    following start history final /\ through_call i entry (table_reply i plan) history target /\
    client_at i final target /\ NativeKernelLinear.level_at H a (S r).

Lemma return_after : forall i entry start plan head sigma own h call F M d prior k K a r costs finish result,
  following start head (response_point (actual i) sigma own h call F prior 0) ->
  operand_exit i entry plan head sigma own h call F M d prior k K a r costs finish result ->
  returned_to i entry start own k K a r.
Proof.
  intros * Before (es & events & held & H & Source & Host & Walk & _ & Run & Seen & Level).
  exists plan,(head ++ es),sigma,held,H,finish,result.
  split; [|exact (conj Run (conj Seen Level))].
  exact (extend_part _ _ _ _ _ _ Before (physical_client _ _ _ Walk) (eq_trans Host (eq_sym Source))).
Qed.

Lemma return_gate : forall i entry start plan sigma own k K a r c prior result done,
  gate_returns i entry start plan sigma own k K a r c prior result done ->
  returned_to i entry start own k K a r.
Proof.
  intros * (head & h & call & F & M & (Back & _) & Exit).
  exact (return_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Back Exit).
Qed.

Lemma from_later : forall i entry start head node own k K a r,
  following start head node ->
  returned_to i entry (node,head) own k K a r ->
  returned_to i entry start own k K a r.
Proof.
  intros * Before (plan & history & tau & held & H & f & result &
    (es & -> & events & Path & Cost) & Rest).
  exists plan,(head ++ es),tau,held,H,f,result.
  exact (conj (extend_part _ _ _ _ _ _ Before Path Cost) Rest).
Qed.

(* Run the physical equality on the two actual donors. *)
Lemma return_comparison : forall i entry start plan head sigma own h F M c a d ix p rs z call k K r
    B w right full left,
  following start head (at_host i sigma own h (NativeUnrTablePathEqualityText.equality a (at_cell (S d)) p call) F) ->
  converted_table full left ix ->
  compared_return i entry plan head sigma own h F M c a d ix p rs z call k K r B w right ->
  returned_to i entry start own k K a r.
Proof.
  intros * Before Single Compare.
  destruct (Compare full left Single (turn (actual i))) as
    (es & Q & tick & result & saved & g & H & cs & tag & _ & _ & _ &
     (events & Walk & Cost) & _ & _ & _ & _ & _ & Leave).
  exact (return_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (extend_part _ _ _ _ _ _ Before Walk Cost) Leave).
Qed.

Lemma return_direct : forall i entry start plan head sigma own h k K a N n ix r f fw fs d v p c op ds limits G St
    done full left rs z donor q tree,
  let F := operand_stack f d (conversion_stack n k K) in
  following start head (at_host i sigma own h (converted_tail a n p f d equal_result) F) ->
  converted_table full left ix -> v = enc_expression rs z ->
  operand_handoff (actual i) donor q tree rs z ->
  equal_delivery i entry plan head sigma own h k K a N n ix r f fw fs d v p c op ds limits G St done ->
  returned_to i entry start own k K a r.
Proof.
  intros * Before Single -> Donor
    (call & es & events & saved & _ & Empty & Free & Walk & _ & _ & (ys & x & Eq & Use) & _).
  injection Eq as Rows ZEq. apply terms_inj in Rows. subst ys x.
  destruct (proj2 (proj2 (proj1 Use)) donor q tree Donor) as (_ & _ & _ & Comparison).
  exact (return_comparison _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (extend_part _ _ _ _ _ _ Before (physical_client _ _ _ Walk) (eq_trans Free (eq_sym Empty)))
    Single Comparison).
Qed.

(* Both kinds of wrap use the donor returned by the operand. The
   intermediate gates already include every step from their start. *)
Lemma return_wrap : forall i entry first plan sigma own k K a d put c w s x expr ds limits G r St ix rs z done
    full left donor q tree,
  converted_table full left ix -> operand_handoff (actual i) donor q tree rs z ->
  finished_index i entry first plan sigma own k K a d put c w s x expr ds limits G r St ix rs z done ->
  returned_to i entry first own k K a r.
Proof.
  intros * Single Donor Start.
  unfold finished_index in Start.
  destruct (too_large (List.length (Linear.svars St))).
  { eapply return_gate; exact Start. }
  unfold finished_push in Start.
  destruct (serve (actual i) (S (S (S c))) 0 (wrap_copy x)).
  { eapply return_gate; exact Start. }
  destruct Start as (xs & _ & Next).
  destruct (serve (actual i) (quotient_cell (S (S c))) 0 (variable_cost xs)).
  { eapply return_gate; exact Next. }
  destruct Next as (head & h & call & F & N & _ & Use).
  destruct (proj2 (proj2 (proj1 Use)) donor q tree Donor) as (_ & _ & _ & ready & Taken & Copy).
  destruct (copy_refusal (actual i) (S (quotient_cell (S (S c)))) rs z).
  { eapply return_gate; exact Copy. }
  destruct Copy as (get & cq & copied & _ & _ & _ & M & answer & final & t & g & Row & Released & End).
  destruct answer as [value|e]; [|eapply return_gate; exact End].
  destruct End as (trace & saved & ret & L & (Path & _) & Compare & _).
  exact (return_comparison _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path Single Compare).
Qed.

(* Relate evidence to this return. A failed allocation during range
   insertion unwinds before the conversion can publish its result. *)
Definition returned_with i entry start own k K a r (post : list (nat * cell) -> rv -> Prop) :=
  exists plan history tau held H f result,
    let target := (tau,ends k K (State H f) result) in
    let final := response_point (actual i) tau own held k K result 0 in
    following start history final /\ through_call i entry (table_reply i plan) history target /\
    client_at i final target /\ NativeKernelLinear.level_at H a (S r) /\
    forall y, result = Normal y -> post H y.

Lemma return_known : forall i entry start own k K a r (P : Prop),
  P -> returned_to i entry start own k K a r ->
  returned_with i entry start own k K a r (fun _ _ => P).
Proof.
  intros * Fact (plan & history & tau & held & H & c & result & Path & Run & Seen & Level).
  exists plan,history,tau,held,H,c,result.
  exact (conj Path (conj Run (conj Seen (conj Level (fun _ _ => Fact))))).
Qed.

Lemma return_thrown : forall i entry start plan head sigma own h call F M d prior k K a r costs finish e post,
  following start head (response_point (actual i) sigma own h call F prior 0) ->
  operand_exit i entry plan head sigma own h call F M d prior k K a r costs finish (Thrown e) ->
  returned_with i entry start own k K a r post.
Proof.
  intros * Before (es & events & held & H & Source & Host & Walk & _ & Run & Seen & Level).
  exists plan,(head ++ es),sigma,held,H,finish,(Thrown e).
  split; [|split; [exact Run|]; split; [exact Seen|]; split; [exact Level|discriminate]].
  exact (extend_part _ _ _ _ _ _ Before (physical_client _ _ _ Walk) (eq_trans Host (eq_sym Source))).
Qed.

Definition installed_range a ds limits G r U ix fw fs cq gq :=
  exists L B m tree,
    NativeKernelLinear.builder_at L a ds limits G r
      (Linear.with_range U ix (lo_bound fw fs,hi_bound fw fs)) /\ range_link a L B m cq gq tree.

Definition machine_install w sign fw fs :=
  match fw with
  | 0 => false
  | S _ => covers_min w sign fw fs && covers_max w sign fw fs
  end.

Definition conversion_install w sign fw fs :=
  match w with
  | 0 => match fw with 0 => false | S _ => true end
  | S _ => machine_install w sign fw fs
  end.

Lemma return_ranges : forall i entry start plan head sigma own h k K a N n ix r f fw fs d v p c expr
    ds limits G St done pair full left rs z donor q tree B m cq gq t,
  let F := operand_stack f d (conversion_stack n k K) in
  let L := read_heap a N n ix r f fw fs in
  following start head (at_host i sigma own h (keep_bounds pair a n p f d fw fs) F) ->
  converted_table full left ix -> v = enc_expression rs z ->
  operand_handoff (actual i) donor q tree rs z ->
  range_link a (completed_heap L ix d v) B m cq gq t ->
  ranges_to_equal i entry plan head sigma own h k K a N n ix r f fw fs d v p c expr
    ds limits G St done pair ->
  returned_with i entry start own k K a r (fun _ _ => installed_range a ds limits G r St ix fw fs cq gq).
Proof.
  intros * Before Single Value Donor Range Put.
  destruct (Put (autos donor) B m (operation donor) (asked donor) cq gq t Range) as
    (es & path & held & H & tick & result & next & t' & Walk & Safe & Same & _ & _ & _ &
     Link & Paid & _ & Model & End).
  pose proof (extend_part _ _ _ _ _ _ Before (physical_member _ _ _ _ _ Walk) Same) as Prefix.
  destruct result as [out|e].
  - apply return_known; [do 4 eexists; exact (conj Model Link)|].
    exact (return_direct i entry start plan (head ++ es) sigma own held k K a H n ix r f fw fs d v p tick expr
      ds limits G _ done full left rs z donor q tree Prefix Single Value Donor End).
  - eapply return_thrown; [exact Prefix|exact End].
Qed.

Lemma return_machine : forall i entry start plan head sigma own h k K a N n ix r f fw fs d v p next w sign x expr
    ds limits G U done full left rs z donor q tree B m cq gq t,
  let F := operand_stack f d (conversion_stack n k K) in
  let L := read_heap a N n ix r f fw fs in
  following start head (at_host i sigma own h (converted_tail a n p f d next) F) ->
  converted_table full left ix -> v = enc_expression rs z ->
  operand_handoff (actual i) donor q tree rs z ->
  range_link a (completed_heap L ix d v) B m cq gq t ->
  machine_route (fun R => R) i entry plan head sigma own h k K a N n ix r f fw fs d v p next w sign x expr
    ds limits G U done ->
  returned_with i entry start own k K a r
    (fun _ _ => if machine_install w sign fw fs then installed_range a ds limits G r U ix fw fs cq gq else True).
Proof.
  intros * Before Single Value Donor Range (body & rest & es & events & held & _ & Empty &
    Free & Walk & _ & _ & _ & End).
  pose proof (extend_part _ _ _ _ _ _ Before (physical_client _ _ _ Walk) (eq_trans Free (eq_sym Empty))) as Prefix.
  destruct fw as [|fw].
  - apply return_known; [exact I|].
    destruct End as (_ & ys & y & Eq & _ & _ & Wrap).
    rewrite Value in Eq. injection Eq as Rows ZEq. apply terms_inj in Rows. subst ys y.
    refine (from_later _ _ _ _ _ _ _ _ _ _ Prefix _).
    eapply return_wrap; [exact Single|exact Donor|exact Wrap].
  - unfold machine_next in Prefix. unfold machine_install.
    destruct (covers_min w sign (S fw) fs && covers_max w sign (S fw) fs) eqn:Test.
    + exact (return_ranges i entry start plan (head ++ es) sigma own held k K a N n ix r f (S fw) fs d v p _
        expr ds limits G U done true full left rs z donor q tree B m cq gq t Prefix Single Value Donor Range End).
    + apply return_known; [exact I|].
      destruct End as (_ & Bounds).
      destruct (Bounds (turn (actual i))) as (tail & tau & lo & hi & saved & _ & _ & _ & _ & _ &
        _ & _ & _ & ys & y & Eq & _ & _ & Wrap).
      rewrite Value in Eq. injection Eq as Rows ZEq. apply terms_inj in Rows. subst ys y.
      refine (from_later _ _ _ _ _ _ _ _ _ _ Prefix _).
      eapply return_wrap; [exact Single|exact Donor|exact Wrap].
Qed.

Lemma return_filled : forall i entry plan head sigma own h k K a N n ix r f fw fs d v p rest w sign x expr
    ds limits G U done rs z donor q tree B m cq gq t,
  let L := read_heap a N n ix r f fw fs in
  let opening := Begin (operand_box true v) (operand_tail a n p f (inspect_operand rest)) in
  let first := at_host i sigma own h opening (reading_stack f (conversion_stack n k K)) in
  a < d -> v = enc_expression rs z -> operand_handoff (actual i) donor q tree rs z ->
  range_link a L B m cq gq t ->
  filled_by (fun R => R) i entry plan head sigma own h k K a N n ix r f fw fs d v p rest w sign x expr
    ds limits G U done ->
  returned_with i entry (first,head) own k K a r
    (fun _ _ => if conversion_install w sign fw fs then installed_range a ds limits G r U ix fw fs cq gq else True).
Proof.
  intros * Low Value Donor Range Fill.
  assert (Link : range_link a (completed_heap L ix d v) B m cq gq t).
  { destruct Range as (Table & Below & Read). split; [exact Table|]. split; [exact Below|].
    unfold completed_heap,operand_store.
    rewrite !NativeCxxLogic.fetch_there by (change (root _) with a;lia). exact Read. }
  unfold filled_by in Fill. cbv zeta in Fill. unfold single_result in Fill.
  destruct (serve (actual i) (S (S (S d))) 0 [Row (i_key T_terms) (i_value T_terms)]) as [e|].
  - destruct Fill as (es & path & held & Walk & Same & _ & _ & _ & Exit).
    eapply return_thrown; [exact (extend_part _ _ _ _ _ _ (follow_here first head) Walk Same)|exact Exit].
  - destruct Fill as (es & path & held & Walk & Same & _ & _ & _ &
      (before & after & saved & earlier & events & full & answer & left & _ & _ & _ & Single) &
      next & ns & steps & last & _ & Empty & Free & Walk' & _ & _ & _ & _ & _ & _ & _ & _ & _ & End).
    pose proof (extend_part _ _ _ _ _ _ (follow_here first head) Walk Same) as Prefix.
    pose proof (extend_part _ _ _ _ _ _ Prefix (physical_client _ _ _ Walk')
      (eq_trans Free (eq_sym Empty))) as Moved.
    destruct w as [|w].
    + destruct fw as [|fw].
      * apply return_known; [exact I|].
        exact (return_direct i entry (first,head) plan _ sigma own last k K a N n ix r f 0 fs d v p _
          expr ds limits G U done full left rs z donor q tree Moved Single Value Donor End).
      * exact (return_ranges i entry (first,head) plan _ sigma own last k K a N n ix r f (S fw) fs d v p _
          expr ds limits G U done false full left rs z donor q tree B m cq gq t Moved Single Value Donor Link End).
    + exact (return_machine i entry (first,head) plan _ sigma own last k K a N n ix r f fw fs d v p next
        (S w) sign x expr ds limits G U done full left rs z donor q tree B m cq gq t
        Moved Single Value Donor Link (proj2 End)).
Qed.

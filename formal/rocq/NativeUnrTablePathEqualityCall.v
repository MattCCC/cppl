(* The comparison leaves every field outside system_.constraints alone.
   Use the fresh singleton of converted as the first donor in either
   conversion branch and restore the caller's actual Builder level. *)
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
From CppL Require Linear LinearCanonical Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues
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
From CppL Require Import NativeUnrTablePathConvertTarget.
From CppL Require NativeKernelLinearTranslation.
From CppL Require Import NativeUnrTablePathBefore NativeUnrTablePathEqualityText NativeUnrTablePathEquality
  NativeUnrTableRegistrationOwnership NativeUnrTableSubtractRelease.
Import BodySteps.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.

Lemma builder_arranged : forall M a ds limits G r U,
  NativeKernelLinear.builder_at M a ds limits G r U -> arranged a M.
Proof.
  intros * Builder.
  destruct (NativeKernelLinearValues.builder_at_parts _ _ _ _ _ _ _ Builder)
    as (g & pc & pl & lv & hints & vt & xt & dt & rt & Look & _).
  exists g,(Surroundings (VRef pc) lv (VRef pl) (enc_fuel r)
    (VVec (RClass C_ArithmeticVariable) (NativeKernelLinearValues.enc_vars (Linear.svars U) hints))
    [(F_disjunctions,VVec (RVec (RClass C_LinearConstraint))
       (map enc_disjunction (map LinearCanonical.canonical_pair (Linear.sdisj U))))]
    [(F_variables_,map_value T_variables (map var_row vt));
     (F_values_,map_value T_values (map value_row xt));
     (F_divisions_,map_value T_divisions (map division_row dt));
     (F_ranges_,map_value T_ranges (map range_row rt))]),
    (map enc_constraint (map LinearCanonical.canonical (Linear.scons U))). exact Look.
Qed.

Definition unit_answer (r : ending rv) :=
  match r with
  | Normal v => exists ok payload, v = RVal (VExp RUnit (RClass C_CoreError) ok payload)
  | Thrown _ => True
  end.

Lemma changed_constraints : forall a M g H cs z N result,
  lookup a M = Some (Cell g (around H cs)) ->
  before_update a M g H cs z N result ->
  (exists tag xs, N = update a (Cell tag (around H xs)) M) /\ unit_answer result.
Proof.
  intros * Get Post.
  assert (Same : M = update a (Cell g (around H cs)) M) by (symmetry;now apply update_same).
  destruct result as [out|e].
  - destruct Post as [[-> [rows Eq]]|(msg & _ & -> & ->)].
    + split; [do 2 eexists;exact Eq|exists true,VUnit;reflexivity].
    + split; [exists g,cs;exact Same|exists false,(NativeKernelSubtractDiagnostic.malformed msg);reflexivity].
  - change (N = M) in Post. subst N. split; [exists g,cs;exact Same|exact I].
Qed.

Lemma equality_frame : forall E a M n g H cs lhs rhs x y A p l B q t N result c,
  lookup a M = Some (Cell g (around H cs)) ->
  equal_effect E a M n g H cs lhs rhs x y A p l B q t N result c ->
  (exists tag xs, N = update a (Cell tag (around H xs)) M) /\ unit_answer result.
Proof.
  intros * Get (R & f & prior & [First _] & Rest).
  pose proof (changed_constraints _ _ _ _ _ _ _ _ Get First) as One.
  destruct prior as [out|e].
  - destruct First as [[-> _]|(msg & _ & -> & _)].
    + destruct Rest as (rows & Put & Second & _).
      assert (Updated : lookup a R = Some (Cell (S g) (around H
        (cs ++ [NativeUnrTableFinishText.constraint_value (NativeUnrTableFinishInvocation.kept_pairs rows) (x-y+0)])))).
      { rewrite Put. exact (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Get). }
      pose proof (changed_constraints _ _ _ _ _ _ _ _ Updated Second)
        as ([g' [xs Eq]] & Unit).
      split; [exists g',xs; now rewrite Eq,Put,NativeCxxHeapLogic.update_update|exact Unit].
    + destruct Rest as [-> ->]. exact One.
  - destruct Rest as [-> ->]. exact One.
Qed.

Definition converted_table h t ix :=
  natural_table T_terms h 0 0 t [ix] /\ rows t = [(V_index ix,V_wide 1)] /\ cells t = [1].

Definition expression_view M d c h t tag x :=
  HStore (State [] c) (State (update d (Cell tag (expression_at t x)) M) c)
    (blocks h) (operation h) (asked h).
Lemma view_at : forall M d c h t tag x v,
  lookup d M = Some (Cell tag v) ->
  spot_fetch (expression_view M d c h t tag x) (Auto (at_cell d)) = Some (expression_at t x).
Proof.
  intros * Get. exact (NativeCxxHeapLogic.fetch_cell _ _ _ _
    (NativeCxxHeapLogic.lookup_update_same d (Cell tag (expression_at t x)) M _ Get)).
Qed.

Definition compared_return i entry plan head sigma own h F M c a d ix p rs z call k K r B w right :=
  let cmd := equality a (at_cell (S d)) p call in
  let site := (sigma,Running cmd F (State M c)) in let initial := at_host i sigma own h cmd F in
  forall full left, converted_table full left ix ->
  forall policy, exists qs Q tick result saved g H cs tag,
    let start := expression_view M (S d) c full left tag 0 in
    let response := response_point (actual i) sigma own saved call F result 0 in
    let target := (sigma,ends call F (State Q tick) result) in
    let picks := combine_turns site plan policy in
    lookup (S d) M = Some (Cell tag (enc_expression [(ix,1%Z)] 0)) /\
    lookup a M = Some (Cell g (around H cs)) /\
    equal_effect (actual i) a M c g H cs [(ix,1%Z)] rs 0 z start (Auto (at_cell (S d))) left
      B w right Q result tick /\
    followed initial qs response /\ NativeUnrTableStack.charged (actual i) result (requests qs) /\
    through_call i site (table_reply i policy) qs target /\
    through_call i entry (table_reply i picks) (head ++ qs) target /\ client_at i response target /\
    bound_view a M Q /\
    operand_exit i entry picks (head ++ qs) sigma own saved call F Q tick result k K a r [] tick result.

Theorem run_comparison : forall i entry plan head sigma own h F M c a d ix p rs z call k K r B w right ds limits G U,
  let cmd := equality a (at_cell (S d)) p call in
  let site := (sigma,Running cmd F (State M c)) in let initial := at_host i sigma own h cmd F in
  NativeKernelLinear.builder_at M a ds limits G r U ->
  fetch M (at_cell (S d)) = Some (enc_expression [(ix,1%Z)] 0) -> S d <> a ->
  fetch M p = Some (enc_expression rs z) -> root p <> a -> fits_wide z ->
  spot_fetch B w = Some (expression_at right z) ->
  holds_terms (memory (blocks B)) right rs -> NativeCxxLogic.below (next (blocks B)) (memory (blocks B)) ->
  through_call i entry (table_reply i plan) head site -> client_at i initial site ->
  (forall picks steps saved Q tick result cell,
    Q = update a cell M -> NativeKernelLinear.level_at Q a r -> unit_answer result ->
    through_call i entry (table_reply i picks) steps (sigma,ends call F (State Q tick) result) ->
    client_at i (response_point (actual i) sigma own saved call F result 0)
      (sigma,ends call F (State Q tick) result) ->
    operand_exit i entry picks steps sigma own saved call F Q tick result k K a r [] tick result) ->
  compared_return i entry plan head sigma own h F M c a d ix p rs z call k K r B w right.
Proof.
  intros * Builder Read Apart Value Other Fit See Held Low Before At Leave full left [Table [Rows _]] policy.
  destruct (builder_arranged _ _ _ _ _ _ _ Builder) as (g & H & cs & Get).
  destruct (lookup (S d) M) as [[tag v]|] eqn:Left.
  2: { unfold fetch in Read. cbn [root at_cell] in Read. now rewrite Left in Read. }
  assert (Eq : v = enc_expression [(ix,1%Z)] 0).
  { rewrite (NativeCxxHeapLogic.fetch_cell _ _ _ _ Left) in Read. now injection Read. }
  subst v.
  pose proof (singleton_held _ _ _ _ _ Table Rows ltac:(unfold fits_wide;lia)) as Single.
  set (A := expression_view M (S d) c full left tag 0).
  destruct (equality_invoked i policy sigma own h F M c a (at_cell (S d)) p [(ix,1%Z)] rs 0 z call
    A (Auto (at_cell (S d))) left B w right g H cs Get Read Value Apart Other ltac:(unfold fits_wide;lia) Fit
    (view_at _ _ _ _ _ _ _ _ Left) Single (proj2 (proj2 (proj2 (proj2 Table)))) See Held Low At)
    as (Q & tick & result & Effect & qs & events & saved & Path & Same & Through & End & Paid).
  pose proof (join_same _ _ _ _ _ _ _ _ Before Through
    ltac:(destruct result;intros [Bad|Bad];discriminate Bad)) as All.
  destruct (equality_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Get Effect) as ([new [xs Written]] & Shape).
  assert (View : bound_view a M Q).
  { exact (completed_view _ _ _ _ _ 0 (State Q tick) Get (ex_intro _ new
      (ex_intro _ xs (conj Written (Nat.le_0_l _))))). }
  assert (Level : NativeKernelLinear.level_at Q a r).
  { pose proof (proj1 (proj2 (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Builder))) as Saved.
    unfold NativeKernelLinear.level_at. rewrite Written.
    unfold fetch in Saved |- *. cbn [NativeKernelLinearRanges.fuel_place NativeCxxValue.member at_cell root] in Saved |- *.
    rewrite Get in Saved. rewrite (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Get). exact Saved. }
  exists qs,Q,tick,result,saved,g,H,cs,tag. split; [reflexivity|]. split; [exact Get|].
  split; [exact Effect|]. split; [now exists events|]. split; [exact Paid|].
  split; [exact Through|]. split; [exact All|]. split; [exact End|]. split; [exact View|].
  exact (Leave _ _ _ _ _ _ _ Written Level Shape All End).
Qed.

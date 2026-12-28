(* The first comparison either finishes the call or appends exactly one
   constraint before the second comparison. Both use the same policy.
   Keep the table copy, consumption and disposal witness on each path. *)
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
From CppL Require NativeUnrTablePathRepeat NativeKernelSubtractDiagnostic.
From CppL Require Import NativeUnrTableSubtractText NativeUnrTableSubtractRange.
From CppL Require Import NativeUnrTableNaturalInsert NativeUnrTableScaleMultiply NativeUnrTableScaleProduct NativeUnrTableScaleTurn.
From CppL Require Import NativeUnrTableScaleText NativeUnrTableSubtractCopy NativeUnrTableSubtractInvocation.
From CppL Require NativeUnrTableRegistrationRange.
From CppL Require Import NativeUnrTableFinishText.
From CppL Require Import NativeUnrTableBuildText NativeUnrTableBuildOwner NativeUnrTableFinishInvocation
  NativeUnrTableRegistrationOwnership NativeUnrTableSubtractRelease.
From CppL Require NativeKernelOrderedTableRemovePure NativeUnrTableRegistrationReads.
From CppL Require Import NativeUnrTableRegistrationInput NativeUnrTableRegistrationBound NativeUnrTableBuildConstrain
  NativeUnrTableBuildPrefixExit NativeUnrTableBuildEmpty.
From CppL Require NativeUnrTablePathConvertScope.
From CppL Require Import NativeUnrTablePathBefore NativeUnrTablePathEqualityText.
From CppL Require NativeKernelLinearConstraints.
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
Local Abbreviation diagnostic_cost := NativeUnrTablePathRepeat.diagnostic_cost.
Local Abbreviation kernel_marks := NativeUnrRun.kernel_marks.
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class
  NativeUnrMarks.table_entry NativeUnrMarks.given_here.

Definition comparison_effect E a M n g H cs lhs x y store vs t N result c :=
  before_update a M g H cs (x-y+0) N result /\
  exists ready prior d cost,
    copied_to E (at_clock store (S n)) vs t lhs x ready /\
    after_copy E (S n) lhs x y ready prior /\
    before_effect E a M g H cs x y 0 ready d prior cost c N result.

Definition equal_effect E a M n g H cs lhs rhs x y A p l B q r N result c :=
  exists R f prior,
    comparison_effect E a M n g H cs lhs x y A p l R prior f /\
    match prior with
    | Normal (RVal (VExp _ _ true _)) =>
        exists rows,
          let written := cs ++ [constraint_value (kept_pairs rows) (x-y+0)] in
          R = update a (Cell (S g) (around H written)) M /\
          comparison_effect E a R (S f) (S g) H written rhs y x B q r N result c
    | _ => N = R /\ result = prior
    end.

Definition equal_path i u sigma own initial origin ret K N c result :=
  exists es events final,
    let target := (sigma,ends ret K (State N c) result) in
    let finish := response_point (actual i) sigma own final ret K result 0 in
    physical_path initial events finish /\ requests events = requests es /\
    through_call i origin (table_reply i u) es target /\ client_at i finish target /\
    charged (actual i) result (requests es).

Lemma equality_leave : forall i u sigma own initial origin ret K N c result call saved es events f,
  let point := response_point (actual i) sigma own saved call (Caller ret::K) result 0 in
  let src := (sigma,ends call (Caller ret::K) (State N c) result) in
  physical_path initial events point -> requests events = requests es ->
  through_call i origin (table_reply i u) es src -> client_at i point src ->
  charged (actual i) result (requests es) ->
  passage (actual i) [] (snd src) (ends ret K (State N f) result) ->
  equal_path i u sigma own initial origin ret K N f result.
Proof.
  intros * Path Price Run At Charge Text.
  destruct (response_progress i origin es u sigma own saved call (Caller ret::K)
    N c result ret K (State N f) result [] Run At Text)
    as (qs & fs & final & No & Free & Walk & Through & End).
  exists (es ++ qs),(events ++ fs),final. split.
  - eapply physical_join; [exact Path|now apply physical_client].
  - split; [eapply charges_app; [exact Price|now rewrite Free]|].
    split; [exact Through|]. split; [exact End|].
    unfold requests in *. now rewrite flat_map_app,No,app_nil_r.
Qed.

Lemma second_comparison : forall i u sigma own initial origin ret K R f a q p rhs lhs y x
    B w right left A g H cs saved es events,
  let cmd := comparison a q p second_reply in
  let site := (sigma,Running cmd (Caller ret::K) (State R (S f))) in
  let node := at_host i sigma own saved cmd (Caller ret::K) in
  lookup a R = Some (Cell g (around H cs)) ->
  fetch R q = Some (enc_expression rhs y) -> fetch R p = Some (enc_expression lhs x) ->
  fits_wide x -> spot_fetch B w = Some (expression_at right y) ->
  holds_terms (memory (blocks B)) right rhs ->
  NativeCxxLogic.below (next (blocks B)) (memory (blocks B)) ->
  holds_terms (memory (blocks A)) left lhs ->
  NativeCxxLogic.below (next (blocks A)) (memory (blocks A)) ->
  physical_path initial events node -> requests events = requests es ->
  through_call i origin (table_reply i u) es site -> client_at i node site ->
  exists N c result, comparison_effect (actual i) a R (S f) g H cs rhs y x B w right N result c /\
    equal_path i u sigma own initial origin ret K N c result.
Proof.
  intros * Get Right Left X Read Rhs Bound Lhs Low Path Price Run At.
  destruct (before_invoked i u sigma own saved (Caller ret::K) R (S f) a q p rhs lhs y x
    (RVal (VInt (KI 32) 0)) (KI 32) 0 second_reply B w right left A g H cs Get Right Left
    eq_refl ltac:(unfold fits_wide; lia) X Read Rhs Bound Lhs Low At)
    as (ready & qs & fs & last & c & N & result & Copy & Passed & Same & Through & Link & Paid &
      Written & prior & d & h & first & pre & steps & tail & _ & _ & _ & _ & _ & _ & _ & After & Effect).
  exists N,c,result. split.
  - split; [exact Written|]. exists ready,prior,d,(requests steps). exact (conj Copy (conj After Effect)).
  - refine (equality_leave i u sigma own initial origin ret K N c result second_reply last
      (es ++ qs) (events ++ fs) c (physical_join _ _ _ _ _ Path Passed)
      (charges_app _ _ _ _ Price Same) _ Link (paid_tail _ _ _ _ _ Paid) _).
    + apply keep_course; [eapply course_app; [exact (proj1 Run)|exact (proj1 Through)]|].
      destruct result;intros [Bad|Bad];discriminate Bad.
    + destruct result as [out|e]; [|apply equality_throw].
      destruct Written as [[-> _]|(msg & _ & -> & _)].
      * exact (equality_exit _ _ _ _ _ true VUnit).
      * exact (equality_exit _ _ _ _ _ false (NativeKernelSubtractDiagnostic.malformed msg)).
Qed.

Theorem equality_invoked : forall i u sigma own h K M n a p q lhs rhs x y ret
    A v left B w right g H cs,
  let cmd := equality a p q ret in
  let origin := (sigma,Running cmd K (State M n)) in let initial := at_host i sigma own h cmd K in
  lookup a M = Some (Cell g (around H cs)) ->
  fetch M p = Some (enc_expression lhs x) -> fetch M q = Some (enc_expression rhs y) ->
  root p <> a -> root q <> a -> fits_wide x -> fits_wide y ->
  spot_fetch A v = Some (expression_at left x) ->
  holds_terms (memory (blocks A)) left lhs -> NativeCxxLogic.below (next (blocks A)) (memory (blocks A)) ->
  spot_fetch B w = Some (expression_at right y) ->
  holds_terms (memory (blocks B)) right rhs -> NativeCxxLogic.below (next (blocks B)) (memory (blocks B)) ->
  client_at i initial origin ->
  exists N c result, equal_effect (actual i) a M n g H cs lhs rhs x y A v left B w right N result c /\
    equal_path i u sigma own initial origin ret K N c result.
Proof.
  intros * Get Left Right P Q X Y Read Lhs Low See Rhs Bound At.
  destruct (reads_client i u sigma own _ _ _ _ _ _
    (equality_enter (actual i) M n a p q lhs rhs x y ret K g H cs Get Left Right) h At)
    as (start & enter & h' & Walk & Free & Empty & Pre & Next).
  destruct (before_invoked i u sigma own h' (Caller ret::K) M n a p q lhs rhs x y
    (RVal (VInt (KI 32) 0)) (KI 32) 0 (first_reply a p q) A v left right B g H cs Get Left Right
    eq_refl ltac:(unfold fits_wide; lia) Y Read Lhs Low Rhs Bound Next)
    as (ready & es & events & saved & f & R & prior & Copy & Passed & Same & Through & Link & Paid &
      Written & r & d & mid & head & before & steps & tail & _ & _ & _ & _ & _ & _ & _ & After & Effect).
  assert (First : comparison_effect (actual i) a M n g H cs lhs x y A v left R prior f).
  { split; [exact Written|]. exists ready,r,d,(requests steps). exact (conj Copy (conj After Effect)). }
  pose proof (physical_join _ _ _ _ _ Walk Passed) as Path.
  pose proof (charges_app _ _ _ _ (eq_trans Empty (eq_sym Free)) Same) as Price.
  assert (SoFar : through_call i origin (table_reply i u) (start ++ es)
      (sigma,ends (first_reply a p q) (Caller ret::K) (State R f) prior)).
  { apply keep_course; [eapply course_app; [exact (proj1 Pre)|exact (proj1 Through)]
      |intros [Bad|Bad]; destruct prior; discriminate]. }
  destruct prior as [out|e].
  2: { exists R,f,(Thrown e). split.
       - exists R,f,(Thrown e). exact (conj First (conj eq_refl eq_refl)).
       - exact (equality_leave _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path Price SoFar Link
           (paid_tail _ _ _ _ _ Paid) (equality_throw _ _ _ _ _ _ _)). }
  destruct Written as [[-> [rows Written]]|(msg & _ & -> & _)].
  2: { exists R,(S f),(Normal (rejected (NativeKernelSubtractDiagnostic.malformed msg))). split.
       - exists R,f,(Normal (rejected (NativeKernelSubtractDiagnostic.malformed msg))).
         exact (conj First (conj eq_refl eq_refl)).
       - exact (equality_leave _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path Price SoFar Link
           (paid_tail _ _ _ _ _ Paid) (equality_declined _ _ _ _ _ _ _ _ _)). }
  set (written := cs ++ [constraint_value (kept_pairs rows) (x-y+0)]) in *.
  assert (Current : lookup a R = Some (Cell (S g) (around H written))).
  { rewrite Written. exact (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Get). }
  destruct (reads_client i u sigma own _ _ _ _ _ _
    (equality_reverse (actual i) R f a p q ret K (S g) H written Current) saved Link)
    as (next & going & holder & Walk2 & No & Empty2 & Invoked & Ready).
  assert (Right' : fetch R q = Some (enc_expression rhs y)).
  { rewrite Written,(NativeKernelLinearConstraints.fetch_update_away _ _ _ _ _ Get Q). exact Right. }
  assert (Left' : fetch R p = Some (enc_expression lhs x)).
  { rewrite Written,(NativeKernelLinearConstraints.fetch_update_away _ _ _ _ _ Get P). exact Left. }
  destruct (second_comparison i u sigma own initial origin ret K R f a q p rhs lhs y x
    B w right left A (S g) H written holder ((start ++ es) ++ next) ((enter ++ events) ++ going)
    Current Right' Left' X See Rhs Bound Lhs Low (physical_join _ _ _ _ _ Path Walk2)
    (charges_app _ _ _ _ Price (eq_trans Empty2 (eq_sym No)))
    ltac:(apply keep_course; [eapply course_app; [exact (proj1 SoFar)|exact (proj1 Invoked)]|
      intros [Bad|Bad];discriminate Bad]) Ready)
    as (N & c & result & Second & Done).
  exists N,c,result. split; [|exact Done]. exists R,f,(Normal (accepted VUnit)).
  split; [exact First|]. exists rows. exact (conj Written Second).
Qed.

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
From CppL Require Import NativeUnrTableBuildText NativeUnrTableFinishInvocation
  NativeUnrTableRegistrationOwnership NativeUnrTableSubtractRelease.
From CppL Require NativeKernelOrderedTableRemovePure NativeUnrTableRegistrationReads.
From CppL Require Import NativeUnrTableResident.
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
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.given_here.

(* The expected owns its expression. Project the returned root into
   the local header representing the terms of *difference. *)
Definition receive_difference r :=
  match r with
  | HVal (VExp _ _ true v) => take_header (HVal v)
  | _ => TStuck Access
  end.
Definition difference_store h q t := placed (table_object t) (shed_header q h).
Definition difference_slot h := next (blocks h).
Definition difference_installed E h q t k :=
  exists es, truns E kernel_special
    (suspended [TCaller receive_difference] (returning_expression k q h)) es []
    (ready_header (difference_store h q t) (difference_slot h)).

Lemma install_difference : forall E h q t keys rs k,
  natural_table T_terms h q 0 t keys -> transferred E h q t rs k ->
  let D := shed_header q h in
  difference_installed E h q t k /\ holds_terms (memory (blocks D)) t rs /\
  NativeCxxLogic.below (next (blocks D)) (memory (blocks D)).
Proof.
  intros * (_ & _ & _ & _ & Low) ([es Move] & _ & _ & Held & _) D.
  split.
  - pose proof (runs_suspended _ _ [TCaller receive_difference] _ _ _ _ Move ltac:(discriminate)) as Start.
    assert (Placed : exists fs, truns E kernel_special
      (TRunning (TReturn (HVal (delivered_at k (owner_of t)))) [TCaller receive_difference] D)
      fs [] (ready_header (difference_store h q t) (difference_slot h))).
    { eexists. refine (TNext _ _ _ _ _ _ [] _ _ _); [reflexivity|].
      refine (TNext _ _ _ _ _ [] _ _ _ _); [reflexivity|constructor]. }
    destruct Placed as [fs Finish].
    exists (es ++ fs). exact (truns_trans _ _ _ _ _ _ _ _ _ Start Finish).
  - exact (conj Held (NativeKernelOrderedTableRemovePure.below_dropped _ q _ Low)).
Qed.

Definition linear_plan E a rs z m := finish_plan E (S (S (S (S a)))) [] rs (z+m).

Definition difference_consumed E full slot t z a r initial events ready
    (path : physical_path initial events ready) :=
  let D := difference_store full slot t in let addr := difference_slot full in
  difference_installed E full slot t z /\
  exists last,
    retains (memory (blocks D)) addr (terms_member (difference_at a))
      (autos D) (operation D) (asked D) (next (blocks D)) last
      initial events ready path /\
    walk segment event resident_step
      (AtClient (stored_at (terms_member (difference_at a)) addr D) initial) events
      (AtClient (stored_at (terms_member (difference_at a)) addr (after_reads D last)) ready) /\
    released E (after_reads D last) addr t (NativeUnrTableRegistrationReads.outcome_of r).

(* From the success of #462 to either exit from #460. The #463
   reader borrows the moved table until its last query. On both
   exits, the same nodes are then destroyed before leaving scope. *)
Theorem use_difference : forall i u sigma own h M n this p q m a rs z ret K full slot t keys,
  let N := factor_memory n m M in let F := result_stack n ret K in
  let cmd := linear_after this p q n (successful rs z) in
  let origin := (sigma,Running cmd F (State N a)) in
  let initial := at_host i sigma own h cmd F in
  let plan := linear_plan (actual i) a rs z m in
  let c := fst (snd plan) in let result := snd (snd plan) in
  natural_table T_terms full slot 0 t keys -> transferred (actual i) full slot t rs z ->
  fits_wide z -> fits_wide m -> client_at i initial origin ->
  exists es events final,
    let target := (sigma,ends ret K (State M c) result) in
    let finish := response_point (actual i) sigma own final ret K result 0 in
    exists path : physical_path initial events finish,
    requests events = requests es /\ requests es = fst plan /\
    through_call i origin (table_reply i u) es target /\ client_at i finish target /\
    charged (actual i) result (requests es) /\ finish_answer (kept_pairs rs) (z+m) result /\
    difference_consumed (actual i) full slot t z a result initial events finish path.
Proof.
  intros * Table Transfer Zfit Fit At.
  destruct (install_difference _ _ _ _ _ _ _ Table Transfer) as (Move & Held & Bound).
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  assert (Early : n < a) by exact (Low n _ (NativeCxxHeapLogic.lookup_cons_eq _ _ _)).
  set (L := held_sub a rs z N). set (G := linear_stack a n ret K).
  set (d := S (S a)).
  set (call := Invoke 463 [RLoc (difference_at a);RVal (V_wide m)] linear_end).
  assert (Before : through_call i origin (table_reply i u) [] origin)
    by (apply keep_course; [constructor|intros [Bad|Bad]; discriminate]).
  destruct (client_progress i origin [] u sigma own h cmd F N a (fun _ => call) G
    (State L d) (Normal (RVal VUnit)) [] Before At
    (linear_use (actual i) M n this p q m a rs z ret K Early Fit))
    as (pre & enter & h' & Free & Empty & Walk & Pre & Next).
  assert (Read : fetch L (difference_at a) = Some (enc_expression rs z)).
  { unfold L,held_sub,fetch. cbn [difference_at extend root at_cell].
    rewrite NativeCxxHeapLogic.lookup_cons_eq. reflexivity. }
  destruct (finish_invoked i u sigma own h' G L d (difference_at a) rs z
    (RVal (V_wide m)) (KI 128) m linear_end (shed_header slot full) t
    Read eq_refl Held Bound Zfit Fit Next) as
    (steps & events & middle & last & path & Borrow & Same & Exact &
     Through & Back & Charge & Answer & Live & Stored).
  destruct (response_progress i (sigma,Running call G (State L d)) steps u sigma own middle
    linear_end G L c result ret K (State M c) result [] Through Back
    (linear_forward _ _ _ _ _ _ _ _ _ _ _ _ Answer))
    as (tail & leaving & final & No & Cost & Exit & Done & Seen).
  exists (pre ++ (steps ++ tail)),(enter ++ (events ++ leaving)),final.
  exists (physical_join _ _ _ _ _ (physical_client _ _ _ Walk)
    (physical_join _ _ _ _ _ path (physical_client _ _ _ Exit))).
  split.
  { apply charges_app; [now rewrite Free|apply charges_app; [exact Same|now rewrite No]]. }
  assert (Spent : requests (pre ++ steps ++ tail) = requests steps).
  { unfold requests in *. now rewrite !flat_map_app,Free,No,app_nil_r. }
  split; [now rewrite Spent|]. split.
  { apply keep_course; [eapply course_app; [exact (proj1 Pre)|exact (proj1 Done)]|
      intros [Bad|Bad]; destruct result; discriminate]. }
  split; [exact Seen|]. split; [rewrite Spent; exact Charge|]. split; [exact Answer|].
  split; [exact Move|]. exists last.
  set (D := difference_store full slot t). set (addr := difference_slot full).
  assert (Kept : retains (memory (blocks D)) addr (terms_member (difference_at a))
      (autos D) (operation D) (asked D) (next (blocks D)) last _ _ _
      (physical_join _ _ _ _ _ (physical_client _ _ _ Walk)
        (physical_join _ _ _ _ _ path (physical_client _ _ _ Exit)))).
  { eapply read_both; [constructor|]. eapply read_both; [exact Borrow|constructor]. }
  split;[exact Kept|]. split.
  - exact (retained_run _ _ _ _ _ _ _ _ _ _ _ _ Kept).
  - exact (release_result _ _ _ _ _ _ _ Live Stored).
Qed.

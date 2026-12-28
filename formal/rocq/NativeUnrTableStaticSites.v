(* The read-only table calls of Builder::static_range. The rank is
   shared across requests to end() and both iterator projections. *)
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

From CppL Require Import NativeUnrTableBuildEmpty NativeUnrTableArguments
  NativeUnrTableRegistrationConstrain NativeUnrTableScaleMultiply NativeUnrTableNatural NativeUnrTableIterators.
From CppL Require Import NativeUnrTablePathFind.
From CppL Require NativeKernelLinearStatic NativeKernelCells NativeKernelClockOrder.
From Stdlib Require Import Sorting.Sorted.
Import BodySteps.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation spot_of i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation current_at := NativeUnrBufferEndpoint.client_at.

Definition static_rank (rt : list (nat * (Z * Z))) (v : nat) :=
  if existsb (fun x => Nat.eqb (fst x) v) rt
  then NativeKernelLinearStatic.range_below v rt else List.length rt.

Lemma static_rank_stands : forall rt v z hit,
  StronglySorted (fun a b => fst a < fst b) rt ->
  stands (map fst rt) v z hit ->
  static_rank rt v = if hit then z else List.length rt.
Proof.
  intros * Sorted (_ & Before & Result). unfold static_rank.
  destruct hit.
  - rewrite nth_error_map in Result.
    destruct (nth_error rt z) as [[n r]|] eqn:Here; [injection Result as ->|discriminate].
    assert (Found : existsb (fun x => Nat.eqb (fst x) v) rt = true).
    { apply existsb_exists. exists (v,r). split; [eapply nth_error_In; exact Here|apply Nat.eqb_refl]. }
    rewrite Found. destruct (NativeKernelLinearStatic.found_range rt v Sorted Found) as [range At].
    assert (Unique : NoDup (map fst rt)).
    { apply NativeKernelClockOrder.sorted_unique_clocks.
      apply (sorted_mapped _ _ fst (fun a b => fst a < fst b)); [reflexivity|exact Sorted]. }
    apply (proj1 (NoDup_nth_error _) Unique).
    + rewrite length_map. apply nth_error_Some. rewrite At. discriminate.
    + rewrite !nth_error_map,At,Here. reflexivity.
  - destruct (existsb _ rt) eqn:Found; [|reflexivity].
    apply existsb_exists in Found as [[u r] [InRow Eq]]. cbn [fst] in Eq. apply Nat.eqb_eq in Eq. subst u.
    pose proof (in_map fst _ _ InRow) as InKey. cbn [fst] in InKey.
    rewrite <- (firstn_skipn z (map fst rt)) in InKey. apply in_app_or in InKey as [Lt|Gt].
    + rewrite Forall_forall in Before. specialize (Before _ Lt). lia.
    + rewrite Forall_forall in Result. specialize (Result _ Gt). lia.
Qed.

Lemma static_rank_case : forall rt v,
  StronglySorted (fun a b => fst a < fst b) rt ->
  static_rank rt v = List.length rt \/
  (static_rank rt v < List.length rt /\ exists pair, nth_error rt (static_rank rt v) = Some (v,pair)).
Proof.
  intros * Sorted. unfold static_rank. destruct (existsb _ rt) eqn:Found; [right|now left].
  destruct (NativeKernelLinearStatic.found_range rt v Sorted Found) as [pair Get].
  split; [apply nth_error_Some; rewrite Get; discriminate|eauto].
Qed.

Lemma static_find : forall i u sigma own (A : state) B m (op j : nat) cq gq t rt g p M c q v k K,
  StronglySorted (fun a b => fst a < fst b) rt -> keyed_by t (map fst rt) ->
  table_in B cq gq t -> rows t = map range_row rt -> NativeCxxLogic.below m B ->
  NativeCxxLogic.below c M -> map_at T_ranges (map range_row rt) g (State M c) p ->
  fetch M q = Some (V_index v) -> fits_index v ->
  reads_to i u sigma own (Invoke 135 [RLoc p; RLoc q] k) K (State M c)
    (k (RVal (VIter (stamped g p) (static_rank rt v)))) K (State M c).
Proof.
  intros i u sigma own A B m op j cq gq t rt g p M c q v k K Sorted Keys Table Rows Low Small Map Get Bound.
  rewrite <- Rows in Map.
  cbv beta delta [reads_to]. intros origin target h At.
  destruct (natural_segment i u sigma T_ranges g p M c q v t (map fst rt) cq gq A B m op j k K own h
    eq_refl eq_refl Table Keys Low Small Map Get Bound At)
    as (z & hit & events & es & Rank & Walk & _ & Free & No & Run & Linked).
  assert (Len : List.length rt = List.length (cells t)).
  { rewrite <- NativeUnrTableInsert.rows_cells,Rows,length_map. reflexivity. }
  assert (Result : found_at t g p (Normal (z,hit)) =
      Normal (RVal (VIter (stamped g p) (static_rank rt v)))).
  { rewrite (static_rank_stands _ _ _ _ Sorted Rank),Len. destruct hit; reflexivity. }
  rewrite Result in Walk,Run,Linked.
  exists es,events,(at_clock h c). split; [exact (physical_member _ _ _ _ _ Walk)|].
  exact (conj No (conj Free (conj Run Linked))).
Qed.

Lemma static_end : forall i u sigma own (A : state) B (m op j : nat) cq gq t rt g p M c k K,
  table_in B cq gq t -> rows t = map range_row rt ->
  map_at T_ranges (map range_row rt) g (State M c) p ->
  reads_to i u sigma own (Invoke 134 [RLoc p] k) K (State M c)
    (k (RVal (VIter (stamped g p) (List.length rt)))) K (State M c).
Proof.
  intros i u sigma own A B m op j cq gq t rt g p M c k K Table Rows Map. cbv beta delta [reads_to]. intros origin target h At.
  assert (Len : List.length (map range_row rt) = List.length (cells t)).
  { rewrite <- Rows. apply NativeUnrTableInsert.rows_cells. }
  destruct (query_segment i u sigma T_ranges (map range_row rt) g p M c 134 t cq gq A B m op j k K own h
    (or_intror (or_intror eq_refl)) Len Map Table At)
    as (events & es & Walk & _ & Free & No & Run & Linked).
  rewrite length_map in Len.
  assert (Result : query_result 134 t g p = RVal (VIter (stamped g p) (List.length rt)))
    by (rewrite Len; reflexivity).
  rewrite Result in Walk,Run,Linked.
  exists es,events,(at_clock h c). split; [exact (physical_member _ _ _ _ _ Walk)|].
  exact (conj No (conj Free (conj Run Linked))).
Qed.

Lemma static_arrow : forall i u sigma own (A : state) B m (op j : nat) cq gq t rt g p M c x index k K,
  table_in B cq gq t -> rows t = map range_row rt -> NativeCxxLogic.below m B ->
  map_at T_ranges (map range_row rt) g (State M c) p -> index < List.length rt ->
  fetch M x = Some (VIter (stamped g p) index) ->
  reads_to i u sigma own (Invoke 124 [RLoc x] k) K (State M c)
    (k (RLoc (NativeUnrSource.row_at (stamped g p) index))) K (State M c).
Proof.
  intros i u sigma own A B m op j cq gq t rt g p M c x index k K Table Rows Low Map Here It. cbv beta delta [reads_to]. intros origin target h At.
  assert (Len : List.length (map range_row rt) = List.length (cells t)).
  { rewrite <- Rows. apply NativeUnrTableInsert.rows_cells. }
  destruct (nth_error (cells t) index) as [node|] eqn:Cell.
  2: { apply nth_error_None in Cell. rewrite length_map in Len. lia. }
  destruct (iterator_segment i u sigma T_ranges (map range_row rt) g p M c 124 t cq gq A B m op j k K own h x index node
    (or_intror (or_introl eq_refl)) Len Map Low Table Cell (fun _ => It) At)
    as (events & es & Walk & _ & Free & No & Run & Linked).
  exists es,events,(at_clock h c). split; [exact (physical_member _ _ _ _ _ Walk)|].
  exact (conj No (conj Free (conj Run Linked))).
Qed.

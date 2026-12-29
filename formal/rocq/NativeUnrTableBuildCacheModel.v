(* The rank chosen by the physical search agrees with the position in
   the logical value table, including an entry added recursively. *)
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
From CppL Require Import NativeUnrTablePathFind NativeUnrTableRegistrationNext
  NativeUnrTablePathProduct NativeUnrTablePathRank
  NativeUnrTableValuesReceipt NativeUnrTableValuesClient.
From CppL Require Linear LinearConsistency NativeCxxFrames.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Lemma shown_order : forall same B t rs, shown same B t rs -> map fst (rows t) = map fst rs.
Proof.
  intros * Shown. unfold shown in Shown.
  induction Shown as [|x y xs ys [Head _] _ IH]; [reflexivity|].
  cbn [map]. now rewrite Head,IH.
Qed.

(* The same descent controls the initial read and the later insertion.
   The recursive operand may have stored this key between them. *)
Lemma cache_position : forall St xt t w s v j (hit : bool) ks ms,
  value_table xt St ->
  map fst (rows t) = map Keys.enc_key (map key_of xt) ->
  Keys.key_fits (w,s,v) -> every Keys.key_fits (map key_of xt) ->
  search_result ks (eq (Some (enc_typed w s v))) t ms (Normal (j,hit)) ->
  Forall typed_mark ms ->
  if hit then exists zs z e, nth_error xt j = Some (w,s,v,(zs,z)) /\
    Linear.find_value (Linear.svalues St) w s v = Some e /\ expr_same zs z e
  else Linear.find_value (Linear.svalues St) w s v = None /\
    Keys.keys_below (w,s,v) (map key_of xt) = j.
Proof.
  intros * Order KeysOf Good Valid Search Typed.
  pose proof (Keys.sorted_rows _ _ (proj1 Order)) as Increasing.
  pose proof (sorted_keys _ Valid Increasing) as Sorted. rewrite <- KeysOf in Sorted.
  destruct hit.
  - destruct Search as [node Walk].
    pose proof (typed_position _ _ _ _ _ _ Walk Typed Sorted) as Key.
    rewrite KeysOf,nth_error_map,nth_error_map in Key.
    destruct (nth_error xt j) as [[[[w' s'] t0] [zs z]]|] eqn:Here; [|discriminate Key].
    assert (Row : nth_error (map key_of xt) j = Some (w',s',t0))
      by (rewrite nth_error_map,Here;reflexivity).
    assert (Same : Keys.enc_key (w',s',t0) = Keys.enc_key (w,s,v))
      by exact (f_equal (fun x => match x with Some v => v | None => VUnit end) Key).
    apply encoded_key_identity in Same; [|exact (every_nth _ _ _ _ _ Valid Row)|exact Good].
    injection Same as -> -> ->.
    destruct (proj1 (proj2 Order) _ _ _ _ _ (nth_error_In _ _ Here)) as (e & Found & Same).
    exists zs,z,e. exact (conj eq_refl (conj Found Same)).
  - pose proof (typed_position _ _ _ _ _ _ Search Typed Sorted) as Missing.
    split; [|exact (typed_rank ks (w,s,v) t ms j _ Search Typed KeysOf Good Valid Increasing)].
    destruct (Linear.find_value _ _ _ _) as [old|] eqn:Found; [|reflexivity].
    destruct (proj2 (proj2 Order) _ _ _ _ Found) as (zs & z & InTable).
    exfalso. apply Missing. rewrite KeysOf. apply in_map_iff. exists (w,s,v).
    split; [reflexivity|]. apply in_map_iff. exists (w,s,v,(zs,z)). exact (conj eq_refl InTable).
Qed.

Theorem builder_after_save : forall own h saved rs t M a g w s v ys x rs' t' N g' f full answer
    B ds L G budget St e,
  NativeKernelLinear.builder_at M a ds L G budget St ->
  fetch M (values_field a) = Some (map_value T_values rs) ->
  values_kept B t rs -> Keys.key_fits (w,s,v) ->
  expr_same ys x e -> rows_fit ys -> fits_wide x ->
  LinearConsistency.described St w s v e -> Syntax.int_ty_ok w s = true ->
  value_position t (enc_typed w s v) (Normal answer) ->
  values_saved own h saved rs t M (values_field a) g (enc_typed w s v,enc_expression ys x)
    rs' t' N g' f full (Normal answer) ->
  NativeKernelLinear.builder_at N a ds L G budget (Linear.with_value St w s v e).
Proof.
  intros * Builder Read [Shown _] Good Expr Rows Fit Described TypeOk Position Saved.
  destruct (Keys.builder_at_parts _ _ _ _ _ _ _ Builder)
    as (gen & pc & pl & lv & hints & vt & xt & dt & rt & At & Parts & Keep).
  assert (Names : rs = map value_row xt).
  { unfold fetch in Read. change (root (values_field a)) with a in Read. rewrite At in Read.
    change (Some (map_value T_values (map value_row xt)) =
            Some (map_value T_values rs)) in Read.
    injection Read as Eq. exact (eq_sym Eq). }
  pose proof Parts as (_ & _ & Order & _ & _ & _ & Tables & _).
  assert (KeysOf : map fst (rows t) = map Keys.enc_key (map key_of xt))
    by (rewrite (shown_order _ _ _ _ Shown),Names; apply Keys.value_rows_keys).
  pose proof (Keys.value_keys_fit _ _ _ _ Tables) as Valid.
  destruct Saved as (j & made & Eq & Store).
  destruct (Position _ _ _ (f_equal Normal Eq)) as (ks & ms & Search & Typed).
  destruct made.
  - destruct (cache_position St xt t w s v j false ks ms Order KeysOf Good Valid Search Typed)
      as [Absent Rank].
    pose proof (Keys.parts_value _ _ _ _ _ _ _ _ _ _ _ _ _ Parts Absent Expr
        (proj1 Good) (proj2 Good) Rows Fit Described TypeOk) as Inserted.
    pose proof (Keep (S gen) _ _ _ _ _ _ _ Inserted) as After.
    destruct Store as (_ & -> & _ & Put & _).
    rewrite Rank in After.
    unfold assign in Put. change (root (values_field a)) with a in Put. rewrite At,Names in Put.
    unfold enc_builder in After. rewrite NativeCxxMaps.map_insert_at in After.
    injection Put as <-. exact After.
  - destruct (cache_position St xt t w s v j true ks ms Order KeysOf Good Valid Search Typed)
      as (zs & z & old & _ & Found & _).
    pose proof (Keys.parts_value_kept _ _ _ _ _ _ _ _ _ _ _ _ Parts Found Described TypeOk) as Kept.
    pose proof (Keep gen _ _ _ _ _ _ _ Kept) as After.
    destruct Store as (_ & _ & _ & -> & _).
    rewrite <- (NativeCxxFrames.update_self _ _ _ At). exact After.
Qed.

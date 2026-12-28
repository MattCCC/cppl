(* Match the physical natural-key insertion with Builder's range update.
   A repeated key retains its first bounds. A refusal retains all rows. *)
From Stdlib Require Import List ZArith Arith Lia Sorting.Sorted.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeKernelObjects
  NativeKernelEncoding NativeKernelLinearState NativeKernelOrderedTable NativeUnrTarget
  NativeUnrMachine NativeUnrKernelMembers NativeUnrBufferMachine NativeUnrTableMachine
  NativeUnrTableLogic NativeUnrTableTree NativeUnrTableSites NativeUnrTableStored
  NativeUnrTableSearch NativeUnrTableAgreement NativeUnrTableBuilder NativeUnrTablePathRanges.
From CppL Require NativeCxxLogic NativeKernelLinear NativeKernelLinearValues NativeCxxMaps Linear.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* The sorted rank used by the evaluator is the index of the actual
   cursor returned by a natural comparison. *)
Lemma range_rank : forall rt i j found,
  NativeKernelLinearValues.ranges_increasing rt ->
  stands (map fst rt) i j found ->
  NativeKernelLinearValues.index_below i rt = j /\
  NativeKernelLinearValues.index_in i rt = found.
Proof.
  intros rt i j. revert rt. induction j as [|j IH]; intros rt found Sorted (Bound & Before & After).
  - destruct found.
    + destruct rt as [|[x v] rt]; [discriminate|].
      injection After as ->. apply StronglySorted_inv in Sorted as [_ Greater].
      split.
      * apply NativeKernelLinearValues.index_above_none. constructor; [exact (le_n _)|].
        eapply Forall_impl; [|exact Greater]. intros p Lt. cbn [fst] in Lt. lia.
      * unfold NativeKernelLinearValues.index_in. cbn [existsb fst]. now rewrite Nat.eqb_refl.
    + rewrite skipn_O,Forall_map in After.
      split; [apply NativeKernelLinearValues.index_above_none|now apply NativeKernelLinearValues.index_above_absent].
      eapply Forall_impl; [|exact After]. intros p Lt. exact (Nat.lt_le_incl _ _ Lt).
  - destruct rt as [|p rt]; [inversion Bound|].
    apply StronglySorted_inv in Sorted as [Rest _].
    cbn [map List.length firstn] in Bound,Before.
    apply Forall_cons_iff in Before as [Smaller Tail].
    destruct (IH rt found Rest (conj (le_S_n _ _ Bound) (conj Tail After))) as [Rank Found].
    unfold NativeKernelLinearValues.index_below,NativeKernelLinearValues.index_in in *.
    cbn [filter existsb]. rewrite (proj2 (Nat.ltb_lt _ _) Smaller), (proj2 (Nat.eqb_neq _ _) (Nat.lt_neq _ _ Smaller)).
    now rewrite Found; cbn [List.length]; rewrite Rank.
Qed.

Lemma range_keys : forall t keys rt,
  indexed t keys -> rows t = map range_row rt -> keys = map fst rt.
Proof.
  intros * Keys Rows.
  assert (Names : map (fun n => V_index n) keys = map (fun n => V_index n) (map fst rt)).
  { unfold indexed in Keys. rewrite <- Keys.
    exact (ranges_indexed _ _ Rows). }
  clear - Names. remember (map fst rt) as rest eqn:E. clear E.
  revert keys Names. induction rest as [|x rest IH]; intros [|y ys] Names; try discriminate; [reflexivity|].
  injection Names as XY Tail. apply Nat2Z.inj in XY. subst. f_equal. exact (IH _ Tail).
Qed.

Lemma range_updated : forall M N a g pc pl lv r vars st vt xt dt rt rt',
  lookup a M = Some (Cell g (enc_builder pc pl lv r vars st vt xt dt rt)) ->
  (N = M \/ assign true M (ranges a) (map_value T_ranges (map range_row rt')) = Some N) ->
  fetch N (ranges a) = Some (map_value T_ranges (map range_row rt')) ->
  exists tag, N = update a (Cell tag (enc_builder pc pl lv r vars st vt xt dt rt')) M.
Proof.
  intros * Look [->|Write] New.
  - pose proof (map_fetch _ _ _ _ _ (ranges_map _ _ _ _ _ _ _ _ _ _ _ _ _ 0 Look)) as Old.
    cbn [memory] in Old. rewrite New in Old. injection Old as Eq.
    exists g. unfold enc_builder. rewrite Eq. symmetry. exact (update_same _ _ _ Look).
  - exists (S g). unfold assign in Write. change (root (ranges a)) with a in Write. rewrite Look in Write.
    change (Some (update a (Cell (S g) (enc_builder pc pl lv r vars st vt xt dt rt')) M) = Some N) in Write.
    now injection Write.
Qed.

Definition range_answer ix lo hi keys t t' (res : ending rv) :=
  match res with
  | Normal _ => exists j,
      (stands keys ix j true /\ rows t' = rows t) \/
      (stands keys ix j false /\ rows t' = insert_at j (range_row (ix,(lo,hi))) (rows t))
  | Thrown _ => rows t' = rows t
  end.

Definition ranged St ix lo hi (res : ending rv) :=
  match res with
  | Normal _ => Linear.with_range St ix (lo,hi)
  | Thrown _ => St
  end.

Theorem builder_ranged : forall M N a ds limits G r St t t' keys ix lo hi res,
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M (ranges a) = Some (map_value T_ranges (rows t)) ->
  indexed t keys -> fits_index ix -> narrow lo -> narrow hi ->
  range_answer ix lo hi keys t t' res ->
  (N = M \/ assign true M (ranges a) (map_value T_ranges (rows t')) = Some N) ->
  fetch N (ranges a) = Some (map_value T_ranges (rows t')) ->
  (exists cell, N = update a cell M) /\
  NativeKernelLinear.builder_at N a ds limits G r (ranged St ix lo hi res).
Proof.
  intros * Builder Field Keys Fit Low High Result Write New.
  destruct (NativeKernelLinearValues.builder_at_parts _ _ _ _ _ _ _ Builder)
    as (g & pc & pl & lv & hints & vt & xt & dt & rt & Look & Parts & Keep).
  assert (Rows : rows t = map range_row rt).
  { pose proof (map_fetch _ _ _ _ _ (ranges_map _ _ _ _ _ _ _ _ _ _ _ _ _ 0 Look)) as Old.
    cbn [memory] in Old. rewrite Field in Old. now injection Old. }
  pose proof (range_keys _ _ _ Keys Rows) as Names. subst keys.
  pose proof Parts as (_ & _ & _ & _ & Ranges & _).
  assert (Rebuild : forall rt', rows t' = map range_row rt' ->
      NativeKernelLinearValues.builder_parts r (ranged St ix lo hi res) hints vt xt dt rt' ->
      (exists cell, N = update a cell M) /\
      NativeKernelLinear.builder_at N a ds limits G r (ranged St ix lo hi res)).
  { intros rt' Eq Ready. rewrite Eq in Write,New.
    destruct (range_updated _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Look Write New) as (tag & ->).
    split; [eexists; reflexivity|]. specialize (Keep tag _ _ _ _ _ _ _ Ready). destruct res; exact Keep. }
  destruct res as [v|e].
  2: { apply Rebuild with rt; [now rewrite (Result : rows t' = rows t)|exact Parts]. }
  destruct Result as (j & [(At & Same)|(At & Insert)]).
  - destruct (range_rank rt _ _ _ (proj1 Ranges) At) as [_ In].
    destruct (NativeKernelLinearValues.range_table_found _ _ _ Ranges In) as (p & _ & Old).
    apply Rebuild with rt; [now rewrite Same|].
    exact (NativeKernelLinearValues.parts_range_kept _ _ _ _ _ _ _ ix (lo,hi) _ Parts Old).
  - destruct (range_rank rt _ _ _ (proj1 Ranges) At) as [<- Out].
    apply Rebuild with (insert_at (NativeKernelLinearValues.index_below ix rt) (ix,(lo,hi)) rt).
    + now rewrite NativeCxxMaps.map_insert_at,Insert,Rows.
    + exact (NativeKernelLinearValues.parts_range _ _ _ _ _ _ _ ix (lo,hi) Parts
        (NativeKernelLinearValues.range_table_missing _ _ _ Ranges Out) Fit Low High).
Qed.

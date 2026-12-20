(* Extract a row-to-block assignment for each live Builder map.
   The same row list drives lookup, projection into caller storage
   and assignment to an arbitrary rooted tree in in-order traversal. *)
From Stdlib Require Import List ZArith Lia Permutation Sorting.Sorted.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeCxxDepth NativeCxxMaps NativeKernelProgram
  NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableRemovePure
  NativeKernelOrderedTableRemoveErase NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableStorage NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory
  NativeKernelPlatforms Syntax Linear NativeCxxSemantics NativeKernelObjects NativeKernelEncoding
  NativeKernelTrees NativeKernelValues NativeKernelLogic NativeKernelLinearState NativeKernelLinearValues
  NativeKernelComparison NativeKernelDescriptions NativeKernelOrderedTableTyped
  NativeKernelOrderedTablePosition NativeKernelOrderedTableEqual NativeKernelOrderedTableFind
  NativeKernelOrderedTableRank NativeKernelLinear NativeKernelOrderedTableMember NativeKernelOrderedTableBuilder
  NativeKernelArgumentImage NativeKernelBorrowedWindow NativeKernelImageStorage
  NativeKernelImageNodes NativeKernelInteriorLayout NativeKernelExpressionImage
  NativeKernelRowStorage NativeKernelMapStorage.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Definition typed_map tv entries :=
  VMap (Some C_TypedTermOrder) (RClass C_TypedTerm) tv entries.

Definition member_storage E under V im p tv entries :=
  let v := typed_map tv entries in
  let bs := blocks_at under V p im in
  let nodes := row_nodes entries bs in
  exists pos, fetch V p = Some v /\ borrowed_offsets under V p = Some pos /\
    let reserve := row_reserve im pos v entries bs in
    Forall2 (houses E) (List.repeat (Row (RClass C_TypedTerm) tv) (length entries)) nodes /\
    Forall2 (houses E) (flat_map row_children entries) (inside_rows entries bs) /\
    length nodes = length entries /\ disjoint (nodes ++ reserve) /\
    Permutation (nodes ++ reserve) (allocations im) /\
    (forallb (fits_row E (RClass C_TypedTerm) tv) nodes = true ->
     forall M a t, rooted_tree M a t -> rows t = entries ->
       let f := owner_block (cells t) nodes in
       map f (cells t) = nodes /\ resident E (RClass C_TypedTerm) tv f (cells t) /\
       disjoint (map f (cells t) ++ reserve) /\
       Permutation (map f (cells t) ++ reserve) (allocations im)).

Lemma member_represented : forall E low under args V im p tv entries,
  read_image E low under (owners_of V args) im = true ->
  fetch V p = Some (typed_map tv entries) ->
  member_storage E under V im p tv entries.
Proof.
  intros * Read Get. destruct (fetch_offsets under _ _ _ Get) as [pos At].
  unfold typed_map in Get.
  destruct (map_storage _ _ _ _ _ _ _ _ _ _ _ _ Read Get At)
    as [Nodes [Contents [Length [Disjoint Order]]]].
  exists pos. split; [exact Get|]. split; [exact At|].
  split; [exact Nodes|]. split; [exact Contents|]. split; [exact Length|].
  split; [exact Disjoint|]. split; [exact Order|].
  intros Fits M a t Tree Rows f.
  destruct (read_storage_at _ _ _ _ _ _ _ _ _ Read Get At) as [_ [Local All]].
  pose proof (unique_nodes _ _ _ Tree) as Unique. apply NoDup_cons_iff in Unique as [_ Unique].
  destruct (row_layout _ _ _ _ _ _ All Local Fits t Unique Rows) as [Same [Resident _]].
  split; [exact Same|]. split; [exact Resident|].
  unfold f. rewrite Same. auto.
Qed.

Definition builder_maps E under V im c vt xt dt :=
  member_storage E under V im (member (at_cell c) F_variables_) (RInt (KU 32)) (map var_row vt) /\
  member_storage E under V im (member (at_cell c) F_values_) (RClass C_Expression) (map value_row xt) /\
  member_storage E under V im (member (at_cell c) F_divisions_) (RInt KBool) (map division_row dt).

Theorem builder_storage_at : forall E low under args V im m c ds L G r S,
  builder_at V c ds L G r S -> below m V ->
  read_image E low under (owners_of V args) im = true ->
  exists vt xt dt, var_table vt S /\ value_table xt S /\ division_table dt S /\
    builder_lookups V m c vt xt dt /\ builder_maps E under V im c vt xt dt.
Proof.
  intros E low under args V im m c ds L G r S Live B Image.
  destruct (builder_at_parts ds L G V c r S Live)
    as (g & pc & pl & lv & hints & vt & xt & dt & rt & Read & Parts & _).
  destruct Parts as (_ & Vars & Values & Divs & _ & _ & Fits & _).
  exists vt, xt, dt. split; [exact Vars|]. split; [exact Values|]. split; [exact Divs|].
  split.
  2: { unfold builder_maps. split; [|split];
         (eapply member_represented; [exact Image|rewrite (fetch_field _ _ _ _ _ _ Read); reflexivity]). }
  split.
  - apply matches_member; [exact B| |apply var_rows_keys|exact (sorted_rows _ _ (proj1 Vars))|
      exact (var_keys_fit _ _ _ _ Fits)].
    rewrite (fetch_field _ _ _ _ _ _ Read). reflexivity.
  - split.
    + apply matches_member; [exact B| |apply value_rows_keys|exact (sorted_rows _ _ (proj1 Values))|
        exact (value_keys_fit _ _ _ _ Fits)].
      rewrite (fetch_field _ _ _ _ _ _ Read). reflexivity.
    + apply matches_member; [exact B| |apply division_rows_keys|exact (division_rows_sorted _ (proj1 Divs))|
        exact (division_keys_fit _ _ _ _ Fits)].
      rewrite (fetch_field _ _ _ _ _ _ Read). reflexivity.
Qed.

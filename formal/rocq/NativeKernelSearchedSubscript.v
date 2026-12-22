(* operator[] of a map, with the search explained.

   NativeKernelFieldSubscript gives the three outcomes of map_subscript, each
   from a run of `position` that is taken as given: the run may end in any
   store, at any row. A table of the kernel does not search that way. It goes
   down its tree, asking Less{}(key, node.key) and then Less{}(node.key, key)
   (ordered_table.hpp), and `search` of NativeKernelOrderedTable is that
   descent. The two agree only where
   - Less{} decides a strict weak order without effects (`strict_weak`),
   - the rows are those of a held table, sorted by it with keys in its
     domain (`table_holds`), and
   - the key is in the domain (`dom x`).
   NativeCxxSearch has a counterexample for each premise left out:
   `unordered_rows_part`, `unsorted_rows_part` and `outside_key_undefined`.

   Under the three premises the outcomes are those of the table's own search:
   the search leaves the store as it found it, a key the descent finds is the
   row at the place of its node, and a key it does not find goes to the place
   that keeps the rows sorted.

   Every operator[] of the kernel is on a table from std::uint32_t under
   std::less: Builder::subtract (linear.cpp) and the coefficients of a
   certificate (certificate.cpp). Their order is
   NativeKernelOrderedTableHistory.index_order, and a key read from a row of
   a held table is in the domain (`held_row_key`). *)
From Stdlib Require Import List Bool Arith ZArith Lia Sorting.Sorted Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxRepresentation NativeCxxHeapLogic NativeKernelMemoryImage NativeKernelImageStorage
  NativeKernelStackOwners NativeKernelArgumentImage NativeKernelMemberWrite NativeKernelRowFrame
  NativeKernelRowGrant NativeKernelRowAllocation NativeKernelRowRollback NativeCxxMaps
  NativeKernelMemberMap NativeKernelMapSteps NativeCxxLogic NativeKernelFieldIterator
  NativeKernelPositionBounds NativeKernelFieldSubscript.
From CppL Require Import NativeKernelOrderedTable NativeKernelOrderedTableHeights.
Import ListNotations.
Local Open Scope nat_scope.

(* A key of a held table is in the domain of its order. *)
Lemma held_row_key : forall dom ltb Mt c tr j k w,
  table_holds dom ltb Mt c tr -> nth_error (rows tr) j = Some (k, w) -> dom k.
Proof.
  intros dom ltb Mt c tr j k w T At. pose proof (table_keys _ _ _ _ _ T) as D.
  rewrite Forall_forall in D. exact (D (k, w) (nth_error_In _ _ At)).
Qed.

(* The key is in the table: the element of the row at the place of the node
   the descent reaches, with no row requested and the store unchanged. *)
Theorem searched_subscript_hit : forall E layout dom less ltb Mt c tr b a f key V n o k t x g v,
  strict_weak dom less ltb -> table_holds dom ltb Mt c tr -> dom x ->
  fetch V (field_place a None f) = Some (VMap o k t (rows tr)) ->
  coerce layout conversion_depth k key = Some x ->
  search ltb x tr = Some b ->
  lookup a V = Some (Cell g v) ->
  exists i, nth_error (cells tr) i = Some b /\
    ends (map_subscript E layout less (field_place a None f) key) (State V n)
      (Returned (State V n) (RLoc (field_mapped a g f i))).
Proof.
  intros E layout dom less ltb Mt c tr b a f key V n o k t x g v SW T Dx P Kc Found L.
  pose proof (table_keys _ _ _ _ _ T) as D.
  pose proof (search_locate dom less ltb x tr 0 SW Dx D
    (sorted_strongly _ _ _ _ SW D (table_sorted _ _ _ _ _ T))) as Loc.
  rewrite Found in Loc. cbv beta iota in Loc. destruct Loc as [i [Loc At]]. rewrite Nat.add_0_l in Loc.
  exists i. split; [exact At|].
  pose proof (position_locate dom less ltb x (rows tr) 0 (State V n) SW Dx D) as Ps.
  rewrite Loc in Ps. destruct Ps as [d0 R].
  exists d0. intros d Ld.
  exact (subscript_hit E layout less a f key V n o k t (rows tr) d x i V n g v P Kc (R d Ld) L).
Qed.

(* The key is not in the table and the platform refuses the row: the failure
   of that request, after a search that changed nothing. *)
Theorem searched_subscript_refusal : forall E layout dom less ltb Mt c tr a f key V n o k t x z e,
  strict_weak dom less ltb -> table_holds dom ltb Mt c tr -> dom x ->
  fetch V (field_place a None f) = Some (VMap o k t (rows tr)) ->
  coerce layout conversion_depth k key = Some x ->
  search ltb x tr = None ->
  blank layout 8 t = Some z -> serve E n 0 [Row k t] = Some e ->
  ends (map_subscript E layout less (field_place a None f) key) (State V n) (Raised (State V (S n)) e).
Proof.
  intros E layout dom less ltb Mt c tr a f key V n o k t x z e SW T Dx P Kc Absent Bl Denied.
  pose proof (table_keys _ _ _ _ _ T) as D.
  pose proof (search_locate dom less ltb x tr 0 SW Dx D
    (sorted_strongly _ _ _ _ SW D (table_sorted _ _ _ _ _ T))) as Loc.
  rewrite Absent in Loc. cbv beta iota in Loc.
  pose proof (position_locate dom less ltb x (rows tr) 0 (State V n) SW Dx D) as Ps.
  destruct (locate ltb x (rows tr) 0) as [i found] eqn:El. cbn in Loc. subst found.
  destruct Ps as [d0 R]. exists d0. intros d Ld.
  exact (subscript_refusal E layout less a f key V n o k t (rows tr) d x i V n z e P Kc (R d Ld) Bl Denied).
Qed.

(* The key is not in the table and the row is granted: a value-initialized
   element at the place that keeps the rows those of a table, sorted with
   keys in the domain. *)
Theorem searched_subscript_insert : forall E layout dom less ltb Mt c tr a f key V n o k t x i z W' g v,
  strict_weak dom less ltb -> table_holds dom ltb Mt c tr -> dom x ->
  fetch V (field_place a None f) = Some (VMap o k t (rows tr)) ->
  coerce layout conversion_depth k key = Some x ->
  search ltb x tr = None -> fst (locate ltb x (rows tr) 0) = i ->
  blank layout 8 t = Some z -> serve E n 0 [Row k t] = None ->
  lookup a V = Some (Cell g v) ->
  assign true V (field_place a None f) (VMap o k t (insert_at i (x, z) (rows tr))) = Some W' ->
  ends (map_subscript E layout less (field_place a None f) key) (State V n)
    (Returned (State W' (S n)) (RLoc (field_mapped a (S g) f i))) /\
  Forall (fun row => dom (fst row)) (insert_at i (x, z) (rows tr)) /\
  StronglySorted (before ltb) (insert_at i (x, z) (rows tr)).
Proof.
  intros E layout dom less ltb Mt c tr a f key V n o k t x i z W' g v SW T Dx P Kc Absent At Bl Grant L A.
  pose proof (table_keys _ _ _ _ _ T) as D.
  pose proof (sorted_strongly _ _ _ _ SW D (table_sorted _ _ _ _ _ T)) as So.
  pose proof (search_locate dom less ltb x tr 0 SW Dx D So) as Loc.
  rewrite Absent in Loc. cbv beta iota in Loc.
  pose proof (position_locate dom less ltb x (rows tr) 0 (State V n) SW Dx D) as Ps.
  destruct (locate ltb x (rows tr) 0) as [j found] eqn:El. cbn in Loc, At. subst found. subst j.
  split; [|split].
  - destruct Ps as [d0 R]. exists d0. intros d Ld.
    exact (subscript_insert E layout less a f key V n o k t (rows tr) d x i V n z W' g v
             P Kc (R d Ld) Bl Grant L A).
  - rewrite Forall_forall in D |- *. intros row Hr.
    apply (Permutation_in _ (insert_at_perm _ i (x, z) (rows tr))) in Hr.
    destruct Hr as [<-|Hr]; [exact Dx | exact (D _ Hr)].
  - exact (sorted_insert_at dom less ltb x z (rows tr) i SW Dx D So El).
Qed.

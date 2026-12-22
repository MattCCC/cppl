(* A table of the kernel, searched as its tree.

   NativeKernelOrderedTable runs find from the source of ordered_table.hpp:
   on a held table it ends at `search`, the node of the row that `position`
   reports (`table_find_search`, `search_locate`). NativeCxxSearch has the
   same descent as a computation over the comparison alone, `tree_position`.
   Here the two meet. `strict_weak` is a strict weak order that the
   comparison computes (`table_order_weak`, `table_order_compares`), the rows
   of a held table are sorted by it with keys in its domain, and `locate` is
   `seat` on those keys (`locate_seat`). So the descent through the shape of
   a held table ends at `locate`, the row where `position` ends
   (NativeKernelOrderedTable.position_locate), in the store it started from
   (`table_tree_search`). With NativeKernelOrderedTableHistory.index_order
   this is every table of the kernel from std::uint32_t. *)
From Stdlib Require Import List Bool Arith ZArith Lia Sorting.Sorted.
From CppL Require Import NativeOrderedTable.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxMachine
  NativeCxxSemantics NativeCxxLogic NativeCxxMaps NativeCxxSearch.
From CppL Require Import NativeKernelOrderedTable NativeKernelOrderedTableHeights.
Import ListNotations.
Local Open Scope nat_scope.

(* The order of a table is a strict weak order of the keys in its domain. *)
Lemma table_order_weak : forall dom less ltb, strict_weak dom less ltb -> weak_order value dom ltb.
Proof.
  intros dom less ltb SW. split; [exact (order_irreflexive _ _ _ SW)|]. split.
  - exact (order_transitive _ _ _ SW).
  - exact (order_incomparable _ _ _ SW).
Qed.

(* Less{} computes it, on the keys themselves. *)
Lemma table_order_compares : forall dom less ltb, strict_weak dom less ltb ->
  compares_by value (fun v => v) dom ltb less.
Proof.
  intros dom less ltb SW a b M n B Da Db. unfold pure.
  exists (Returned (State M n) (ltb a b)). split; [exact (order_pure _ _ _ SW a b (State M n) Da Db)|].
  cbv beta iota. unfold returns. cbn [memory next]. auto.
Qed.

(* The row `position` reports, as the seat of the key among the keys. *)
Lemma locate_seat : forall ltb x rs i,
  locate ltb x rs i = (i + fst (seat value ltb x (map fst rs)), snd (seat value ltb x (map fst rs))).
Proof.
  intros ltb x rs. induction rs as [|[k v] rs IH]; intros i.
  - cbn [locate map seat fst snd]. rewrite Nat.add_0_r. reflexivity.
  - cbn [locate map seat fst]. destruct (ltb k x); cbn [fst snd].
    + rewrite IH. rewrite Nat.add_succ_r. reflexivity.
    + rewrite Nat.add_0_r. reflexivity.
Qed.

(* Rows sorted by their keys have sorted keys. *)
Lemma sorted_keys_of : forall ltb (rs : list (value * value)),
  StronglySorted (before ltb) rs -> StronglySorted (fun a b => ltb a b = true) (map fst rs).
Proof.
  intros ltb rs So. induction So as [|a rs So IH Hd]; cbn [map]; constructor; [exact IH|].
  rewrite Forall_map. exact Hd.
Qed.

(* The descent of find and operator[] through a held table ends at the row
   `position` reports for its rows, and changes nothing. *)
Theorem table_tree_search : forall dom less ltb Mt c tr x i (Q : state -> nat * bool -> Prop) E M n,
  strict_weak dom less ltb -> table_holds dom ltb Mt c tr -> dom x -> below n M ->
  (forall n', n <= n' -> Q (State M n') (locate ltb x (rows tr) i)) ->
  (forall n' e, n <= n' -> only_allocation e -> E (State M n') e) ->
  wp (tree_position less x (shape tr) i) Q E (State M n).
Proof.
  intros dom less ltb Mt c tr x i Q E M n SW T Dx B HQ HE.
  pose proof (table_keys _ _ _ _ _ T) as D.
  pose proof (sorted_strongly _ _ _ _ SW D (table_sorted _ _ _ _ _ T)) as So.
  apply (wp_tree_position value (fun v => v) dom ltb (table_order_weak dom less ltb SW) less (shape tr)
           (map fst (rows tr)) x i Q E M n (table_order_compares dom less ltb SW) B).
  - rewrite rows_shape. rewrite map_id. reflexivity.
  - rewrite Forall_map. exact D.
  - exact Dx.
  - exact (sorted_keys_of ltb (rows tr) So).
  - intros n' L. rewrite <- (locate_seat ltb x (rows tr) i). exact (HQ n' L).
  - exact HE.
Qed.

(* detail::OrderedTable::erase from its source: map_erase by key on the rows of the table. *)
From Stdlib Require Import ZArith List String Bool Arith Lia Sorting Permutation.
From CppL Require Import NativeOrderedTable NativeOrderedBalance.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeCxxLogic NativeCxxDepth NativeCxxHeap NativeCxxHeapLogic NativeCxxHeapDepth
  NativeKernelFrameBuffer NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableRotateRight NativeKernelOrderedTableBalance NativeKernelOrderedTableRebalance
  NativeKernelOrderedTableHeights NativeKernelOrderedTableInsert NativeKernelOrderedTableRemovePure NativeKernelOrderedTableRemoveDetach NativeKernelOrderedTableRemoveHere NativeKernelOrderedTableRemoveBoth NativeKernelOrderedTableRemove.
Import ListNotations.
Local Open Scope exec_scope.


#[local] Arguments wp : simpl never.
#[local] Arguments chain : simpl never.
#[local] Arguments ret : simpl never.
#[local] Arguments raise : simpl never.
#[local] Arguments undefined : simpl never.
#[local] Arguments load : simpl never.
#[local] Arguments peek : simpl never.
#[local] Arguments store : simpl never.
#[local] Arguments quiet : simpl never.
#[local] Arguments then_ : simpl never.
#[local] Arguments catching : simpl never.
#[local] Arguments with_cell : simpl never.
#[local] Arguments NativeCxxMachine.repeat : simpl never.
#[local] Arguments allocate : simpl never.
#[local] Arguments new_cell : simpl never.
#[local] Arguments free_cell : simpl never.
#[local] Arguments heap_run : simpl never.
#[local] Arguments binary : simpl never.
#[local] Arguments copy : simpl never.
#[local] Arguments into : simpl never.
#[local] Arguments truthy : simpl never.
#[local] Arguments local : simpl never.
#[local] Arguments htruth : simpl never.
#[local] Arguments hinto : simpl never.
#[local] Arguments put : simpl never.
#[local] Arguments drop : simpl never.
#[local] Arguments pointed : simpl never.
#[local] Arguments function_named : simpl never.
#[local] Arguments class_of : simpl never.
#[local] Arguments hmethod : simpl never.
#[local] Arguments dereference_heap : simpl never.

#[local] Arguments depth : simpl never.
#[local] Arguments owner_of : simpl never.
#[local] Arguments refreshed : simpl never.
#[local] Arguments forwarding : simpl never.
#[local] Arguments class_templates : simpl never.
#[local] Arguments named : simpl never.
#[local] Arguments blank : simpl never.
#[local] Arguments hrebalance : simpl never.
#[local] Arguments rebalanced : simpl never.
#[local] Arguments erased : simpl never.

Lemma Forall_remove_at : forall A (P : A -> Prop) m L, Forall P L -> Forall P (remove_at m L).
Proof.
  intros A P m. unfold remove_at. induction m as [|m IH]; intros [|y L] H; cbn [firstn skipn app]; try constructor.
  - inversion H; assumption.
  - inversion H; assumption.
  - inversion H; apply IH; assumption.
Qed.
Lemma strongly_remove_at : forall A (R : A -> A -> Prop) m L, StronglySorted R L -> StronglySorted R (remove_at m L).
Proof.
  intros A R m. induction m as [|m IH]; intros [|y L] S.
  - exact (SSorted_nil R).
  - apply StronglySorted_inv in S. exact (proj1 S).
  - exact (SSorted_nil R).
  - apply StronglySorted_inv in S. destruct S as [S F].
    change (StronglySorted R (y :: remove_at m L)). exact (SSorted_cons y (IH L S) (Forall_remove_at A (R y) m L F)).
Qed.

(* The table after a removal that freed the node c: the rows but the key's, sorted, balanced, owned once. *)
Lemma holds_erased : forall dom less ltb M M3 a g t t' c m,
  strict_weak dom less ltb -> table_holds dom ltb M a t ->
  lookup a M3 = Some (Cell g (holder s_table [] [] s_root (owner_of t'))) -> nodes_in M3 None t' ->
  Permutation (cells t) (c :: cells t') -> rows t' = remove_at m (rows t) ->
  heights_ok t' -> avl_balanced (shape t') -> (depth t' < 2 ^ 31)%Z -> table_holds dom ltb M3 a t'.
Proof.
  intros dom less ltb M M3 a g t t' c m SW H L N Pc Rw Hs Av Dt.
  constructor.
  - exists g. exact L.
  - exact N.
  - apply (nodup_drop2 a c). apply (Permutation_NoDup (l := a :: cells t)); [apply perm_skip; exact Pc|].
    exact (table_owned _ _ _ _ _ H).
  - rewrite Rw. apply Forall_remove_at. exact (table_keys _ _ _ _ _ H).
  - rewrite Rw. apply StronglySorted_Sorted. apply strongly_remove_at.
    exact (sorted_strongly _ _ _ _ SW (table_keys _ _ _ _ _ H) (table_sorted _ _ _ _ _ H)).
  - apply balanced_of_parts; assumption.
Qed.

(* What erase(key) leaves: when position finds the key at i, the table holds the rows without row i, its node c freed
   and nothing else changed; else the same heap. The result is whether a row was removed. *)
Definition erased_table (dom : value -> Prop) (ltb : value -> value -> bool) (less : precedes) (M : heap) (a : nat)
    (t : tree) (x : value) (n : nat) (s : state) (r : rv) : Prop :=
  n <= next s /\ below (next s) (memory s) /\ forall s0, exists i found,
  ends (position less x (rows t) 0) s0 (Returned s0 (i, found)) /\ r = RVal (VBool found) /\
  if found then exists t' c, table_holds dom ltb (memory s) a t' /\ rows t' = remove_at i (rows t) /\
    nth_error (cells t) i = Some c /\ cells t' = remove_at i (cells t) /\
    map fst (memory s) = map fst (drop c M) /\ touches (a :: cells t) M (memory s)
  else memory s = M.

(* erase(key): map_erase on the rows by key. *)
Theorem table_erase_spec : forall refuse tk tv less, steady less -> forall M n a t dom ltb q x,
  strict_weak dom less ltb -> table_holds dom ltb M a t -> fetch M q = Some x -> dom x -> below n M ->
  (Z.of_nat (List.length (rows t)) < 2 ^ 62)%Z ->
  wp (table_run refuse tk tv less tb_erase [RLoc (at_cell a); RLoc q])
     (erased_table dom ltb less M a t x n) (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less St M n a t dom ltb q x SW H F Dx B0 Len.
  pose proof H as H0. destruct H0 as [[g L] Nt ND Dr So Bt].
  destruct (balanced_parts t Bt) as [Hs Av]. pose proof (balanced_short t Hs Av ltac:(lia)) as Dt.
  table_enter_as tb_erase erase_fn. cbn. rstep.
  eapply wp_mono;
    [ apply (remove_spec refuse tk tv less dom ltb St t M n a g s_table [] [] s_root None q x);
      [ exact SW | exact L | constructor | exact Nt | exact ND | exact B0 | exact Hs | exact Av | lia | exact Dr | exact Dx | exact F ]
    | intros [M3 n3] r3 Post | intros ? ? [] ].
  unfold erased in Post. cbn [memory next] in Post.
  pose proof (hremove_rows dom less ltb x t 0 SW Dx Dr (sorted_strongly _ _ _ _ SW Dr So)) as Hr.
  pose proof (hremove_cells ltb x t) as Pc. pose proof (hremove_avl ltb x t Hs Av) as Hav.
  destruct (hremove ltb x t) as [t' [c|]] eqn:Ei; cbn [fst] in Hav.
  - destruct Post as [Hn3 [-> [Sp3 [To3 [La3 N3]]]]]. rstep.
    unfold erased_table; cbn [memory next]. split; [lia|].
    split; [eapply below_spine_le; [exact Sp3 | apply below_dropped; exact B0 | lia]|]. intros s0.
    pose proof (position_locate dom less ltb x (rows t) 0 s0 SW Dx Dr) as Ps.
    destruct Hr as [m [Lc [Nm [Rw Cw]]]]. rewrite Nat.add_0_l in Lc. rewrite Lc in Ps.
    exists m, true. split; [exact Ps|]. split; [reflexivity|]. exists t', c.
    split; [eapply (holds_erased dom less ltb M M3 a g t t' c m); [exact SW | exact H | exact La3 | exact N3 | exact Pc | exact Rw
      | exact (proj1 Hav) | exact (proj1 (proj2 Hav)) | lia] |].
    split; [exact Rw|]. split; [exact Nm|]. split; [exact Cw|]. split; [exact Sp3 | exact To3].
  - destruct Post as [Hn3 [-> ->]]. rstep.
    unfold erased_table; cbn [memory next]. split; [lia|]. split; [eapply below_le; [exact B0 | lia]|]. intros s0.
    pose proof (position_locate dom less ltb x (rows t) 0 s0 SW Dx Dr) as Ps.
    destruct Hr as [_ [m Lc]]. rewrite Nat.add_0_l in Lc. rewrite Lc in Ps.
    exists m, false. split; [exact Ps|]. split; reflexivity.
Qed.

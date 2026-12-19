(* Relate the executable allocation decision to disjoint aligned
   layouts, independently of any traversal or allocator search order. *)
From Stdlib Require Import String List Sorting.Sorted ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeKernelProgram NativeKernelFrameBuffer
  NativeKernelOrderedTable NativeKernelOrderedTableEqual NativeKernelOrderedTableRotate
  NativeKernelOrderedTableRemovePure NativeKernelOrderedTableRemoveErase
  NativeKernelOrderedTableStorage NativeKernelOrderedTableInsert NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory NativeKernelOrderedTableKeys
  NativeKernelOrderedTableSurvivors NativeKernelOrderedTableBorrow NativeKernelSubscriptRows NativeKernelSubscriptStep NativeKernelSubscriptBorrow
  NativeKernelSubscriptWrite NativeKernelSubscriptReplay NativeKernelSubscriptPlacement NativeWideSource
  NativeCxxMaps NativeKernelOrderedTableOutside NativeKernelSubscriptSubtract
  NativeKernelOrderedTableHeights NativeKernelOrderedTableRemoveSuccessor
  NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelLinear NativeKernelSubscriptAllocation
  NativeKernelSubscriptOperands NativeKernelOrderedTableEnd NativeKernelSubtractEntry NativeKernelSubtractSchedule NativeKernelSubtractTraversal NativeKernelSubtractLoop
  NativeKernelInterface NativeKernelSubtractExits NativeKernelSubtractDiagnostic NativeKernelSubtractReporting NativeKernelSubtractAgreement
  NativeKernelOrderedTableCopy NativeKernelSubtractCopy.
From CppL Require Import NativeKernelSubtractResources NativeKernelSubtractOutcome.
From CppL Require Import NativeKernelNodeSearch NativeKernelNodePacking NativeKernelOwnerStorage.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Open Scope Z_scope.

Definition appropriate E p :=
  node_members E (RInt (KU 32)) (RInt (KI 128)) <= extent (node_at E p) /\
  (aligned (node_request E) | p).

Definition physical E bs ps :=
  disjoint (map (node_at E) ps ++ bs) /\ Forall (appropriate E) ps.

Lemma room_physical : forall E bs p, disjoint bs ->
  (room_for E bs p = true <-> disjoint (node_at E p :: bs) /\ appropriate E p).
Proof.
  intros E bs p D. unfold room_for, available, appropriate.
  repeat rewrite Bool.andb_true_iff. pose proof (node_alignment E) as Pos.
  split.
  - intros [[[[Size Lo] Hi] Align] Gaps].
    apply Z.leb_le in Size, Lo, Hi. apply Z.eqb_eq in Align.
    split; [|split; [exact Size|apply Z.mod_divide; [lia|exact Align]]].
    destruct D as [cs [P L]].
    assert (Apart : Forall (fun y => separate (node_at E p) y = true) cs).
    { apply (Permutation_Forall P). now rewrite Forall_forall, <- forallb_forall. }
    assert (SizeOk : 0 <= extent (node_at E p) <= difference_max).
    { split; [apply Z.lt_le_incl, object_positive|apply object_bounded]. }
    destruct (lay_between cs 0 (node_at E p) L Lo SizeOk Hi Apart) as [layout [Move Valid]].
    exists layout. split; [eapply Permutation_trans; [apply perm_skip; exact P|exact Move]|exact Valid].
  - intros [Together [Fits Align]]. destruct (block_gaps _ _ Together) as [Lo [Hi Gaps]].
    split; [split; [split; [split; [now apply Z.leb_le|]|]|]|].
    + apply Z.leb_le. exact Lo.
    + apply Z.leb_le. exact Hi.
    + apply Z.eqb_eq, Z.mod_divide; [lia|exact Align].
    + rewrite forallb_forall. exact (proj1 (Forall_forall _ _) Gaps).
Qed.

Lemma physical_tail : forall E bs p ps, physical E bs (p :: ps) ->
  physical E (node_at E p :: bs) ps.
Proof.
  intros E bs p ps [[cs [P L]] Aligned]. split.
  - exists cs. split; [|exact L]. eapply Permutation_trans; [|exact P].
    apply Permutation_sym, Permutation_middle.
  - exact (Forall_inv_tail Aligned).
Qed.

Lemma physical_head : forall E bs p ps, physical E bs (p :: ps) ->
  room_for E bs p = true.
Proof.
  intros E bs p ps H. pose proof (physical_tail _ _ _ _ H) as [Tail _].
  assert (D : disjoint (node_at E p :: bs)).
  { exact (NativeKernelOwnerStorage.drop_blocks _ _ Tail). }
  apply room_physical; [exact (disjoint_tail _ _ D)|].
  exact (conj D (Forall_inv (proj2 H))).
Qed.

Theorem layout_placement : forall E ps bs, disjoint bs ->
  (placement E bs ps <-> physical E bs ps).
Proof.
  intros E ps. induction ps as [|p ps IH]; intros bs D.
  - split; [intros _; split; [exact D|constructor]|intros _; exact I].
  - split.
    + intros [Here More]. destruct (proj1 (room_physical _ _ _ D) Here) as [B A].
      destruct (proj1 (IH _ B) More) as [[cs [P L]] Rest]. split.
      * exists cs. split; [|exact L]. eapply Permutation_trans; [|exact P].
        apply Permutation_middle.
      * now constructor.
    + intros H. pose proof (physical_head _ _ _ _ H) as Here.
      split; [exact Here|]. apply (proj2 (IH _ (proj1 (proj1 (room_physical _ _ _ D) Here)))).
      exact (physical_tail _ _ _ _ H).
Qed.

Theorem packing_exact : forall E bs n, disjoint bs ->
  (place_nodes E bs n = None <->
    ~ exists ps, length ps = n /\ physical E bs ps).
Proof.
  intros E bs n D. split.
  - intros No (ps & <- & H). apply (proj1 (no_room_exact _ _ _) No).
    exact (placed_capacity _ _ _ (proj2 (layout_placement _ _ _ D) H)).
  - intros No. destruct (place_nodes E bs n) as [ps|] eqn:Run; [|reflexivity].
    destruct (place_nodes_sound _ _ _ _ Run) as [Len Plan].
    exfalso. apply No. exists ps. exact (conj Len (proj1 (layout_placement _ _ _ D) Plan)).
Qed.

(* Record addresses by the fresh identities returned by the constructor. *)
Fixpoint addresses (ids : list nat) (ps : list Z) (j : nat) : Z :=
  match ids, ps with
  | i :: is', p :: rest => if Nat.eqb j i then p else addresses is' rest j
  | _, _ => -1
  end.

Lemma address_list : forall ids ps, NoDup ids -> length ps = length ids ->
  map (addresses ids ps) ids = ps.
Proof.
  induction ids as [|i ids IH]; intros [|p ps] Unique Len; try discriminate; [reflexivity|].
  apply NoDup_cons_iff in Unique as [Out Tail]. cbn [map].
  replace (addresses (i :: ids) (p :: ps) i) with p by (cbn [addresses]; now rewrite Nat.eqb_refl).
  f_equal. transitivity (map (addresses ids ps) ids); [|apply IH; [exact Tail|now injection Len]].
  apply map_ext_in. intros j Inside. cbn [addresses].
  destruct (Nat.eqb_spec j i) as [->|]; [contradiction|reflexivity].
Qed.

Lemma new_node_list : forall E n f address ids,
  Forall (fun i => (n <= i)%nat) ids ->
  map (copy_blocks E n f address) ids = map (node_at E) (map address ids).
Proof.
  intros E n f address ids Fresh. rewrite map_map. apply map_ext_in.
  intros i InI. apply Forall_forall with (x:=i) in Fresh; [|exact InI].
  unfold copy_blocks. now rewrite (proj2 (Nat.ltb_ge _ _) Fresh).
Qed.

Lemma old_node_list : forall E n f address ids,
  Forall (fun i => (i < n)%nat) ids ->
  map (copy_blocks E n f address) ids = map f ids.
Proof.
  intros E n f address ids Old. apply map_ext_in.
  intros i InI. apply Forall_forall with (x:=i) in Old; [|exact InI].
  unfold copy_blocks. now rewrite (proj2 (Nat.ltb_lt _ _) Old).
Qed.

Theorem constructor_placement : forall E n f ids old reserve ps,
  NoDup ids -> Forall (fun i => (n <= i)%nat) ids -> Forall (fun i => (i < n)%nat) old ->
  resident E (RInt (KU 32)) (RInt (KI 128)) f old ->
  disjoint (map f old ++ reserve) ->
  place_nodes E (map f old ++ reserve) (length ids) = Some ps ->
  let address := addresses ids ps in let blocks := copy_blocks E n f address in
    copy_space E blocks address ids old = true /\
    map address ids = ps /\ disjoint (map blocks (ids ++ old) ++ reserve).
Proof.
  intros E n f ids old reserve ps Unique Fresh Prior [Old Sizes] Together Run address blocks.
  destruct (place_nodes_sound _ _ _ _ Run) as [Len Plan].
  pose proof (address_list _ _ Unique Len) as Assigned.
  destruct (proj1 (layout_placement _ _ _ Together) Plan) as [D Fits].
  assert (Both : disjoint (map blocks (ids ++ old) ++ reserve)).
  { unfold blocks, address. rewrite map_app, (old_node_list _ _ _ _ _ Prior),
      (new_node_list _ _ _ _ _ Fresh), Assigned, <- app_assoc. exact D. }
  split; [|exact (conj Assigned Both)]. apply copy_space_complete.
  - exact Fresh.
  - apply Forall_forall. intros i H. apply Forall_forall with (x:=address i) in Fits.
    + exact (proj2 Fits).
    + change (map address ids = ps) in Assigned. rewrite <- Assigned. now apply in_map.
  - split.
    + exact (NativeKernelOwnerStorage.middle_blocks [] _ _ Both).
    + unfold blocks, address. rewrite map_app, (old_node_list _ _ _ _ _ Prior),
        (new_node_list _ _ _ _ _ Fresh), Assigned.
      apply Forall_app. split; [|exact Sizes]. apply Forall_forall.
      intros b H. apply in_map_iff in H as (p & <- & Member).
      apply Forall_forall with (x:=p) in Fits; [exact (proj1 Fits)|exact Member].
Qed.

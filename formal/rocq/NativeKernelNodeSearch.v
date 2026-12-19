(* Search only at zero and the aligned ends of live blocks.  The
   completeness proof works for arbitrary block order, padding,
   fragmentation, and blocks whose right endpoint is size_max + 1. *)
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
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Open Scope bool_scope.

Definition block_end b := base b + extent b.
Definition boundaries bs := 0 :: map block_end bs.

Lemma predecessor_boundary : forall bs p, 0 <= p ->
  exists x, In x (boundaries bs) /\ 0 <= x <= p /\
    forall b, In b bs -> block_end b <= p -> block_end b <= x.
Proof.
  induction bs as [|b bs IH]; intros p L.
  - exists 0. split; [now left|]. split; [lia|intros c []].
  - destruct (IH p L) as (x & X & B & Prior).
    destruct (Z_le_dec (block_end b) p) as [Fits|Past].
    + destruct (Z_le_dec x (block_end b)) as [Later|Earlier].
      * exists (block_end b). split; [right; now left|]. split; [lia|].
        intros c [<-|H] Le; [lia|]. specialize (Prior c H Le). lia.
      * exists x. split; [destruct X; [now left|right; now right]|].
        split; [lia|]. intros c [<-|H] Le; [lia|now apply Prior].
    + exists x. split; [destruct X; [now left|right; now right]|].
      split; [lia|]. intros c [<-|H] Le; [lia|now apply Prior].
Qed.

Lemma least_alignment : forall x a p, 0 < a -> x <= p -> (a | p) ->
  align_up x a <= p.
Proof.
  intros x a p A Le [k ->]. unfold align_up.
  assert ((x + a - 1) / a < k + 1).
  { apply Z.div_lt_upper_bound; [lia|nia]. }
  nia.
Qed.

Lemma node_alignment : forall E, 0 < aligned (node_request E).
Proof.
  intros E. destruct (object_aligned E (RClass s_node)) as [k [K Eq]].
  cbn [node_request aligned]. rewrite Eq. apply Z.pow_pos_nonneg; lia.
Qed.

Definition node_starts E bs :=
  map (fun x => align_up x (aligned (node_request E))) (boundaries bs).

Theorem boundary_suffices : forall E tk tv bs p,
  available E tk tv bs p = true ->
  exists q, In q (node_starts E bs) /\ q <= p /\ available E tk tv bs q = true.
Proof.
  intros E tk tv bs p Valid. unfold available in Valid.
  repeat rewrite Bool.andb_true_iff in Valid.
  destruct Valid as [[[[Bytes Lo] Hi] Align] Gaps].
  apply Z.leb_le in Lo, Hi. apply Z.eqb_eq in Align.
  pose proof (node_alignment E) as Pos.
  apply Z.mod_divide in Align; [|lia].
  destruct (predecessor_boundary bs p Lo) as (x & Start & Range & Max).
  pose (q := align_up x (aligned (node_request E))).
  destruct (align_up_spec x _ Pos) as [X D].
  assert (Le : q <= p) by (apply least_alignment; [exact Pos|lia|exact Align]).
  exists q. split; [unfold node_starts; apply in_map_iff; exists x; auto|]. split; [exact Le|].
  unfold available. repeat rewrite Bool.andb_true_iff.
  split; [split; [split; [split; [exact Bytes|]|]|]|].
  - apply Z.leb_le. unfold q. lia.
  - apply Z.leb_le. lia.
  - apply Z.eqb_eq, Z.mod_divide; [lia|exact D].
  - apply forallb_forall. intros b H. apply forallb_forall with (x:=b) in Gaps; [|exact H].
    unfold separate in *. cbn [candidate base extent] in Gaps |- *.
    apply Bool.orb_true_iff in Gaps as [Left|Right]; apply Bool.orb_true_iff.
    + left. apply Z.leb_le in Left. apply Z.leb_le. lia.
    + right. apply Z.leb_le in Right. specialize (Max b H Right).
      unfold block_end in Max. apply Z.leb_le. unfold q. lia.
Qed.

Definition seek_node E tk tv bs :=
  find (available E tk tv bs) (node_starts E bs).

Lemma search_bound : forall E bs, length (node_starts E bs) = S (length bs).
Proof. intros. unfold node_starts, boundaries. rewrite length_map. cbn [length]. now rewrite length_map. Qed.

Theorem seek_sound : forall E tk tv bs p, seek_node E tk tv bs = Some p ->
  available E tk tv bs p = true.
Proof. intros E tk tv bs p H. unfold seek_node in H. apply find_some in H. exact (proj2 H). Qed.

Theorem seek_exhausted : forall E tk tv bs, seek_node E tk tv bs = None <->
  forall p, available E tk tv bs p = false.
Proof.
  intros E tk tv bs. split.
  - intros No p. destruct (available E tk tv bs p) eqn:Ok; [|reflexivity].
    destruct (boundary_suffices _ _ _ _ _ Ok) as (q & H & _ & Found).
    unfold seek_node in No. pose proof (find_none _ _ No q H). congruence.
  - intros No. destruct (seek_node E tk tv bs) as [p|] eqn:Result; [|reflexivity].
    pose proof (seek_sound _ _ _ _ _ Result). specialize (No p). congruence.
Qed.

Definition automatic E (reserve : list block) : placement_strategy :=
  fun active _ =>
    match seek_node E (RInt (KU 32)) (RInt (KI 128)) (active ++ reserve) with
    | Some p => p
    | None => -1
    end.

Lemma available_append : forall E tk tv xs ys p,
  available E tk tv (xs ++ ys) p =
    available E tk tv xs p && forallb (separate (candidate (node_request E) p)) ys.
Proof.
  intros. unfold available. rewrite forallb_app, Bool.andb_assoc. reflexivity.
Qed.

Lemma no_negative_grant : forall E tk tv xs, available E tk tv xs (-1) = false.
Proof.
  intros. unfold available. rewrite Bool.andb_false_r. reflexivity.
Qed.

Theorem automatic_placement : forall E reserve active j,
  let tk := RInt (KU 32) in let tv := RInt (KI 128) in
  let address := automatic E reserve active in
  serves_node (node_allocator E tk tv active address) j = None <->
  serves_node E j = None /\
    available E tk tv (active ++ reserve) (address j) = true.
Proof.
  intros E reserve active j tk tv address.
  cbn [serves_node serve demand_of bytes node_allocator allocation_policy object_size object_alignment refuses].
  rewrite (proj2 (Z.ltb_ge _ _) (object_bounded E (RClass s_node))).
  unfold address, automatic, tk, tv.
  destruct (seek_node E (RInt (KU 32)) (RInt (KI 128)) (active ++ reserve)) as [p|] eqn:Search.
  - pose proof (seek_sound _ _ _ _ _ Search) as Legal.
    rewrite Legal. rewrite available_append in Legal. apply Bool.andb_true_iff in Legal as [Yes _].
    rewrite Yes. destruct (refuses E j 0 _); cbn; intuition congruence.
  - rewrite !no_negative_grant. destruct (refuses E j 0 _); cbn; intuition congruence.
Qed.

Theorem automatic_complete : forall E reserve active j,
  let tk := RInt (KU 32) in let tv := RInt (KI 128) in
  serves_node (node_allocator E tk tv active (automatic E reserve active)) j = None <->
  serves_node E j = None /\ exists p, available E tk tv (active ++ reserve) p = true.
Proof.
  intros E reserve active j tk tv. unfold tk, tv. rewrite automatic_placement.
  split.
  - intros [Grant Ok]. split; [exact Grant|eexists; exact Ok].
  - intros [Grant [p Ok]]. split; [exact Grant|]. unfold automatic.
    destruct (seek_node E (RInt (KU 32)) (RInt (KI 128)) (active ++ reserve)) eqn:Answer.
    + exact (seek_sound _ _ _ _ _ Answer).
    + pose proof (proj1 (seek_exhausted _ _ _ _) Answer p). congruence.
Qed.

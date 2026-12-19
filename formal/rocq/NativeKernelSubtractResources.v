(* Exactness of the byte check. A legal aligned placement of the
   requested size never turns an external grant into a refusal. *)
From Stdlib Require Import List Sorting.Sorted ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeKernelProgram NativeKernelFrameBuffer
  NativeKernelOrderedTable NativeKernelOrderedTableEqual NativeKernelOrderedTableRotate
  NativeKernelOrderedTableRemovePure NativeKernelOrderedTableRemoveErase
  NativeKernelOrderedTableStorage NativeKernelOrderedTableInsert NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory NativeKernelOrderedTableKeys
  NativeKernelOrderedTableSurvivors NativeKernelOrderedTableBorrow NativeKernelSubscriptRows NativeKernelSubscriptStep NativeKernelSubscriptBorrow
  NativeKernelSubscriptWrite NativeKernelSubscriptReplay NativeKernelSubscriptPlacement NativeWideSource
  NativeCxxMaps NativeKernelOrderedTableOutside.
Import ListNotations.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
From CppL Require Import NativeKernelSubscriptAllocation NativeKernelSubtractSchedule.

Lemma laid_limit : forall bs l, laid l bs -> (l <= size_max + 1)%Z.
Proof.
  induction bs as [|b bs IH]; intros l H; [exact H|].
  destruct H as [Lo [Size Tail]]. specialize (IH _ Tail). lia.
Qed.

Lemma laid_prefix_end : forall pre tail x l,
  laid l (pre ++ x :: tail) ->
  (l <= base x)%Z /\ laid (base x + extent x)%Z tail /\
  Forall (fun b => (base b + extent b <= base x)%Z) pre.
Proof.
  induction pre as [|b pre IH]; intros tail x l L.
  - destruct L as [Lo [_ Tail]]. auto.
  - destruct L as [Lo [Size Rest]]. destruct (IH _ _ _ Rest) as [Upper [End Earlier]].
    split; [lia|]. split; [exact End|now constructor].
Qed.

Lemma block_gaps : forall x bs, disjoint (x :: bs) ->
  (0 <= base x)%Z /\ (base x + extent x <= size_max + 1)%Z /\
  Forall (fun y => separate x y = true) bs.
Proof.
  intros x bs [cs [P L]].
  destruct (in_split x cs (Permutation_in x P (or_introl eq_refl))) as [l [r ->]].
  destruct (laid_prefix_end _ _ _ _ L) as [Lo [Tail Earlier]].
  split; [exact Lo|]. split; [exact (laid_limit _ _ Tail)|].
  assert (Order : Permutation bs (l ++ r)).
  { apply (Permutation_cons_inv (a:=x)). eapply Permutation_trans; [exact P|].
    symmetry. apply Permutation_middle. }
  apply (Permutation_Forall (Permutation_sym Order)). apply Forall_app. split.
  - apply Forall_forall. intros b H. apply Forall_forall with (x:=b) in Earlier; [|exact H].
    unfold separate. apply Bool.orb_true_iff. right. now apply Z.leb_le.
  - apply Forall_forall. intros b H. unfold separate. apply Bool.orb_true_iff.
    left. apply Z.leb_le. exact (laid_minimum _ _ _ Tail H).
Qed.

Theorem legal_candidate : forall E tk tv f ids p,
  resident E tk tv f ids ->
  (available E tk tv (map f ids) p = true <->
    fits_node E tk tv f ids (candidate (node_request E) p) /\
    (aligned (node_request E) | p)%Z).
Proof.
  intros E tk tv f ids p Live. split; [now apply available_fits|].
  intros [[D Fits] Divides]. destruct (block_gaps _ _ D) as [Lo [Hi Gaps]].
  unfold available. repeat rewrite Bool.andb_true_iff. repeat split.
  - now apply Z.leb_le.
  - now apply Z.leb_le.
  - now apply Z.leb_le.
  - apply Z.eqb_eq, Z.mod_divide; [|exact Divides].
    destruct (object_aligned E (RClass s_node)) as [a [A Eq]].
    cbn [node_request aligned]. rewrite Eq. apply Z.pow_nonzero; lia.
  - now rewrite forallb_forall, <- Forall_forall.
Qed.

Theorem grant_iff : forall E tk tv f ids address j,
  resident E tk tv f ids ->
  (serves_node (node_allocator E tk tv (map f ids) address) j = None <->
   serves_node E j = None /\
   fits_node E tk tv f ids (candidate (node_request E) (address j)) /\
   (aligned (node_request E) | address j)%Z).
Proof.
  intros E tk tv f ids address j Live.
  rewrite <- (legal_candidate E tk tv f ids _ Live).
  cbn [serves_node serve demand_of bytes node_allocator allocation_policy object_size object_alignment refuses].
  rewrite (proj2 (Z.ltb_ge _ _) (object_bounded E (RClass s_node))).
  destruct (refuses E j 0 _), (available E tk tv (map f ids) (address j)); cbn; intuition congruence.
Qed.

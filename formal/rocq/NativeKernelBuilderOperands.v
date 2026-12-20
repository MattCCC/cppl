(* Extract both operands from a single live Builder cache. Distinct
   keys select different fields even if their normalized expressions
   have equal terms and constants. *)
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
  NativeKernelRowStorage NativeKernelMapStorage NativeKernelBuilderStorage
  NativeKernelExpressionRead NativeKernelNestedCheck NativeKernelArgumentSlices
  NativeKernelNestedDonor NativeKernelExpressionScan NativeKernelBuilderInterior
  NativeKernelExpressionIntervals NativeKernelArgumentPlacement NativeKernelNestedReservations
  NativeKernelTablePairRead NativeKernelNestedReplay NativeKernelSubtractionInputs NativeKernelExpressionExit
  NativeKernelCallerLifetime NativeKernelMemoryEntry NativeKernelSubtractAgreement.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Lemma cache_alias : forall c i j,
  same_expression (values_path c i) (values_path c j) = true <-> i = j.
Proof.
  intros. rewrite same_expression_exact. cbn [values_path root path]. split.
  - intros [_ H]. congruence.
  - intros ->. auto.
Qed.

Lemma separate_cache_rows : forall (xt : list (nat * bool * term * (list (nat * Z) * Z))) c i j w s t R x w' s' t' D y,
  nth_error xt i = Some (w,s,t,(R,x)) ->
  nth_error xt j = Some (w',s',t',(D,y)) ->
  (w,s,t) <> (w',s',t') ->
  same_expression (values_path c i) (values_path c j) = false.
Proof.
  intros * First Last Ne. destruct (same_expression _ _) eqn:Test; [|reflexivity].
  apply cache_alias in Test. subst j. rewrite First in Last. congruence.
Qed.

Theorem builder_operands : forall E low under args V im m c ds L G budget S
    w s t e w' s' t' e',
  builder_at V c ds L G budget S -> below m V ->
  read_image E low under (owners_of V args) im = true ->
  find_value (svalues S) w s t = Some e -> find_value (svalues S) w' s' t' = Some e' ->
  (w,s,t) <> (w',s',t') ->
  exists i j R x l D y r, expr_same R x e /\ expr_same D y e' /\
    read_nested under V (values_path c i) = Some ((R,x),l) /\
    read_nested under V (values_path c j) = Some ((D,y),r) /\
    i <> j /\ (snd l + length R <= snd r \/ snd r + length D <= snd l) /\
    contained (surrounding im r D) (nested_nodes im l R).
Proof.
  intros * Live Bound Read Left Right Ne.
  destruct (builder_storage_at E low under args V im m c ds L G budget S Live Bound Read)
    as (vt & xt & dt & _ & Values & _ & _ & _ & Cache & _).
  destruct (values_complete E under V im c S xt Values Cache _ _ _ _ Left)
    as (i & R & x & l & A & Spec & Lhs).
  destruct (values_complete E under V im c S xt Values Cache _ _ _ _ Right)
    as (j & D & y & r & B & Spec' & Rhs).
  pose proof (separate_cache_rows xt c i j w s t R x w' s' t' D y A B Ne) as Diff.
  exists i,j,R,x,l,D,y,r. split; [exact Spec|]. split; [exact Spec'|].
  split; [exact Lhs|]. split; [exact Rhs|].
  split; [intros Same; apply (proj2 (cache_alias c i j)) in Same; congruence|].
  split; [exact (row_intervals _ _ _ _ _ _ _ _ _ _ Lhs Rhs Diff)|].
  exact (reserved_left _ _ _ _ _ _ _ _ _ _ im Lhs Rhs Diff).
Qed.

Theorem cached_subtraction : forall E low under args V im m c ds L G budget S
    w s t e w' s' t' e',
  builder_at V c ds L G budget S -> live (State V m) ->
  read_image E low under (owners_of V args) im = true ->
  find_value (svalues S) w s t = Some e -> find_value (svalues S) w' s' t' = Some e' ->
  (w,s,t) <> (w',s',t') ->
  exists i j R x l D y r, expr_same R x e /\ expr_same D y e' /\ i <> j /\
    contained (surrounding im r D) (nested_nodes im l R) /\
    forall M n a b left right,
    forallb (accommodates E) (nested_nodes im r D) = true ->
    pair_observation false M n a b R D left right ->
    let p := values_path c i in let q := values_path c j in
    check_nested E low under args im V m p q M n a b = Some (((R,x),l),((D,y),r),(left,right)) /\
    exists o, ends (builder_subtract E (RLoc p) (RLoc q)) (State V m) o /\
      subtraction_exit E (RLoc p) (RLoc q) R D x y (State V m) o.
Proof.
  intros * Builder Live Image First Second Ne.
  destruct (builder_operands E low under args V im m c ds L G budget S w s t e w' s' t' e'
    Builder (stacked_below _ _ Live) Image First Second Ne)
    as (i & j & R & x & l & D & y & r & A & B & Lhs & Rhs & Diff & _ & Keep).
  exists i,j,R,x,l,D,y,r. split; [exact A|]. split; [exact B|]. split; [exact Diff|].
  split; [exact Keep|]. intros M n a b left right OK Pair p q.
  assert (Check : check_nested E low under args im V m p q M n a b =
    Some (((R,x),l),((D,y),r),(left,right))).
  { apply check_nested_exact. split; [exact Live|]. split; [exact Image|]. split; [exact Lhs|].
    split; [exact Rhs|]. split; [exact OK|].
    destruct (same_expression p q) eqn:Test; [|exact Pair].
    exact (False_rect _ (Diff (proj1 (cache_alias c i j) Test))). }
  split; [exact Check|].
  destruct (nested_execution _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Check)
    as (o & End & _ & Exit & _). exists o. auto.
Qed.

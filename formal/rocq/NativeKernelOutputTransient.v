From Stdlib Require Import Arith List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationLog
  NativeKernelAllocationReconcile NativeKernelAllocationFrame NativeKernelAllocationRetirement
  NativeKernelGrantOwnership NativeKernelGrantUnwind NativeKernelIssuedGrants NativeKernelScopedRecovery.
From CppL Require Import NativeKernelOutputScope NativeKernelPeakLimit NativeKernelTracePressure NativeKernelScopedPressure.
From CppL Require Import NativeKernelOutputLifetimes NativeKernelAllocationCoverage NativeKernelOwnerStorage NativeKernelImageStorage NativeKernelSubscriptAllocation NativeKernelNodePacking NativeKernelPhysicalNodes NativeKernelOutputResult NativeKernelOutputPool NativeKernelOrderedTableSteps.
Import ListNotations.
Local Open Scope nat_scope.

(* Every freshly allocated block, including one that is erased before
   return, must fit in the space left by the caller and the donor. *)
Definition grant_fits E bs b :=
  b = node_at E (base b) /\ room_for E bs (base b) = true.

Definition event_fits E bs event :=
  match event with
  | GrantBlock _ b => grant_fits E bs b
  | DropBlock _ _ => True
  end.

Lemma allocated_in_trace : forall actions initial final id b,
  arena_ok initial -> replay_events initial actions = Some final ->
  In (id,b) (active final) ->
  In (id,b) (active initial) \/ In (GrantBlock id b) actions.
Proof.
  induction actions as [|event actions IH];intros * Ok Run Live.
  - injection Run as <-. now left.
  - cbn [replay_events] in Run.
    destruct (arena_step initial event) as [mid|] eqn:Step;[|discriminate].
    destruct (IH _ _ _ _ (step_preserves _ _ _ Ok Step) Run Live) as [Early|Late].
    + apply (proj1 (membership_step _ _ _ _ _ Ok Step)) in Early.
      destruct event as [key c|key address];cbn [lifetime_step] in Early.
      * destruct Early as [[-> ->]|Old];[right;now left|now left].
      * left. exact (proj2 Early).
    + right. now right.
Qed.

Lemma scoped_nodes_fit : forall E bs initial events final held,
  Forall (event_fits E bs) events -> scoped_run initial events final held ->
  Forall (grant_fits E bs) (map snd held).
Proof.
  intros * Fits [Ok [Run Own]]. apply Forall_forall. intros b I.
  apply in_map_iff in I as [[id c] [Eq Member]]. cbn in Eq. subst c.
  assert (Live : In (id,b) (active final)).
  { eapply Permutation_in;[exact (owns_inventory _ _ _ Own)|apply in_or_app;now left]. }
  destruct (allocated_in_trace _ _ _ _ _ Ok Run Live) as [Old|New].
  - exfalso. exact (owns_separation _ _ _ Own id (in_map fst _ _ Member) (in_map fst _ _ Old)).
  - exact (proj1 (Forall_forall _ _) Fits _ New).
Qed.

Lemma join_occupied : forall xs bs,
  disjoint xs -> disjoint bs -> Forall (fun b => disjoint (b :: bs)) xs ->
  disjoint (xs ++ bs).
Proof.
  induction xs as [|b xs IH];intros bs X B Gaps;[exact B|].
  inversion Gaps as [|? ? Pair Rest];subst.
  pose proof (IH bs (disjoint_tail _ _ X) B Rest) as Tail.
  apply scan_exact in X,Pair,Tail. apply scan_exact. cbn [app scan_blocks] in *.
  apply andb_true_iff in X as [Room _]. apply andb_true_iff in Pair as [Outside _].
  unfold room_between in *. rewrite forallb_app,Tail.
  apply andb_true_iff in Room as [Size Left]. apply andb_true_iff in Outside as [_ Right].
  now rewrite Size,Left,Right.
Qed.

Theorem prefix_physical : forall E bs initial events final held,
  disjoint bs -> Forall (event_fits E bs) events -> scoped_run initial events final held ->
  map snd held = map (node_at E) (node_bases held) /\ physical E bs (node_bases held).
Proof.
  intros * B Fits Run. pose proof (scoped_nodes_fit _ _ _ _ _ _ Fits Run) as Fresh.
  destruct Run as [_ [_ Own]].
  pose proof (disjoint_transport _ _ (proj2 (proj2 (proj1 Own)))
    (Permutation_sym (owns_blocks _ _ _ Own))) as All.
  pose proof (middle_blocks [] _ _ All) as Separate.
  assert (Exact : map snd held = map (node_at E) (node_bases held)).
  { unfold node_bases. revert Fresh. generalize (map snd held).
    intros xs Rows. induction Rows as [|b xs [Eq _] Tail IH];[reflexivity|].
    cbn [map]. now f_equal. }
  split;[exact Exact|]. split.
  - rewrite <- Exact. apply join_occupied;[exact Separate|exact B|].
    apply Forall_forall. intros b I. destruct (proj1 (Forall_forall _ _) Fresh b I) as [Eq Room].
    rewrite Eq. exact (proj1 (proj1 (room_physical _ _ _ B) Room)).
  - unfold node_bases. apply Forall_forall. intros p I. apply in_map_iff in I as [b [<- Member]].
    exact (proj2 (proj1 (room_physical _ _ _ B) (proj2 (proj1 (Forall_forall _ _) Fresh _ Member)))).
Qed.

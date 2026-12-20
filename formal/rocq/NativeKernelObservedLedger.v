From Stdlib Require Import List Arith Bool ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelLinearState NativeKernelLinear NativeKernelOrderedTable
  NativeKernelOrderedTableCopy NativeKernelCallerLifetime NativeKernelMemoryEntry
  NativeKernelImageStorage NativeKernelImageNodes NativeKernelSubtractCopy
  NativeKernelSubtractAgreement NativeKernelSubtractDecision NativeKernelNodeCapacity
  NativeKernelExpressionRead NativeKernelExpressionExit NativeKernelExpressionScan
  NativeKernelScannedSubtraction NativeKernelImageExecution NativeKernelPlacedSubtract
  NativeKernelTablePairRead NativeKernelSubtractionInputs NativeKernelStackOwners
  NativeKernelStackOperands NativeKernelArgumentImage NativeKernelBorrowedWindow
  NativeKernelNestedDonor NativeCxxOperands NativeKernelNestedCheck.
From CppL Require Import NativeKernelAllocationTickets NativeKernelAllocationState
  NativeKernelAllocationLog NativeKernelAllocationImage NativeKernelAllocationPacking
  NativeKernelAllocationReconcile NativeKernelAllocationFrame NativeKernelNodeRetry.
From CppL Require Import NativeKernelTableRead NativeKernelTreeRead NativeKernelOrderedTableHistory NativeKernelMemoryImage.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* The allocation log determines the image and the outside reservations.
   The typed heap and the two borrowed paths determine both trees. *)
Definition observe_pair E low under args log ids data V m p q M n a b :=
  match recorded_image E low under (owners_of V args) log ids data with
  | None => None
  | Some (im,extra) =>
      option_map (fun decoded => (im,extra,decoded))
        (check_nested E low under args im V m p q M n a b)
  end.

Theorem observation_exact : forall E low under args log ids data V m p q M n a b im extra decoded,
  observe_pair E low under args log ids data V m p q M n a b = Some (im,extra,decoded) <->
  recorded_image E low under (owners_of V args) log ids data = Some (im,extra) /\
  check_nested E low under args im V m p q M n a b = Some decoded.
Proof.
  intros. unfold observe_pair.
  destruct (recorded_image _ _ _ _ _ _ _) as [[actual other]|] eqn:Image.
  - split.
    + destruct (check_nested _ _ _ _ _ _ _ _ _ _ _ _ _) eqn:Read;[|discriminate].
      intros H. injection H as -> -> ->. now split.
    + intros [Eq Read]. injection Eq as -> ->. now rewrite Read.
  - split;[discriminate|intros [Eq _];discriminate].
Qed.

Theorem observation_arena : forall E low under args log ids data V m p q M n a b im extra decoded,
  observe_pair E low under args log ids data V m p q M n a b = Some (im,extra,decoded) ->
  exists heap, audit_events log = Some heap /\ arena_ok heap /\
    Permutation (allocations im ++ map snd extra) (inventory heap).
Proof.
  intros * Scan. apply observation_exact in Scan as [Image _].
  destruct (recorded_inversion _ _ _ _ _ _ _ _ _ Image) as (heap & sel & Log & _).
  exists heap. split;[exact Log|]. split;[exact (audited_arena _ _ Log)|].
  exact (recorded_inventory _ _ _ _ _ _ _ _ _ _ Image Log).
Qed.

Theorem observation_trees : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  pair_observation (same_expression p q) M n a b R D t u.
Proof.
  intros * Scan. apply observation_exact in Scan as [_ Check].
  apply check_nested_exact in Check as (_ & _ & _ & _ & _ & Both). exact Both.
Qed.

Theorem observation_shared : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  (a = b <-> root p = root q /\ path p = path q) /\ (a = b -> t = u).
Proof.
  intros * Scan. rewrite <- same_expression_exact.
  destruct (observation_trees E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan)
    as (_ & _ & _ & _ & _ & Own).
  destruct (same_expression p q).
  - destruct Own as [-> ->]. split;[split|intros];reflexivity.
  - assert (Different : a <> b).
    { intros ->. exact (Own b (or_introl eq_refl) (or_introl eq_refl)). }
    split;[split|];congruence.
Qed.

Theorem observation_distinct : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  a <> b -> NoDup ((a :: cells t) ++ (b :: cells u)).
Proof.
  intros * Scan Apart.
  destruct (observation_trees E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan)
    as (_ & T & _ & U & _ & Own).
  destruct (same_expression p q);[destruct Own; contradiction|].
  pose proof (proj2 (separate_ownership _ _ _ _ (table_owned _ _ _ _ _ T)
    (table_owned _ _ _ _ _ U)) Own) as Unique.
  cbn [pair_ownership] in Unique. now apply unique_cells_exact in Unique.
Qed.

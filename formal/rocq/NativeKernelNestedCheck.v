(* A root can contain several distinct maps. Read each expression
   through its own checked path and generation before identifying the
   physical table by root and path. Extra temporaries stay reserved. *)
From Stdlib Require Import List Arith Bool ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelLinearState NativeKernelLinear NativeKernelOrderedTable
  NativeKernelOrderedTableCopy NativeKernelCallerLifetime NativeKernelMemoryEntry
  NativeKernelImageStorage NativeKernelImageNodes NativeKernelSubtractCopy
  NativeKernelSubtractAgreement NativeKernelSubtractDecision NativeKernelNodeCapacity
  NativeKernelExpressionRead NativeKernelExpressionExit NativeKernelExpressionScan
  NativeKernelScannedSubtraction NativeKernelImageExecution NativeKernelPlacedSubtract
  NativeKernelTablePairRead NativeKernelSubtractionInputs NativeKernelStackOwners
  NativeKernelStackOperands NativeKernelArgumentImage NativeKernelBorrowedWindow
  NativeKernelNestedDonor NativeCxxOperands.
Import ListNotations.
Local Open Scope nat_scope.

Definition same_expression p q :=
  Nat.eqb (root p) (root q) && list_same _ step_same (path p) (path q).

Lemma same_expression_exact : forall p q,
  same_expression p q = true <-> root p = root q /\ path p = path q.
Proof. intros. unfold same_expression. rewrite andb_true_iff, Nat.eqb_eq, (list_same_iff _ _ step_same_iff). reflexivity. Qed.

Definition read_nested under V p :=
  match fetch V p, borrowed_offsets under V p with
  | Some v, Some pos => option_map (fun e => (e,pos)) (ordered_expression v)
  | _, _ => None
  end.

Lemma read_nested_exact : forall under V p R x pos,
  read_nested under V p = Some ((R,x),pos) <->
  fetch V p = Some (enc_expression R x) /\ increasing R /\ borrowed_offsets under V p = Some pos.
Proof.
  intros. unfold read_nested. split.
  - destruct (fetch V p) as [v|]; [|discriminate].
    destruct (borrowed_offsets under V p) as [i|]; [|discriminate].
    destruct (ordered_expression v) as [[D y]|] eqn:Read; [|discriminate].
    intros H. injection H as -> -> ->. apply ordered_expression_exact in Read as [-> Inc]. auto.
  - intros [-> [Inc ->]]. rewrite (proj2 (ordered_expression_exact _ _ _) (conj eq_refl Inc)). reflexivity.
Qed.

Lemma shared_expression_read : forall under V p q R x l D y r,
  same_expression p q = true ->
  read_nested under V p = Some ((R,x),l) -> read_nested under V q = Some ((D,y),r) ->
  R = D /\ x = y /\ l = r.
Proof.
  intros * Equal L H. apply same_expression_exact in Equal as [Root Path].
  unfold read_nested, fetch, borrowed_offsets in L,H. rewrite Root, Path in L.
  destruct (lookup (root q) V) as [c|]; [|discriminate].
  destruct (current p c), (current q c); try discriminate.
  rewrite L in H. injection H as -> -> ->. auto.
Qed.

Lemma expired_nested : forall under s p, expired s p ->
  read_nested under (memory s) p = None.
Proof.
  intros under s p Old. unfold read_nested. rewrite (proj1 (expired_unreadable _ _ Old)). reflexivity.
Qed.

Definition check_nested E low under args im V m p q M n a b :=
  if live_check m V && read_image E low under (owners_of V args) im then
    match read_nested under V p, read_nested under V q with
    | Some ((R,x),l), Some ((D,y),r) =>
      if forallb (accommodates E) (nested_nodes im r D) then
        option_map (fun trees => (((R,x),l),((D,y),r),trees))
          (read_pair (same_expression p q) M n a b R D)
      else None
    | _,_ => None
    end
  else None.

Theorem check_nested_exact : forall E low under args im V m p q M n a b R x l D y r t u,
  check_nested E low under args im V m p q M n a b = Some (((R,x),l),((D,y),r),(t,u)) <->
  live (State V m) /\ read_image E low under (owners_of V args) im = true /\
  read_nested under V p = Some ((R,x),l) /\ read_nested under V q = Some ((D,y),r) /\
  forallb (accommodates E) (nested_nodes im r D) = true /\
  pair_observation (same_expression p q) M n a b R D t u.
Proof.
  intros. unfold check_nested. split.
  - destruct (_ && _) eqn:Input; [|discriminate].
    destruct (read_nested under V p) as [[[A i] j]|] eqn:L; [|discriminate].
    destruct (read_nested under V q) as [[[B k] z]|] eqn:H; [|discriminate].
    destruct (forallb _ _) eqn:Space; [|discriminate].
    destruct (read_pair _ _ _ _ _ _ _) as [[v w]|] eqn:Trees; [|discriminate].
    intros Check. injection Check as -> -> -> -> -> -> -> ->.
    rewrite andb_true_iff, live_check_exact in Input. destruct Input as [Live Read].
    split; [exact Live|]. split; [exact Read|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact Space|].
    apply read_nested_exact in L as (Get & I & At). apply read_nested_exact in H as (Get' & J & At').
    destruct (nested_expression _ _ _ _ _ _ _ _ _ _ Read Get At) as (_ & _ & FR & _).
    destruct (nested_expression _ _ _ _ _ _ _ _ _ _ Read Get' At') as (_ & _ & FD & _).
    exact (proj1 (read_pair_exact _ _ _ _ _ _ _ _ _ FR I FD J) Trees).
  - intros (Live & Read & L & H & Space & Pair).
    rewrite (proj2 (live_check_exact _ _) Live), Read, L, H, Space.
    apply read_nested_exact in L as (Get & I & At). apply read_nested_exact in H as (Get' & J & At').
    destruct (nested_expression _ _ _ _ _ _ _ _ _ _ Read Get At) as (_ & _ & FR & _).
    destruct (nested_expression _ _ _ _ _ _ _ _ _ _ Read Get' At') as (_ & _ & FD & _).
    rewrite (proj2 (read_pair_exact _ _ _ _ _ _ _ _ _ FR I FD J) Pair). reflexivity.
Qed.

Theorem nested_alias_exact : forall E low under args im V m p q M n a b result,
  check_nested E low under args im V m p q M n a b = Some result ->
  (a = b <-> root p = root q /\ path p = path q).
Proof.
  intros * Check. unfold check_nested in Check.
  destruct (_ && _); [|discriminate]. destruct (read_nested under V p) as [[[A i] j]|]; [|discriminate].
  destruct (read_nested under V q) as [[[B k] z]|]; [|discriminate].
  destruct (forallb _ _); [|discriminate].
  destruct (read_pair _ _ _ _ _ _ _) as [[v w]|] eqn:Trees; [|discriminate].
  rewrite <- same_expression_exact, <- (no_alias_mismatch _ _ _ _ _ _ _ _ _ Trees). symmetry. apply Nat.eqb_eq.
Qed.

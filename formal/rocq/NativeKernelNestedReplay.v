(* Both references can point into one caller allocation. The initial
   observations determine the expressions and all node reservations.
   Check the observations again at the actual exit clock. *)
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
  NativeKernelNestedDonor NativeKernelNestedCheck NativeKernelNestedCopy.
Import ListNotations.
Local Open Scope nat_scope.

Theorem nested_execution : forall E low under args im V m p q M n a b R x l D y r t u,
  check_nested E low under args im V m p q M n a b = Some (((R,x),l),((D,y),r),(t,u)) ->
  exists o, ends (builder_subtract E (RLoc p) (RLoc q)) (State V m) o /\
    (forall depth z, builder_subtract E (RLoc p) (RLoc q) depth (State V m) = Some z -> z = o) /\
    subtraction_exit E (RLoc p) (RLoc q) R D x y (State V m) o /\
    let s := exit_state (State V m) o in
    check_nested E low under args im (memory s) (next s) p q M n a b =
      Some (((R,x),l),((D,y),r),(t,u)).
Proof.
  intros * Check. apply check_nested_exact in Check as [Live Rest].
  pose proof Rest as (Read & L & H & _).
  apply read_nested_exact in L as (Get & I & At). apply read_nested_exact in H as (Get' & J & At').
  destruct (nested_expression _ _ _ _ _ _ _ _ _ _ Read Get At) as (_ & _ & FR & X & _).
  destruct (nested_expression _ _ _ _ _ _ _ _ _ _ Read Get' At') as (_ & _ & FD & Y & _).
  destruct (live_subtraction V m E (RLoc p) (RLoc q) R D x y Live
    (proj2 (inspect_expression_exact V (RLoc p) R x) Get) (proj2 (inspect_expression_exact V (RLoc q) D y) Get')
    FR I X FD J Y) as (o & End & Unique & Exit).
  destruct (exit_storage _ _ _ _ _ _ _ _ _ Exit) as [Keep [Clock _]].
  exists o. split; [exact End|]. split; [exact Unique|]. split; [exact Exit|].
  cbv zeta. rewrite Keep. apply check_nested_exact. split; [|exact Rest].
  exact (stacked_later _ _ _ Live Clock).
Qed.

Theorem nested_overflow : forall E low under args im V m p q M n a b R x l D y r t u,
  check_nested E low under args im V m p q M n a b = Some (((R,x),l),((D,y),r),(t,u)) ->
  ~ difference_fits R D x y -> forall depth returned payload,
  builder_subtract E (RLoc p) (RLoc q) depth (State V m) <>
    Some (Returned returned (expression_success payload)).
Proof.
  intros * Check Bad depth returned payload Done.
  destruct (nested_execution _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Check)
    as (o & _ & Unique & Exit & _).
  specialize (Unique _ _ Done). subst o. exact (overflow_forbids_success _ _ _ _ _ _ _ _ _ _ Exit Bad).
Qed.

Theorem nested_replay : forall E low under args im V m p q M n a b R x l D y r t u
    depth returned payload sc env,
  check_nested E low under args im V m p q M n a b = Some (((R,x),l),((D,y),r),(t,u)) ->
  builder_subtract E (RLoc p) (RLoc q) depth (State V m) = Some (Returned returned (expression_success payload)) ->
  memory returned = V /\ m <= next returned /\
  payload = enc_expression (subtract_rows D R) (x-y) /\
  wp (copy_local E a)
    (fun s z => exists t',
      z = RVal (VObj s_table [(s_root,owner_of t')]) /\ copy_of t t' /\ rows t' = enc_terms R /\
      nested_run E r im sc env b u V m R D x y payload s t')
    (fun s e => memory s = M /\ only_allocation e) (State M n).
Proof.
  intros * Check Done.
  apply check_nested_exact in Check as (Live & Read & L & H & Ready & Bound & T & Rows & U & Donor & _).
  apply read_nested_exact in L as (Get & I & At). apply read_nested_exact in H as (Get' & J & At').
  exact (successful_nested_subtraction E low under args im sc env M n a b t u
    V m R D x y p q l r E returned payload Read Get At Get' At' Ready T U Bound Rows Donor
    (stacked_below _ _ Live) (completed_subtraction _ _ _ _ _ _ Done)).
Qed.

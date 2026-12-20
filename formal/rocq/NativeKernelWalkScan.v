From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxMachine NativeCxxHeap NativeKernelOrderedTable NativeCxxValue NativeCxxInteger NativeCxxRepresentation
  NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideMemory NativeWideInputs
  NativeX86Copy NativeX86Empty NativeX86Result NativeX86Image NativeX86Traversal.
From CppL Require Import NativeKernelWalkDecode.
From CppL Require Import NativeKernelWalkTargets NativeKernelWalkStep.
From CppL Require Import NativeKernelWalkFirst.
From CppL Require Import NativeKernelWalkErase NativeKernelWalkSibling NativeKernelWalkParent.
From CppL Require Import NativeKernelWalkClock.
From CppL Require Import NativeKernelWalkLinks NativeKernelWalkKeep.
From CppL Require Import NativeKernelWalkMinimum.
From CppL Require Import NativeKernelWalkDescent NativeKernelWalkClimb.
From CppL Require Import NativeKernelWalkChain.
From CppL Require Import NativeKernelWalkInorder.
From CppL Require Import NativeKernelWalkStop NativeKernelWalkSeek NativeKernelWalkRows.
Import ListNotations.
Local Open Scope Z_scope.

(* Project the cursor path only. In this projection the table being
   traversed is read-only. No insert or erase is executed here. *)
Definition start_cursor m limit r := seek m limit (AtInstruction 89 r false).
Definition next_cursor m limit r := seek m limit (AtInstruction 163 r false).

Fixpoint scan_cursor m limit (fuel : nat) st : option (list Z) :=
  match st with
  | AtInstruction pc r _ =>
      if pc =? 212 then Some []
      else if pc =? 104 then
        match fuel with
        | O => None
        | S k => match next_cursor m limit r with
                 | Some next => option_map (cons (r 15)) (scan_cursor m limit k next)
                 | None => None
                 end
        end
      else None
  | BeforeCall _ _ _ => None
  end.

Definition scan_table m limit fuel (r : bank) :=
  if r 2 =? 0 then Some []
  else match start_cursor m limit r with
       | Some st => scan_cursor m limit fuel st
       | None => None
       end.

Theorem start_cursor_ready : forall m place up t,
  linked_tree m place up t -> t <> Leaf -> forall (r : bank) limit,
  r 2 = tree_root place t -> (5 * left_height t <= limit)%nat ->
  exists u, start_cursor m limit r = Some (AtInstruction 104 u true) /\
    u 15 = minimum_node place t /\ cursor_keeps (put r 12 (r 4)) u.
Proof.
  intros * T N r limit Root Bound.
  destruct (first_depth _ _ _ _ T N r false Root) as (u & Run & Hit).
  exists u. exact (conj (seek_complete _ _ _ _ _ _ Run eq_refl limit Bound) Hit).
Qed.

Theorem next_cursor_ready : forall m p after limit, follows m p after limit ->
  forall (r : bank), r 15 = p ->
  exists u flag, next_cursor m limit r = Some (AtInstruction (destination_pc after) u flag) /\
    at_successor u after /\ cursor_keeps r u.
Proof. intros * F r P. exact (reaches_seek _ _ _ _ _ _ (F r false P)). Qed.

Theorem scan_end : forall m limit fuel r zf,
  scan_cursor m limit fuel (AtInstruction 212 r zf) = Some [].
Proof. intros m limit [] r zf;reflexivity. Qed.

Theorem scan_head : forall m limit fuel r zf u g pc,
  next_cursor m limit r = Some (AtInstruction pc u g) ->
  scan_cursor m limit (S fuel) (AtInstruction 104 r zf) =
    option_map (cons (r 15)) (scan_cursor m limit fuel (AtInstruction pc u g)).
Proof.
  intros * E. cbn [scan_cursor].
  change (match next_cursor m limit r with
          | Some next => option_map (cons (r 15)) (scan_cursor m limit fuel next)
          | None => None end =
    option_map (cons (r 15)) (scan_cursor m limit fuel (AtInstruction pc u g))).
  now rewrite E.
Qed.

Theorem scan_chain : forall m limit xs, successive m limit xs None ->
  forall (r : bank) zf fuel,
    at_successor r (next_node xs None) ->
    scan_cursor m limit fuel (AtInstruction (destination_pc (next_node xs None)) r zf) =
      if Nat.leb (length xs) fuel then Some xs else None.
Proof.
  intros m limit xs. induction xs as [|p tail IH];intros H r zf fuel Hit.
  - apply scan_end.
  - destruct fuel as [|fuel];[reflexivity|]. destruct H as [F Tail].
    destruct (next_cursor_ready _ _ _ _ F r Hit) as (u & g & Step & Target & Keep).
    change (destination_pc (next_node (p::tail) None)) with 104.
    rewrite (scan_head _ _ _ _ _ _ _ _ Step),(IH Tail u g fuel Target).
    change (r 15 = p) in Hit. rewrite Hit. cbn [length Nat.leb].
    destruct (Nat.leb (length tail) fuel);reflexivity.
Qed.

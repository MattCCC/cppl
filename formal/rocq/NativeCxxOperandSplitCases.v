(* A call that actually consumes a named object can invalidate its
   sibling's read. Moving the read changes both the result and which
   effects survive an exception. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxOperandSplits NativeCxxOperandPositions.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition item := VObj 101%positive [].
Definition before_move := State [(0, Cell 0 item)] 1.
Definition after_move := State [(0, Cell 0 VMoved)] 1.
Definition take_item := Operand Action
  (v <- obtain plain_platform (RMove (at_cell 0)); NativeCxxMachine.ret (RVal v))
  [NativeCxxMachine.ret (RLoc (at_cell 0))].
Definition read_item := Operand Action
  (v <- load (at_cell 0); NativeCxxMachine.ret (RVal v)) [].
Definition throw_item := Operand Action (raise AllocationFailure) [].
Definition return_items (_ : list rv) := NativeCxxMachine.ret (RVal item).
Definition second_first := pick_position 1 left_to_right.

Example invalidated_read : forall d,
  selected left_to_right [take_item; read_item] return_items d before_move = Some Undefined /\
  selected second_first [take_item; read_item] return_items d before_move =
    Some (Returned after_move (RVal item)).
Proof. split; reflexivity. Qed.

Example failure_keeps_prefix : forall d,
  selected left_to_right [take_item; throw_item] return_items d before_move =
    Some (Raised after_move AllocationFailure) /\
  selected second_first [take_item; throw_item] return_items d before_move =
    Some (Raised before_move AllocationFailure).
Proof. split; reflexivity. Qed.

Example reject_unsafe_branch : forall Q X,
  ~ branches 2 [take_item; read_item] return_items Q X before_move.
Proof.
  intros Q X All.
  destruct (selected_branches left_to_right [take_item; read_item] return_items Q X before_move All) as [o [[d H] OK]].
  specialize (H d (le_n d)). rewrite (proj1 (invalidated_read d)) in H. injection H as <-. exact OK.
Qed.

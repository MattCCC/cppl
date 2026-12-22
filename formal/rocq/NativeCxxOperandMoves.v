(* The payload in {std::move( *sum), std::move(term)} in render is a
   separate move source. Masking the whole optional would also hide a
   change to its discriminator. *)
From Stdlib Require Import List String ZArith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeCxxOperands NativeCxxSemantics.
From CppL Require NativeCxxOrder.
Import ListNotations.
Local Open Scope string_scope.

Section MoveSource.
Variables (N : names) (global : string -> option value) (T : tables) (sc : scope).

Let payload := Place 0 (Some 4) [PSome].
Let owner v := (0, Cell 4 (VOpt RAny v)).
Let term v := (1, Cell 0 v).
Let before := [owner (Some (VStr "a")); term (VStr "b")].
Let locals := [("sum", BObj RAny (at_cell 0)); ("term", BObj RAny (at_cell 1))].
Let move e := ECall (EId "std::move" []) [e].
Let init := EList [move (EUn UDeref (EId "sum" [])); move (EId "term" [])].
Let sources := spent (operand_of N global T sc locals init (ret (RVal VUnit))).

Lemma names_payload_and_term : forall d,
  places_named sources d (State before 2) = Some (Returned (State before 2) [payload; at_cell 1]).
Proof. reflexivity. Qed.

Lemma accepts_payload_move :
  let after := State [owner (Some VMoved); term VMoved] 2 in
  steady [payload; at_cell 1] before 0 after = Some (Returned after tt).
Proof. reflexivity. Qed.

Lemma rejects_disengagement :
  steady [payload; at_cell 1] before 0 (State [owner None; term VMoved] 2) = Some Undefined.
Proof. reflexivity. Qed.

Lemma rejects_unlisted_move :
  steady [at_cell 1] before 0 (State [owner (Some VMoved); term VMoved] 2) = Some Undefined.
Proof. reflexivity. Qed.

Lemma rejects_missing_payload : forall d,
  places_named sources d (State [owner None; term (VStr "b")] 2) = Some Undefined.
Proof. reflexivity. Qed.
End MoveSource.

Section IndexedMove.
Variables (N : names) (global : string -> option value) (T : tables) (sc : scope).

Let vec xs := [(0, Cell 3 (VVec RAny xs))].
Let before := vec [VStr "guard"; VStr "a"; VStr "b"].
Let locals := [("xs", BObj RAny (at_cell 0))].
Let slot i := Place 0 (Some 3) [PIdx i].
Let move i := ECall (EId "std::move" []) [EIndex (EId "xs" []) (EInt i SufNone)].
Let sources es := spent (operand_of N global T sc locals (EList es) (ret (RVal VUnit))).

Lemma names_selected_elements : forall d,
  places_named (sources [move 2; move 1]) d (State before 1) =
  Some (Returned (State before 1) [slot 2; slot 1]).
Proof. reflexivity. Qed.

Lemma accepts_element_moves :
  let after := State (vec [VStr "guard"; VMoved; VMoved]) 1 in
  steady [slot 2; slot 1] before 0 after = Some (Returned after tt).
Proof. reflexivity. Qed.

Lemma rejects_other_element :
  steady [slot 2; slot 1] before 0 (State (vec [VMoved; VMoved; VMoved]) 1) = Some Undefined.
Proof. reflexivity. Qed.

Lemma rejects_index_past_end : forall d,
  places_named (sources [move 3]) d (State before 1) = Some Undefined.
Proof. reflexivity. Qed.

Lemma rejects_reallocated_source :
  steady [slot 2; slot 1] before 0
    (State [(0, Cell 4 (VVec RAny [VStr "guard"; VMoved; VMoved]))] 1) = Some Undefined.
Proof. reflexivity. Qed.
End IndexedMove.

(* The evaluation of an expression may write a log. The premise of
   wp_among for the kernel still checks that no such write occurred. *)
Section Effects.
Local Open Scope exec_scope.
Let initial := State [(0, Cell 0 (VBool false))] 1.
Let final := State [(0, Cell 0 (VBool true))] 1.
Let log_write := Operand Action (store false (at_cell 0) (VBool true) ;; ret (RVal VUnit)) [].
Let log_read := Operand Action (x <- load (at_cell 0) ; ret (RVal x)) [].
Let actions := [log_write; log_read].

Lemma ordered_log : forall E d,
  operands E true actions (@ret (list rv)) d initial =
    Some (Returned final [RVal VUnit; RVal (VBool true)]).
Proof.
  intros E d. cbv beta iota zeta delta [operands interfere concerned changing kind spent actions
    log_write log_read among tried free all_spent joined].
  destruct (turn E (next initial)); reflexivity.
Qed.

(* Without a move the read and the write go in the order the platform takes,
   after the counter of the group: the read finds the log written only when
   the write goes first. *)
Lemma trial_does_not_commit : forall E d,
  operands E false [log_read; log_write] (@ret (list rv)) d initial =
    Some (Returned (State (memory final) 2)
      (if (turn E (next initial) mod 2 =? 0)%nat then [RVal (VBool false); RVal VUnit]
       else [RVal (VBool true); RVal VUnit])).
Proof.
  intros E d. unfold operands, among.
  change (interfere [log_read; log_write]) with true. change (free false [log_read; log_write]) with true.
  cbv beta iota. unfold in_any_order. cbn [List.length indexed]. rewrite NativeCxxOrder.ordered_step.
  pose proof (Nat.mod_upper_bound (turn E (next initial)) 2 ltac:(discriminate)) as Bound.
  destruct (turn E (next initial) mod 2) as [|[|n]] eqn:Choice; [| |lia];
    cbn [taken_out]; rewrite NativeCxxOrder.ordered_step, Nat.mod_1_r; reflexivity.
Qed.

Lemma write_is_not_steady : forall d,
  in_turn true actions (@ret (list rv)) d initial = Some Undefined.
Proof. reflexivity. Qed.

Lemma move_keeps_interference_check : forall E d,
  let move := Operand Name (ret (RMove (at_cell 0))) [ret (RLoc (at_cell 0))] in
  operands E true [log_write; move] (@ret (list rv)) d initial = Some Undefined.
Proof.
  intros E d. cbv beta iota zeta delta [operands interfere concerned changing kind spent actions
    log_write log_read among tried free all_spent joined].
  destruct (turn E (next initial)); reflexivity.
Qed.
End Effects.

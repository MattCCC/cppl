(* The payload in {std::move( *sum), std::move(term)} in render is a
   separate move source. Masking the whole optional would also hide a
   change to its discriminator. *)
From Stdlib Require Import List String ZArith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxMachine NativeCxxOperands NativeCxxSemantics.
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

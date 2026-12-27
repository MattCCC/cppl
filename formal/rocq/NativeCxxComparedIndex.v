(* Ordering a map by a class does not give the comparison permission
   to take an addressed key. The first insertion has no comparisons. *)
From Stdlib Require Import List String Arith ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeCxxSemantics.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.

Section Empty.
Variable c : sym.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable call : positive -> list rv -> exec rv.
Variable us : users.

Definition vacant g str :=
  [(1, Cell 0 (VStr str)); (0, Cell g (VMap (Some c) RStr (RInt (KU 64)) []))].

Theorem declined_index : forall E g str n ex d,
  serve E n 0 [Row RStr (RInt (KU 64))] = Some ex ->
  index_any layout E call us (RLoc (at_cell 0)) (RMove (at_cell 1)) d (State (vacant g str) n) =
    Some (Raised (State (vacant g str) (S n)) ex).
Proof.
  intros * Denied. lazy -[serve]. now rewrite Denied.
Qed.

Theorem moved_index : forall g str d,
  let s := State (vacant g str) 2 in
  let rows := [(VStr str,VSize 0)] in
  let t := State [(1,Cell 0 (VStr "")); (0,Cell (S g) (VMap (Some c) RStr (RInt (KU 64)) rows))] 3 in
  index_any layout plain_platform call us (RLoc (at_cell 0)) (RMove (at_cell 1)) d s =
    Some (Returned t (RLoc (Place 0 (Some (S g)) [PRow 0; PField s_second]))).
Proof.
  intros g str d s rows t.
  change (chain (part (Place 0 (Some (S g)) []) (PRow 0))
    (fun q => ret (RLoc (member q s_second))) d t =
    Some (Returned t (RLoc (Place 0 (Some (S g)) [PRow 0; PField s_second])))).
  unfold chain, part. cbn [t memory root lookup current generation version Nat.eqb].
  rewrite Nat.eqb_refl. reflexivity.
Qed.

Theorem stale_index : forall E g str n d,
  index_any layout E call us (RLoc (at_cell 0)) (RMove (Place 1 (Some 1) []))
    d (State (vacant g str) n) = Some Undefined.
Proof. reflexivity. Qed.

Theorem missed_key : forall E less g str n d,
  let s := State (vacant g str) n in
  compared_method layout E less "erase" (at_cell 0) [RMove (at_cell 1)] d s =
    Some (Returned s (RVal (VSize 0))).
Proof.
  intros E less g str n d s.
  change (chain (as_map (Place 0 (Some g) [])) (fun z =>
    if Nat.eqb 0 (List.length (snd z)) then ret (RVal (VSize 0)) else
      chain (map_erase layout natural_order (at_cell 0) (VIter (Place 0 (Some g) []) 0))
        (fun _ => ret (RVal (VSize 1)))) d s = Some (Returned s (RVal (VSize 0)))).
  unfold as_map, chain, load.
  cbn [s vacant fetch memory root lookup current generation version Nat.eqb].
  rewrite Nat.eqb_refl. reflexivity.
Qed.
End Empty.

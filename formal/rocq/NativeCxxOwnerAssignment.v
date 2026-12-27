(* The right side of Box copy assignment constructs a separate owner.
   The store at the destination changes only after construction succeeds. *)
From Stdlib Require Import List Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine.
Import ListNotations.
Local Open Scope exec_scope.

Theorem replace_owner : forall E layout p old new M N n d,
  fetch M p = Some (VUniq old) ->
  assign true M p (VUniq new) = Some N ->
  assign_from E layout p (RVal (VUniq new)) d (State M n) =
    Some (Returned (State N n) (RLoc p)).
Proof.
  intros E layout p old new M N n d Read Written.
  cbv beta iota zeta delta [assign_from obtain owner_temporary chain ret peek memory].
  rewrite Read. cbv beta iota zeta delta [has_type store memory next]. now rewrite Written.
Qed.

Theorem replace_retires_pointee : forall E layout a g old new M n d,
  let s := State ((a, Cell g (VUniq old)) :: M) n in
  let t := State ((a, Cell (S g) (VUniq new)) :: M) n in
  assign_from E layout (at_cell a) (RVal (VUniq new)) d s =
    Some (Returned t (RLoc (at_cell a))) /\
  fetch (memory t) (extend g (at_cell a) POwn) = None.
Proof.
  intros E layout a g old new M n d s t. split.
  - apply (replace_owner _ _ _ old).
    + unfold fetch. cbn [at_cell root lookup]. now rewrite Nat.eqb_refl.
    + unfold assign. cbn [at_cell root lookup]. rewrite Nat.eqb_refl.
      cbn [current at_cell version path path_set update root]. now rewrite Nat.eqb_refl.
  - unfold t, fetch, extend, at_cell, current.
    cbn [root lookup memory version is_dynamic generation]. rewrite Nat.eqb_refl.
    cbn [generation]. now rewrite (proj2 (Nat.eqb_neq g (S g)) (Nat.neq_succ_diag_r g)).
Qed.

Theorem refused_replacement : forall E layout p k v M n ex d,
  serve E n 0 [Object (RInt k)] = Some ex ->
  (x <- make_unique E layout (RInt k) v ; assign_from E layout p (RVal x))
    d (State M n) = Some (Raised (State M (S n)) ex).
Proof.
  intros E layout p k v M n ex d Denied.
  cbv beta iota zeta delta [make_unique chain ret acquire next memory]. now rewrite Denied.
Qed.

(* A source lvalue cannot use the temporary's rule even when copying
   its payload would succeed. *)
Theorem no_owner_copy : forall layout d,
  let owner := VUniq (Some VUnit) in
  let s := State [(1, Cell 0 owner); (0, Cell 0 owner)] 2 in
  assign_from plain_platform layout (at_cell 0) (RLoc (at_cell 1)) d s = Some Undefined.
Proof. reflexivity. Qed.

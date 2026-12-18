(* Separate the entry and release of the one value parameter.
   The closing continuation releases its cell on return and on
   unwinding, just as with_cell does in the interpreter. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection NativeCxxBindingOrders.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition extended (s : state) v :=
  State ((next s, Cell 0 v) :: memory s) (S (next s)).

Definition open_value (v : value) : exec rv :=
  fun _ s => Some (Returned (extended s v) (RLoc (at_cell (next s)))).

Definition close_value {A} a (m : exec A) : exec A := fun d s =>
  match m d s with
  | Some (Returned t x) =>
      match release a t with Some t' => Some (Returned t' x) | None => Some Undefined end
  | Some (Raised t e) =>
      match release a t with Some t' => Some (Raised t' e) | None => Some Undefined end
  | r => r
  end.

Lemma opened_value : forall A v (k : place -> exec A) d s,
  close_value (next s) (k (at_cell (next s))) d (extended s v) = with_cell v k d s.
Proof. reflexivity. Qed.

Definition add_slot v := Operand Action (open_value v) [].

Lemma slot_step : forall s v,
  binding_step s (extended s v) (add_slot v) (RLoc (at_cell (next s)), true).
Proof. intros s v d. reflexivity. Qed.

Lemma extend_slot : forall s v, below (next s) (memory s) -> extends (memory s) (memory (extended s v)).
Proof. intros s v Bound. exact (extends_cons _ _ _ _ _ (extends_refl _) Bound (le_n _)). Qed.

Definition binds t p M :=
  t = RAny \/ exists v, fetch M p = Some v /\
    (has_type t v || match v with VMoved => true | _ => false end) = true.

Lemma binds_later : forall t p M N, binds t p M -> extends M N -> binds t p N.
Proof.
  intros t p M N [->|(v & F & H)] Ext; [now left|].
  right. exists v. exact (conj (fetch_extends _ _ _ _ F Ext) H).
Qed.

Section References.
Variable E : platform.
Variable layout : sym -> option (list (sym * rty * option value)).

Lemma bind_success : forall A t p (k : place -> exec A) d s,
  binds t p (memory s) -> bind_reference E layout t (RLoc p) k d s = k p d s.
Proof.
  intros A t p k d s [->|(v & F & H)]; [reflexivity|].
  destruct t; try reflexivity; cbv beta iota delta [bind_reference chain peek]; now rewrite F, H.
Qed.

Lemma bind_required : forall A t p (k : place -> exec A) d s,
  bind_reference E layout t (RLoc p) k d s <> Some Undefined -> binds t p (memory s).
Proof.
  intros A t p k d s Run. destruct (fetch (memory s) p) as [v|] eqn:Read.
  - destruct (has_type t v || match v with VMoved => true | _ => false end) eqn:Good;
      [right; exists v; auto|].
    destruct t; try solve [now left];
      exfalso; apply Run; cbv beta iota delta [bind_reference chain peek]; now rewrite Read, Good.
  - destruct t; try solve [now left];
      exfalso; apply Run; cbv beta iota delta [bind_reference chain peek]; now rewrite Read.
Qed.

Definition bind_slot t p := Operand Name
  (bind_reference E layout t (RLoc p) (fun q => NativeCxxMachine.ret (RLoc q))) [].

Lemma reference_step : forall t p s v, below (next s) (memory s) ->
  binds t p (memory s) ->
  binding_step s (extended s v) (bind_slot t p) (RLoc p, false).
Proof.
  intros t p s v Bound Valid d w [-> | ->]; cbn [act bind_slot].
  - now rewrite bind_success.
  - rewrite bind_success; [reflexivity|]. eapply binds_later; [exact Valid|now apply extend_slot].
Qed.
End References.

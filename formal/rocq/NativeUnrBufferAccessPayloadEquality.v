(* A defaulted comparison can short-circuit on a negative result. On a
   positive result both values have been compared all the way down. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxSyntax NativeKernelValues
  NativeUnrTarget NativeUnrMachine NativeUnrBufferAccessPayload.
From CppL Require NativeUnrLibrary.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.

Definition together (x y : option value) :=
  match x,y with
  | Some u,Some v => same_value u v = Some true
  | None,None => True
  | _,_ => False end.

Lemma fields_together : forall f xs ys, same_fields xs ys = Some true ->
  together (field_get f xs) (field_get f ys).
Proof.
  intros f xs. induction xs as [|[a x] xs IH]; intros [|[b y] ys] Eq; try discriminate Eq; [exact I|].
  cbn [same_fields] in Eq. destruct (Pos.eqb_spec a b) as [->|]; [|discriminate Eq].
  destruct (same_value x y) as [[]|] eqn:Test; try discriminate Eq.
  cbn [field_get]. destruct (Pos.eqb _ _); [exact Test|exact (IH _ Eq)].
Qed.

Lemma entries_together : forall j xs ys, same_all xs ys = Some true ->
  together (nth_error xs j) (nth_error ys j).
Proof.
  intros j xs. revert j. induction xs as [|x xs IH]; intros j [|y ys] Eq; try discriminate Eq.
  - destruct j; exact I.
  - cbn [same_all] in Eq. destruct (same_value x y) as [[]|] eqn:Test; try discriminate Eq.
    destruct j as [|j]; [exact Test|exact (IH j _ Eq)].
Qed.

Lemma step_together : forall x y st, same_value x y = Some true ->
  together (step_get st x) (step_get st y).
Proof.
  intros x y st Eq. destruct x,y; try discriminate Eq;
    try solve [destruct o; discriminate Eq|destruct st; exact I].
  - change ((if Pos.eqb c c0 then same_fields fields fields0 else None) = Some true) in Eq.
    destruct (Pos.eqb _ _); [|discriminate Eq].
    destruct st; first [exact I|exact (fields_together _ _ _ Eq)].
  - rewrite same_vector in Eq. destruct (Nat.eqb _ _); [|discriminate Eq].
    destruct st; first [exact I|exact (entries_together _ _ _ Eq)].
  - destruct o,o0; try discriminate Eq; destruct st; first [exact I|exact Eq].
  - cbn [same_value] in Eq. destruct (Nat.eqb_spec i i0) as [->|]; [|discriminate Eq].
    destruct st; try exact I. cbn [step_get]. destruct (Nat.eqb _ _); first [exact I|exact Eq].
  - destruct o,o0; try discriminate Eq. destruct st; first [exact I|exact Eq].
Qed.

Theorem compared_payload : forall x y, same_value x y = Some true -> payload x /\ payload y.
Proof.
  assert (Paths : forall route x y, same_value x y = Some true ->
    together (path_get route x) (path_get route y)).
  { induction route as [|st route IH]; intros x y Same; [exact Same|].
    pose proof (step_together _ _ st Same) as Step. cbn [path_get].
    destruct (step_get st x), (step_get st y); first [contradiction|exact I|now apply IH]. }
  intros x y Eq. split; intros route w Seen; specialize (Paths route x y Eq); rewrite Seen in Paths.
  - destruct (path_get route y) as [u|]; [|contradiction].
    destruct w; try reflexivity; discriminate Paths.
  - destruct (path_get route x) as [u|]; [|contradiction].
    destruct w; try reflexivity; destruct u; first [discriminate Paths|destruct o; discriminate Paths].
Qed.

(* Integer and address comparisons may bypass same_value. Such operands
   are leaves. An optional on the left can compare its contained value
   against a plain value on the right. *)
Definition declines (m : L.prog bool) := m = L.done false \/ m = L.fault Library.

Lemma tested_value : forall x y,
  payload y \/ declines (L.given Library (same_value x y)).
Proof.
  intros *; destruct (same_value x y) as [[]|] eqn:Eq;
    [exact (or_introl (proj2 (compared_payload _ _ Eq)))|right; now left|right; now right].
Qed.

Lemma equality_right : forall x y, payload y \/ declines (L.equality x y).
Proof.
  intros x y. destruct x; try solve [exact (tested_value _ _)].
  all: destruct y; try solve [exact (tested_value _ _)|
    left; intros [|st tail] w Get; [now injection Get as <-|destruct st; discriminate Get]].
  all: try solve [destruct o as [u|]; [exact (tested_value u _)|right; now left]].
  destruct o as [u|], o0 as [v|]; try solve [right; now left].
  - destruct (tested_value u v) as [Tree|No]; [left|now right].
    intros [|st tail] w Get; [now injection Get as <-|].
    destruct st; try discriminate Get. exact (Tree tail w Get).
  - left. intros [|st tail] w Get; [now injection Get as <-|destruct st; discriminate Get].
Qed.

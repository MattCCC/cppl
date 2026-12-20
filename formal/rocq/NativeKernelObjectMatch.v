(* Check object identity at the representation boundary. The source
   operator == is partial and ignores some type annotations, so it
   cannot certify the shape of the argument supplied to the checker. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxLogic.
Import ListNotations.
Local Open Scope nat_scope.

Definition kind_dec (a b : ikind) : {a=b}+{a<>b}.
Proof. decide equality; apply Z.eq_dec. Defined.

Definition step_dec (a b : step) : {a=b}+{a<>b}.
Proof. decide equality; first [apply Nat.eq_dec|apply Pos.eq_dec]. Defined.

Definition place_dec (a b : place) : {a=b}+{a<>b}.
Proof.
  decide equality; [apply list_eq_dec, step_dec|decide equality; apply Nat.eq_dec|apply Nat.eq_dec].
Defined.

Definition order_dec (a b : option sym) : {a=b}+{a<>b}.
Proof. decide equality; apply Pos.eq_dec. Defined.

Fixpoint type_dec (a b : rty) {struct a} : {a=b}+{a<>b}.
Proof.
  decide equality; first [apply kind_dec | apply order_dec | apply Pos.eq_dec |
    apply list_eq_dec, type_dec].
Defined.

Fixpoint object_dec (a b : value) {struct a} : {a=b}+{a<>b}.
Proof.
  decide equality; first [apply kind_dec | apply type_dec | apply order_dec |
    apply place_dec | apply string_dec | apply Z.eq_dec | apply Pos.eq_dec | apply Nat.eq_dec |
    apply list_eq_dec, object_dec |
    apply list_eq_dec; decide equality; first [apply object_dec | apply Pos.eq_dec] |
    decide equality; first [apply object_dec | apply place_dec | apply Nat.eq_dec]].
Defined.

Definition object_matches a b := if object_dec a b then true else false.

Lemma exact_object : forall a b, object_matches a b = true <-> a = b.
Proof.
  intros a b. unfold object_matches. destruct (object_dec a b); split; congruence.
Qed.

Definition argument_value (M : heap) r :=
  match r with RVal v => Some v | RLoc p | RMove p => fetch M p end.

Definition matches_argument M r w :=
  match argument_value M r with None => false | Some v => object_matches v w end.

Lemma exact_argument : forall M r w,
  matches_argument M r w = true <-> argument_value M r = Some w.
Proof.
  intros. unfold matches_argument. destruct (argument_value M r); [rewrite exact_object|]; split; congruence.
Qed.

Theorem unique_match : forall M r v w,
  matches_argument M r v = true -> matches_argument M r w = true -> v = w.
Proof. intros. apply exact_argument in H,H0. congruence. Qed.

Example empty_vector_type : object_matches (VVec RAny []) (VVec RUnit []) = false.
Proof. reflexivity. Qed.

Example moved_storage : forall M p v,
  matches_argument M (RMove p) v = matches_argument M (RLoc p) v.
Proof. reflexivity. Qed.

Example wrong_field : forall c f g x, f <> g ->
  object_matches (VObj c [(f,x)]) (VObj c [(g,x)]) = false.
Proof.
  intros. destruct (object_matches _ _) eqn:Test; [apply exact_object in Test; congruence|reflexivity].
Qed.

Example stale_path : forall M p w, fetch M p = None ->
  matches_argument M (RLoc p) w = false /\ matches_argument M (RMove p) w = false.
Proof. intros. unfold matches_argument. cbn [argument_value]. now rewrite H. Qed.

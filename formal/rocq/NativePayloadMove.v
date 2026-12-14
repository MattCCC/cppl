(* A native move constructor is NOT a mathematical identity operation.
   C++L's vector proofs use that meaning-preservation only for payload types
   whose host move contract establishes it. An arbitrary noexcept move alone
   does not establish semantic preservation or absence of external effects.

   The observation-preservation condition is an explicit theorem hypothesis,
   not a trusted global axiom. Compilation of the actual C++ constructor and
   the ABI remain outside this abstract lemma. *)
From Stdlib Require Import List.
From CppL Require Import NativeExecution.
Import ListNotations.

Fixpoint moved_sources {Raw} (move : Raw -> Raw * Raw) (xs : list Raw) : list Raw :=
  match xs with
  | [] => []
  | x :: rest => fst (move x) :: moved_sources move rest
  end.
Fixpoint moved_destinations {Raw} (move : Raw -> Raw * Raw) (xs : list Raw) : list Raw :=
  match xs with
  | [] => []
  | x :: rest => snd (move x) :: moved_destinations move rest
  end.
Definition relocated_payloads {Raw} (move : Raw -> Raw * Raw) (xs : list Raw) :=
  (moved_sources move xs, moved_destinations move xs).

Theorem moved_destinations_length : forall Raw (move : Raw -> Raw * Raw) xs,
  length (moved_destinations move xs) = length xs.
Proof. intros Raw move xs. induction xs; simpl; congruence. Qed.
Theorem moved_sources_length : forall Raw (move : Raw -> Raw * Raw) xs,
  length (moved_sources move xs) = length xs.
Proof. intros Raw move xs. induction xs; simpl; congruence. Qed.

Theorem moved_destinations_observe : forall Raw Semantic
    (observe : Raw -> Semantic) (move : Raw -> Raw * Raw) xs,
  (forall x, observe (snd (move x)) = observe x) ->
  map observe (moved_destinations move xs) = map observe xs.
Proof.
  intros Raw Semantic observe move xs H.
  induction xs as [|x xs IH]; simpl; [reflexivity|].
  now rewrite (H x), IH.
Qed.

(* The destination tail must be constructed before source relocation, so
   even self-aliasing const-reference append retains the original semantic
   value rather than a moved-from intermediate. *)
Definition copy_then_relocate {Raw} (move : Raw -> Raw * Raw) (xs : list Raw)
    (copy : Raw) : list Raw := moved_destinations move xs ++ [copy].
Theorem copy_then_relocate_observe : forall Raw Semantic
    (observe : Raw -> Semantic) (move : Raw -> Raw * Raw) xs copied,
  (forall x, observe (snd (move x)) = observe x) ->
  map observe (copy_then_relocate move xs copied) =
    map observe xs ++ [observe copied].
Proof.
  intros Raw Semantic observe move xs copied H.
  unfold copy_then_relocate. rewrite map_app, moved_destinations_observe by exact H.
  reflexivity.
Qed.

(* Failure may occur before relocation (allocation or new-tail copying).
   The transaction has no proof obligation on a partially moved buffer:
   moving is admitted only after construction has succeeded. *)
Definition construct_then_move {Raw} (move : Raw -> Raw * Raw) (xs : list Raw)
    (copy : Raw) (construction : option exception_kind)
    : outcome (list Raw) (list Raw) :=
  match construction with
  | Some ex => Raised xs ex
  | None => Returned (moved_sources move xs)
                     (copy_then_relocate move xs copy)
  end.
Theorem construct_failure_preserves_sources : forall Raw (move : Raw -> Raw * Raw)
    xs copy ex,
  construct_then_move move xs copy (Some ex) = Raised xs ex.
Proof. reflexivity. Qed.
Theorem construct_success_observe : forall Raw Semantic
    (observe : Raw -> Semantic) (move : Raw -> Raw * Raw) xs copied
    moved fresh,
  (forall x, observe (snd (move x)) = observe x) ->
  construct_then_move move xs copied None = Returned moved fresh ->
  map observe fresh = map observe xs ++ [observe copied] /\
  length moved = length xs.
Proof.
  intros Raw Semantic observe move xs copied moved fresh H E.
  unfold construct_then_move in E. inversion E; subst.
  split.
  - now apply copy_then_relocate_observe.
  - now apply moved_sources_length.
Qed.

(* A countermodel prevents silently replacing the hypothesis with the
   weaker C++ property 'nothrow move': this total and nonthrowing move loses
   the original semantic value. The checked model must refuse such an
   instance unless its declared observation semantics allows it. *)
Definition lossy_move (x : nat) : nat * nat := (0, 0).
Example lossy_move_is_not_identity :
  map (fun x : nat => x) (moved_destinations lossy_move [1]) <> [1].
Proof. cbn. discriminate. Qed.

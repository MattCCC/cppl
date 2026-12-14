(* A zipper gives the exact parent path of a live node. Descending the left
   links and climbing parent links are separate operations, as in the native
   first/successor methods. This proves their traversal on represented trees;
   realizing the zipper by actual pointer fields remains a host obligation. *)
From Stdlib Require Import List Arith Lia.
From CppL Require Import NativeOrderedTable.
Import ListNotations.
Local Open Scope nat_scope.

Inductive parent_edge (A : Type) :=
| FromLeft (row : A) (right : ordered_tree A)
| FromRight (left : ordered_tree A) (row : A).
Arguments FromLeft {A} _ _.
Arguments FromRight {A} _ _.
Record table_cursor (A : Type) := Cursor {
  cursor_focus : ordered_tree A;
  cursor_path : list (parent_edge A)
}.
Arguments Cursor {A} _ _.
Arguments cursor_focus {A} _.
Arguments cursor_path {A} _.
Fixpoint plug_path {A} (t : ordered_tree A) (path : list (parent_edge A)) : ordered_tree A :=
  match path with
  | [] => t
  | FromLeft x r :: p => plug_path (OTNode t x r) p
  | FromRight l x :: p => plug_path (OTNode l x t) p
  end.
Definition cursor_root {A} (c : table_cursor A) := plug_path (cursor_focus c) (cursor_path c).
Fixpoint ancestor_suffix {A} (path : list (parent_edge A)) : list A :=
  match path with
  | [] => []
  | FromLeft x r :: p => x :: tree_rows r ++ ancestor_suffix p
  | FromRight _ _ :: p => ancestor_suffix p
  end.
Definition cursor_suffix {A} (c : option (table_cursor A)) : list A :=
  match c with
  | Some (Cursor (OTNode _ x r) p) => x :: tree_rows r ++ ancestor_suffix p
  | _ => [] end.
Definition cursor_valid {A} (c : option (table_cursor A)) : Prop :=
  match c with None => True | Some cur => cursor_focus cur <> OTEmpty end.

Fixpoint cursor_first {A} (t : ordered_tree A) (path : list (parent_edge A)) : option (table_cursor A) :=
  match t with
  | OTEmpty => None
  | OTNode OTEmpty x r => Some (Cursor (OTNode OTEmpty x r) path)
  | OTNode l x r => cursor_first l (FromLeft x r :: path)
  end.
Fixpoint cursor_climb {A} (t : ordered_tree A) (path : list (parent_edge A)) : option (table_cursor A) :=
  match path with
  | [] => None
  | FromLeft x r :: p => Some (Cursor (OTNode t x r) p)
  | FromRight l x :: p => cursor_climb (OTNode l x t) p
  end.
Definition cursor_successor {A} (c : option (table_cursor A)) : option (table_cursor A) :=
  match c with
  | Some (Cursor (OTNode l x OTEmpty) p) => cursor_climb (OTNode l x OTEmpty) p
  | Some (Cursor (OTNode l x r) p) => cursor_first r (FromRight l x :: p)
  | _ => None end.

Lemma cursor_first_suffix : forall A (t : ordered_tree A) path,
  t <> OTEmpty -> cursor_suffix (cursor_first t path) = tree_rows t ++ ancestor_suffix path.
Proof.
  intros A t. induction t as [|l IH x r _]; intros path Nonempty; [contradiction|].
  destruct l as [|ll a lr].
  - reflexivity.
  - change (cursor_suffix (cursor_first (OTNode ll a lr) (FromLeft x r :: path)) =
      (tree_rows (OTNode ll a lr) ++ x :: tree_rows r) ++ ancestor_suffix path).
    rewrite IH by discriminate. cbn [ancestor_suffix]. now rewrite <- app_assoc.
Qed.
Lemma cursor_first_root : forall A (t : ordered_tree A) path c,
  cursor_first t path = Some c -> cursor_root c = plug_path t path /\ cursor_focus c <> OTEmpty.
Proof.
  intros A t. induction t as [|l IH x r _]; intros path c E; [discriminate|].
  destruct l as [|ll a lr].
  - cbn [cursor_first] in E. inversion E; subst c. split; [reflexivity|discriminate].
  - change (cursor_first (OTNode ll a lr) (FromLeft x r :: path) = Some c) in E.
    exact (IH _ _ E).
Qed.
Lemma cursor_climb_suffix : forall A (path : list (parent_edge A)) t,
  cursor_suffix (cursor_climb t path) = ancestor_suffix path.
Proof.
  intros A path. induction path as [|[x r|l x] path IH]; intros t;
    cbn [cursor_climb cursor_suffix ancestor_suffix]; auto.
Qed.
Lemma cursor_climb_root : forall A (path : list (parent_edge A)) t c,
  cursor_climb t path = Some c -> cursor_root c = plug_path t path /\ cursor_focus c <> OTEmpty.
Proof.
  intros A path. induction path as [|[x r|l x] path IH]; intros t c E; [discriminate| |].
  - cbn [cursor_climb] in E. inversion E; subst c. split; [reflexivity|discriminate].
  - cbn [cursor_climb] in E. exact (IH _ _ E).
Qed.
Theorem cursor_begin_exact : forall A (t : ordered_tree A),
  cursor_suffix (cursor_first t []) = tree_rows t.
Proof. intros A [|l x r]; [reflexivity|]. rewrite cursor_first_suffix by discriminate. simpl. apply app_nil_r. Qed.
Theorem cursor_successor_exact : forall A (c : option (table_cursor A)),
  cursor_suffix (cursor_successor c) = tl (cursor_suffix c).
Proof.
  intros A [[t p]|]; [|reflexivity]. destruct t as [|l x [|rl y rr]]; [reflexivity| |].
  - change (cursor_suffix (cursor_climb (OTNode l x OTEmpty) p) = ancestor_suffix p).
    apply cursor_climb_suffix.
  - change (cursor_suffix (cursor_first (OTNode rl y rr) (FromRight l x :: p)) =
      tree_rows (OTNode rl y rr) ++ ancestor_suffix p).
    rewrite cursor_first_suffix by discriminate. reflexivity.
Qed.
Theorem cursor_successor_root : forall A (c d : table_cursor A),
  cursor_successor (Some c) = Some d -> cursor_root d = cursor_root c /\ cursor_focus d <> OTEmpty.
Proof.
  intros A [t p] d E. destruct t as [|l x [|rl y rr]]; [discriminate| |].
  - change (cursor_climb (OTNode l x OTEmpty) p = Some d) in E.
    exact (cursor_climb_root _ _ _ _ E).
  - change (cursor_first (OTNode rl y rr) (FromRight l x :: p) = Some d) in E.
    exact (cursor_first_root _ _ _ _ E).
Qed.
Lemma cursor_first_valid : forall A (t : ordered_tree A) p, cursor_valid (cursor_first t p).
Proof. intros A t p. destruct (cursor_first t p) as [c|] eqn:E; [exact (proj2 (cursor_first_root _ _ _ _ E))|exact I]. Qed.
Lemma cursor_successor_valid : forall A (c : option (table_cursor A)), cursor_valid (cursor_successor c).
Proof.
  intros A [c|]; [|exact I]. destruct (cursor_successor (Some c)) as [d|] eqn:E;
    [exact (proj2 (cursor_successor_root _ _ _ E))|exact I].
Qed.
Definition cursor_read {A} (c : option (table_cursor A)) : option A :=
  match c with Some (Cursor (OTNode _ x _) _) => Some x | _ => None end.
Lemma cursor_read_exact : forall A (c : option (table_cursor A)), cursor_read c = hd_error (cursor_suffix c).
Proof. intros A [[t p]|]; [destruct t|]; reflexivity. Qed.
Fixpoint cursor_run {A} (fuel : nat) (c : option (table_cursor A)) : list A :=
  match fuel with
  | 0 => []
  | S k => match cursor_read c with Some x => x :: cursor_run k (cursor_successor c) | None => [] end
  end.
Theorem cursor_run_exact : forall A n (c : option (table_cursor A)),
  cursor_run n c = firstn n (cursor_suffix c).
Proof.
  intros A n. induction n as [|n IH]; intros c; [reflexivity|].
  cbn [cursor_run]. rewrite cursor_read_exact. destruct (cursor_suffix c) as [|x xs] eqn:S; [reflexivity|].
  rewrite IH, cursor_successor_exact, S. reflexivity.
Qed.
Theorem cursor_walk_all : forall A (t : ordered_tree A),
  cursor_run (length (tree_rows t)) (cursor_first t []) = tree_rows t.
Proof. intros. rewrite cursor_run_exact, cursor_begin_exact. apply firstn_all. Qed.
Theorem cursor_end_exact : forall A (c : option (table_cursor A)),
  cursor_valid c -> cursor_suffix c = [] -> c = None.
Proof. intros A [[t p]|] V E; [|reflexivity]. destruct t; [contradiction|discriminate]. Qed.

Definition cursor_fixture := OTNode (OTNode OTEmpty 1 (OTNode OTEmpty 2 OTEmpty)) 3 (OTNode OTEmpty 4 OTEmpty).
Example cursor_fixture_walk : cursor_run 7 (cursor_first cursor_fixture []) = [1;2;3;4].
Proof. reflexivity. Qed.

From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations
  NativeCxxArgumentOrder NativeCxxOperandSelection NativeCxxReadOrder.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


(* A chain records the next action and the conversions still to do for
   this parameter. Each later action sees its own predecessor's result. *)
Record task := Task {
  current : operand;
  later : list (rv -> operand)
}.

Definition weight a := S (length (later a)).
Fixpoint total (xs : list task) : nat :=
  match xs with [] => 0 | a::rest => weight a + total rest end.

Definition resume (next : rv -> operand) rest r := Task (next r) rest.
Definition replace_at (ls : list task) a rs := ls ++ a::rs.
Definition finish_at (ls rs : list task) := ls ++ rs.

Lemma task_total_app : forall xs ys, total (xs ++ ys) = total xs + total ys.
Proof. induction xs;intros;cbn [total app];[reflexivity|rewrite IHxs;lia]. Qed.

Theorem task_count : forall xs, length xs <= total xs.
Proof.
  induction xs as [|[u fs] xs IH];[reflexivity|]. cbn [total length]. unfold weight. lia.
Qed.

Theorem task_complete : forall xs, total xs = 0 <-> xs = [].
Proof.
  intros [|[u fs] xs];[split;reflexivity|]. cbn [total]. unfold weight. split;discriminate.
Qed.

Theorem task_finish : forall ls u rs,
  total (ls ++ Task u []::rs) = S (total (finish_at ls rs)).
Proof.
  intros. unfold finish_at. rewrite !task_total_app. cbn [total]. unfold weight. cbn [length later]. lia.
Qed.

Theorem task_advance : forall ls u next rest rs r,
  total (ls ++ Task u (next::rest)::rs) = S (total (replace_at ls (resume next rest r) rs)).
Proof.
  intros. unfold replace_at,resume. rewrite !task_total_app. cbn [total]. unfold weight.
  cbn [length later]. lia.
Qed.

Definition task_position (index : nat) (xs : list task) :=
  Nat.min index (length xs - 1).

Definition focus_task index (x : task) xs :=
  let pos := task_position index (x::xs) in
  (firstn pos (x::xs),nth pos (x::xs) x,skipn (S pos) (x::xs)).

Lemma split_nth : forall (xs : list task) i x, i < length xs ->
  xs = firstn i xs ++ nth i xs x :: skipn (S i) xs.
Proof.
  induction xs as [|y ys IH];intros i x Le;[cbn in Le;lia|].
  destruct i;[reflexivity|]. cbn [firstn nth skipn app]. f_equal.
  apply IH. cbn [length] in Le. lia.
Qed.

Lemma task_position_bound : forall i x xs,
  task_position i (x::xs) <= length xs.
Proof. intros. unfold task_position. rewrite Nat.sub_1_r. apply Nat.le_min_r. Qed.

Theorem task_split : forall i x xs ls a rs, focus_task i x xs = (ls,a,rs) ->
  x::xs = ls ++ a::rs /\ length ls = task_position i (x::xs).
Proof.
  intros * Pick. unfold focus_task in Pick. injection Pick as <- <- <-.
  pose proof (task_position_bound i x xs) as Bound.
  split.
  - exact (split_nth (x::xs) (task_position i (x::xs)) x (le_n_S _ _ Bound)).
  - rewrite length_firstn. apply Nat.min_l. cbn [length]. lia.
Qed.

Theorem task_select : forall ls a rs x xs, x::xs = ls ++ a::rs ->
  focus_task (length ls) x xs = (ls,a,rs).
Proof.
  intros * Eq. unfold focus_task.
  assert (Pos : task_position (length ls) (x::xs) = length ls).
  { unfold task_position. rewrite Eq,length_app. apply Nat.min_l. cbn [length]. lia. }
  rewrite Pos,Eq. clear Eq Pos xs. induction ls as [|y ys IH];[reflexivity|].
  cbn [length firstn nth skipn app] in *. injection IH as L Mid R.
  now rewrite L,Mid,R.
Qed.

Theorem focus_permutation : forall i x xs ls a rs,
  focus_task i x xs = (ls,a,rs) -> Permutation (x::xs) (a::finish_at ls rs).
Proof.
  intros * Pick. rewrite (proj1 (task_split _ _ _ _ _ _ Pick)). symmetry. apply Permutation_middle.
Qed.

Theorem replace_permutation : forall ls b rs,
  Permutation (replace_at ls b rs) (b::finish_at ls rs).
Proof. intros. symmetry. apply Permutation_middle. Qed.

Theorem focus_count : forall i x xs ls a rs,
  focus_task i x xs = (ls,a,rs) -> length (finish_at ls rs) = length xs.
Proof.
  intros * Pick. pose proof (Permutation_length (focus_permutation _ _ _ _ _ _ Pick)) as Size.
  cbn [length] in Size. lia.
Qed.

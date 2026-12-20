(* A surviving cell needs one structural write for each generation
   advance. A change of contents alone costs one ordinary write. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxFrames NativeCxxOperands NativeKernelCallerLifetime NativeKernelCallerHistory.
From CppL Require Import NativeKernelCallerInstruction NativeKernelCallerReplay.
From CppL Require Import NativeKernelCallerStackEffect NativeKernelCallerGenerations.
Import ListNotations.
Local Open Scope nat_scope.

Definition set_root a b v := ChangeObject b (at_cell a) v.

Definition rewrite_root a c d :=
  match generation d - generation c with
  | 0 => if value_same (contents c) (contents d) then [] else [set_root a false (contents d)]
  | S k => List.repeat (set_root a true (contents d)) (S k)
  end.

Lemma lookup_inside_stack : forall (front : heap) a c tail, ~ In a (map fst front) ->
  lookup a (front ++ (a,c)::tail) = Some c.
Proof.
  induction front as [|[b d] rest IH];intros a c tail Fresh.
  - cbn [app lookup]. now rewrite Nat.eqb_refl.
  - cbn [app lookup]. cbn [map fst In] in Fresh.
    assert (Ne : (a =? b) = false) by (apply Nat.eqb_neq;intuition congruence).
    rewrite Ne. apply IH. tauto.
Qed.

Lemma update_inside_stack : forall (front : heap) a c tail d, ~ In a (map fst front) ->
  update a d (front ++ (a,c)::tail) = front ++ (a,d)::tail.
Proof.
  induction front as [|[b u] rest IH];intros a c tail d Fresh.
  - cbn [app update]. now rewrite Nat.eqb_refl.
  - cbn [app update]. cbn [map fst In] in Fresh.
    assert (Ne : (a =? b) = false) by (apply Nat.eqb_neq;intuition congruence).
    rewrite Ne. f_equal. apply IH. tauto.
Qed.

Theorem set_root_step : forall front a c tail n b v, ~ In a (map fst front) ->
  caller_step (State (front ++ (a,c)::tail) n) (set_root a b v) =
    Some (State (front ++ (a,Cell (if b then S (generation c) else generation c) v)::tail) n).
Proof.
  intros * Fresh. unfold set_root,caller_step,assign,at_cell.
  cbn [memory next root]. rewrite (lookup_inside_stack _ _ _ _ Fresh).
  cbn [current version path path_set]. rewrite (update_inside_stack _ _ _ _ _ Fresh). reflexivity.
Qed.

Theorem advance_root : forall k front a c tail n v, ~ In a (map fst front) ->
  replay_caller (State (front ++ (a,c)::tail) n) (List.repeat (set_root a true v) (S k)) =
    Some (State (front ++ (a,Cell (generation c + S k) v)::tail) n).
Proof.
  induction k as [|k IH];intros * Fresh.
  - cbn [List.repeat replay_caller]. rewrite (set_root_step _ _ _ _ _ _ _ Fresh).
    now replace (generation c + 1) with (S (generation c)) by lia.
  - change (replay_caller (State (front ++ (a,c)::tail) n)
      (set_root a true v :: List.repeat (set_root a true v) (S k)) =
      Some (State (front ++ (a,Cell (generation c + S (S k)) v)::tail) n)).
    cbn [replay_caller].
    rewrite (set_root_step _ _ _ _ _ _ _ Fresh),(IH _ _ _ _ _ _ Fresh).
    cbn [generation]. now replace (S (generation c) + S k) with (generation c + S (S k)) by lia.
Qed.

Theorem rewrite_root_correct : forall front a c d tail n, ~ In a (map fst front) ->
  generation c <= generation d ->
  replay_caller (State (front ++ (a,c)::tail) n) (rewrite_root a c d) =
    Some (State (front ++ (a,d)::tail) n).
Proof.
  intros front a [g v] [h w] tail n Fresh Le. unfold rewrite_root. cbn [generation contents] in *.
  destruct (h-g) as [|k] eqn:Diff.
  - assert (Eq : h = g) by lia. subst h. destruct (value_same v w) eqn:Same.
    + apply value_same_iff in Same. now subst w.
    + apply replay_caller_one. exact (set_root_step _ _ _ _ _ _ _ Fresh).
  - rewrite (advance_root _ _ _ _ _ _ _ Fresh). cbn [generation].
    now replace (g + S k) with h by lia.
Qed.

Theorem rewrite_root_empty : forall a c d, generation c <= generation d ->
  (rewrite_root a c d = [] <-> c = d).
Proof.
  intros a [g v] [h w] Le. unfold rewrite_root. cbn [generation contents] in *.
  destruct (h-g) as [|k] eqn:Diff.
  - assert (Eq : h = g) by lia. subst h. destruct (value_same v w) eqn:Same.
    + apply value_same_iff in Same. subst w. split; reflexivity.
    + split;[discriminate|intro Eq]. injection Eq as ->.
      rewrite (proj2 (value_same_iff w w) eq_refl) in Same. discriminate.
  - split;[discriminate|]. intro Eq. injection Eq as E _. lia.
Qed.

Theorem rewrite_root_cost : forall a c d,
  length (rewrite_root a c d) <= S (generation d - generation c).
Proof.
  intros. unfold rewrite_root. destruct (generation d - generation c) as [|k].
  - destruct (value_same (contents c) (contents d));cbn [length];lia.
  - rewrite List.repeat_length. lia.
Qed.

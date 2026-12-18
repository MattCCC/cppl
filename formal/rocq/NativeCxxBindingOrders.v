(* A parameter pack with one fresh cell. A reference can be bound
   before or after creating that cell, at either store, to exactly
   the same place. Keep the syntactic positions of all bindings. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition step_count (xs : list (rv * bool)) :=
  length (filter snd xs).

Definition binding_step (before after : state) u (x : rv * bool) :=
  if snd x then forall d, act u d before = Some (Returned after (fst x))
  else forall d s, (s = before \/ s = after) -> act u d s = Some (Returned s (fst x)).

Lemma split_steps : forall before after left u right xs,
  Forall2 (binding_step before after) (left ++ u :: right) xs ->
  exists x ys, binding_step before after u x /\
    Forall2 (binding_step before after) (left ++ right) ys /\
    step_count xs = (if snd x then 1 else 0) + step_count ys /\
    map fst xs = put_result (length left) (fst x) (map fst ys).
Proof.
  intros before after left. induction left as [|v left IH]; intros u right xs H.
  - inversion H; subst. do 2 eexists. split; [eassumption|]. split; [eassumption|]. split; [|reflexivity].
    unfold step_count. cbn [filter]. destruct (snd _); reflexivity.
  - inversion H as [|? y ? ys Head Tail]; subst.
    destruct (IH u right ys Tail) as (x & zs & One & Rest & Ticks & Values).
    exists x, (y :: zs). split; [exact One|]. split; [now constructor|]. split.
    + unfold step_count in *. cbn [filter]. destruct (snd y); cbn [length]; lia.
    + cbn [map length put_result firstn skipn app]. now rewrite Values.
Qed.

Definition binding_state before after (n : nat) : state :=
  match n with 0 => before | S _ => after end.

Theorem run_bindings : forall A us order run, arranged A us order run ->
  forall before after xs, Forall2 (binding_step before after) us xs ->
  forall n (k : list rv -> exec A) d, n + step_count xs <= 1 ->
    run k d (binding_state before after n) =
    k (map fst xs) d (binding_state before after (n + step_count xs)).
Proof.
  intros A us order run Plan. induction Plan as [|left u right rest run P IH];
    intros before after xs Steps n k d Limit.
  - inversion Steps; subst. unfold step_count. cbn. now rewrite Nat.add_0_r.
  - destruct (split_steps _ _ _ _ _ _ Steps) as (x & ys & One & Tail & Count & Values).
    rewrite Count in Limit |- *. rewrite Values. unfold chain at 1.
    unfold binding_step in One. destruct (snd x).
    + assert (n = 0) by lia. subst n. cbn [binding_state]. rewrite One.
      exact (IH _ _ _ Tail 1 (fun rs => k (put_result (length left) (fst x) rs)) d ltac:(lia)).
    + rewrite One by (destruct n; [left|right]; reflexivity).
      exact (IH _ _ _ Tail n (fun rs => k (put_result (length left) (fst x) rs)) d ltac:(lia)).
Qed.

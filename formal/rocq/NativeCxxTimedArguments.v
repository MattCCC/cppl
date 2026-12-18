(* An operand with fixed cost returns a fixed value at every later
   counter. A permutation must account for each cost exactly once,
   while placing values at their original syntactic positions. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition timed_operand M n u (x : rv * nat) :=
  forall m, n <= m -> ends (act u) (State M m) (Returned (State M (m + snd x)) (fst x)).

Fixpoint total_ticks (xs : list (rv * nat)) :=
  match xs with [] => 0 | x :: tail => snd x + total_ticks tail end.

Lemma select_timed : forall M n left u right xs,
  Forall2 (timed_operand M n) (left ++ u :: right) xs ->
  exists x ys, timed_operand M n u x /\
    Forall2 (timed_operand M n) (left ++ right) ys /\
    total_ticks xs = snd x + total_ticks ys /\
    map fst xs = put_result (length left) (fst x) (map fst ys).
Proof.
  intros M n left. induction left as [|v left IH]; intros u right xs H.
  - inversion H; subst. do 2 eexists. split; [eassumption|]. split; [eassumption|]. now split.
  - inversion H as [|? y ? ys Head Tail]; subst.
    destruct (IH u right ys Tail) as (x & zs & One & Rest & Ticks & Values).
    exists x, (y :: zs). split; [exact One|]. split; [now constructor|]. split.
    + cbn [total_ticks]. lia.
    + cbn [map length put_result firstn skipn app]. now rewrite Values.
Qed.

Section Timed.
Variable A : Type.

Theorem timed_evaluation : forall us order run, arranged A us order run ->
  forall M n xs, Forall2 (timed_operand M n) us xs ->
  forall m (k : list rv -> exec A), n <= m ->
    exists d0, forall d, d0 <= d ->
      run k d (State M m) = k (map fst xs) d (State M (m + total_ticks xs)).
Proof.
  intros us order run Plan. induction Plan as [|left u right rest run P IH];
    intros M n xs Timed m k Le.
  - inversion Timed; subst. exists 0. intros. cbn [total_ticks]. now rewrite Nat.add_0_r.
  - destruct (select_timed _ _ _ _ _ _ Timed) as (x & ys & One & Tail & Ticks & Values).
    destruct (One m Le) as [d1 Act].
    destruct (IH _ _ _ Tail (m + snd x) (fun rs => k (put_result (length left) (fst x) rs))
      ltac:(lia)) as [d2 Later].
    exists (Nat.max d1 d2). intros d Size. unfold chain.
    rewrite Act by lia. rewrite Later by lia. now rewrite Ticks, Values, Nat.add_assoc.
Qed.

Theorem timed_reorder : forall M n us xs, Forall2 (timed_operand M n) us xs ->
  forall k o, ends (in_turn (A := A) false us k) (State M n) o ->
  forall order run, arranged A us order run -> ends (run k) (State M n) o.
Proof.
  intros M n us xs Timed k o [d1 Original] order run Plan.
  destruct (timed_evaluation _ _ _ (source_order A us) M n xs Timed n k (le_n n)) as [d2 Source].
  destruct (timed_evaluation _ _ _ Plan M n xs Timed n k (le_n n)) as [d3 Ordered].
  exists (d1 + d2 + d3). intros d Size. rewrite Ordered, <- Source by lia. apply Original. lia.
Qed.
End Timed.

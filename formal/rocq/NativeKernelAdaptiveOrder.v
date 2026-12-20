From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations
  NativeCxxArgumentOrder NativeCxxOperandSelection.
From CppL Require Import NativeKernelOperandChoice.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section Adaptive.
Variable A : Type.
Variable pick : next_pick.

Definition splice ls r (k : list rv -> exec A) :=
  fun values => k (put_result (length (ls : list operand)) r values).

Definition advance ls u (rest : rv -> evaluation A) : evaluation A :=
  fun k => chain (act u) (fun r => rest r (splice ls r k)).

(* History is the reverse list of completed values, independent of the
   syntactic positions used to reconstruct the argument list. *)
Fixpoint choose_remaining (fuel : nat) (history : list rv) (us : list operand) : evaluation A :=
  fun k d s =>
    match us with
    | [] => k [] d s
    | head::tail =>
        match fuel with
        | 0 => None
        | S more =>
            let '(ls,u,rs) := take_operand (pick history s head tail) head tail in
            advance ls u (fun r => choose_remaining more (r::history) (ls ++ rs)) k d s
        end
    end.

Definition adaptive_order (us : list operand) := choose_remaining (length us) [] us.

Lemma advance_arranged : forall d s ls u rs (next : rv -> evaluation A),
  (forall r t, act u d s = Some (Returned t r) ->
    exists order run, arranged A (ls ++ rs) order run /\ forall k, next r k d t = run k d t) ->
  exists order run, arranged A (ls ++ u::rs) (u::order) run /\
    forall k, advance ls u next k d s = run k d s.
Proof.
  intros * ReturnedAt.
  assert (Extend : exists order run, arranged A (ls ++ rs) order run /\
    forall r t, act u d s = Some (Returned t r) -> forall k, next r k d t = run k d t).
  { destruct (act u d s) as [[t r|t e| |]|] eqn:Result.
    - destruct (ReturnedAt r t eq_refl) as (order & run & Plan & Next).
      exists order,run. split;[exact Plan|]. intros v w Eq. injection Eq as <- <-. exact Next.
    - exists (ls ++ rs),(in_turn false (ls ++ rs)). split;[apply source_order|discriminate].
    - exists (ls ++ rs),(in_turn false (ls ++ rs)). split;[apply source_order|discriminate].
    - exists (ls ++ rs),(in_turn false (ls ++ rs)). split;[apply source_order|discriminate].
    - exists (ls ++ rs),(in_turn false (ls ++ rs)). split;[apply source_order|discriminate]. }
  destruct Extend as (order & run & Plan & Agree).
  exists order, (advance ls u (fun _ => run)). split.
  - exact (choose_argument A ls u rs order run Plan).
  - intros k. unfold advance,chain. destruct (act u d s) as [[t r|t e| |]|] eqn:Result;
      try reflexivity. exact (Agree r t eq_refl _).
Qed.

Theorem remaining_arranged : forall fuel history us d s, length us <= fuel ->
  exists order run, arranged A us order run /\
    forall k, choose_remaining fuel history us k d s = run k d s.
Proof.
  induction fuel as [|fuel IH];intros history [|head tail] d s Bound;
    try solve [exists [],(fun k => k []);split;[constructor|reflexivity]].
  - cbn [length] in Bound. lia.
  - cbn [length] in Bound. cbn [choose_remaining].
    destruct (take_operand (pick history s head tail) head tail) as [[ls u] rs] eqn:Pick.
    pose proof (take_operand_length _ _ _ _ _ _ Pick) as Size.
    destruct (advance_arranged d s ls u rs
      (fun r => choose_remaining fuel (r::history) (ls ++ rs))
      (fun r t _ => IH (r::history) (ls ++ rs) d t ltac:(lia)))
      as (order & run & Plan & Same).
    exists (u::order),run. split;[|exact Same].
    rewrite (proj1 (take_operand_split _ _ _ _ _ _ Pick)). exact Plan.
Qed.

Theorem adaptive_arranged : forall us d s,
  exists order run, arranged A us order run /\ Permutation order us /\
    forall k, adaptive_order us k d s = run k d s.
Proof.
  intros. destruct (remaining_arranged (length us) [] us d s (le_n _)) as (order & run & Plan & Eq).
  exists order,run. exact (conj Plan (conj (arrangement_permutation A _ _ _ Plan) Eq)).
Qed.

End Adaptive.

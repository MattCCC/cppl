From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations
  NativeCxxArgumentOrder NativeCxxOperandSelection.
From CppL Require Import NativeKernelOperandChoice.
From CppL Require Import NativeKernelAdaptiveOrder.
From CppL Require Import NativeKernelScriptedOrder.
From CppL Require Import NativeKernelOrderBallots.
From CppL Require Import NativeKernelOrderCompiler.
From CppL Require Import NativeKernelOrderUniform NativeKernelOrderStability.
From CppL Require Import NativeKernelOrderTrace.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Lemma persistent_unique : forall A (m : exec A), persistent m ->
  forall s d j o a, m d s = Some o -> m j s = Some a -> o = a.
Proof.
  intros * Stable s d j o a D J.
  pose proof (Stable d s o D (d+j) ltac:(lia)).
  pose proof (Stable j s a J (d+j) ltac:(lia)). congruence.
Qed.

Lemma advance_seen : forall A ls u next k d j s t r,
  persistent (act u) ->
  (j <= d \/ exists o, advance A ls u next k d s = Some o) ->
  act u j s = Some (Returned t r) ->
  act u d s = Some (Returned t r) /\
  (j <= d \/ exists o, next r (splice A ls r k) d t = Some o).
Proof.
  intros * Stable [Le|[o Done]] J.
  - split;[exact (Stable _ _ _ J _ Le)|now left].
  - unfold advance,chain in Done. destruct (act u d s) as [a|] eqn:D;[|discriminate].
    pose proof (persistent_unique _ _ Stable _ _ _ _ _ D J) as ->.
    split;[reflexivity|right;now exists o].
Qed.

Theorem attempts_grow : forall pick fuel history us d j s, steady_arguments us ->
  d <= j -> exists suffix,
    attempts pick fuel history us j s = attempts pick fuel history us d s ++ suffix.
Proof.
  intros pick fuel. induction fuel as [|fuel IH];intros history [|head tail] d j s Good Le;
    try solve [exists [];reflexivity].
  cbn [attempts]. destruct (take_operand (pick history s head tail) head tail)
    as [[ls u] rs] eqn:Pick.
  destruct (take_steady _ _ _ _ _ _ Good Pick) as [Stable Rest].
  destruct (act u d s) as [[t r|t e| |]|] eqn:D.
  - rewrite (Stable _ _ _ D _ Le).
    destruct (IH (r::history) (ls ++ rs) d j t Rest Le) as [suffix Next].
    exists suffix. now rewrite Next.
  - rewrite (Stable _ _ _ D _ Le). exists []. reflexivity.
  - rewrite (Stable _ _ _ D _ Le). exists []. reflexivity.
  - rewrite (Stable _ _ _ D _ Le). exists []. reflexivity.
  - eexists. reflexivity.
Qed.

Theorem attempts_final : forall A pick fuel history us k d s o, steady_arguments us ->
  choose_remaining A pick fuel history us k d s = Some o ->
  forall j, d <= j -> attempts pick fuel history us j s = attempts pick fuel history us d s.
Proof.
  intros A pick fuel. induction fuel as [|fuel IH];intros history [|head tail] k d s o Good Done j High;
    try reflexivity;try discriminate.
  cbn [attempts choose_remaining] in *.
  destruct (take_operand (pick history s head tail) head tail) as [[ls u] rs] eqn:Pick.
  destruct (take_steady _ _ _ _ _ _ Good Pick) as [Stable Rest].
  unfold advance,chain in Done.
  destruct (act u d s) as [[t r|t e| |]|] eqn:D;try discriminate;
    rewrite (Stable _ _ _ D _ High);try reflexivity.
  f_equal. exact (IH _ _ _ _ _ _ Rest Done j High).
Qed.

(* Once a run is complete the same list of attempts reproduces every
   smaller depth, including those that stopped at an earlier operand. *)
Theorem attempts_replay : forall A pick fuel history us k d j s,
  length us <= fuel -> steady_arguments us ->
  (j <= d \/ exists o, choose_remaining A pick fuel history us k d s = Some o) ->
  forall h, choose_remaining A pick fuel history us h j s =
    compile_plan A (attempts pick fuel history us d s) us h j s.
Proof.
  intros A pick fuel. induction fuel as [|fuel IH];intros history [|head tail] k d j s Size Good Reach h;
    try reflexivity.
  - cbn [length] in Size. lia.
  - cbn [length] in Size. cbn [attempts choose_remaining] in *.
    destruct (take_operand (pick history s head tail) head tail) as [[ls u] rs] eqn:Pick.
    cbn [compile_plan]. rewrite (take_at_position _ _ _ _ _ (proj1 (take_operand_split _ _ _ _ _ _ Pick))).
    destruct (take_steady _ _ _ _ _ _ Good Pick) as [Stable Rest].
    unfold advance,chain. destruct (act u j s) as [[t r|t e| |]|] eqn:J;try reflexivity.
    destruct (advance_seen A ls u
      (fun r => choose_remaining A pick fuel (r::history) (ls ++ rs)) k d j s t r Stable Reach J)
      as [D Next]. rewrite D.
    apply (IH _ _ (splice A ls r k));[rewrite (take_operand_length _ _ _ _ _ _ Pick);lia|exact Rest|exact Next].
Qed.

Theorem itinerary_replay : forall A pick us k d s o,
  steady_arguments us -> adaptive_order A pick us k d s = Some o ->
  forall j h, adaptive_order A pick us h j s =
    compile_plan A (itinerary pick us d s) us h j s.
Proof.
  intros * Good Done j h. exact (attempts_replay A pick (length us) [] us k d j s
    (le_n _) Good (or_intror (ex_intro _ o Done)) h).
Qed.

Theorem completed_arrangement : forall A pick us k d s o,
  steady_arguments us -> adaptive_order A pick us k d s = Some o ->
  exists order run, arranged A us order run /\
    forall j h, adaptive_order A pick us h j s = run h j s.
Proof.
  intros * Good Done.
  exists (read_plan (itinerary pick us d s) us),(compile_plan A (itinerary pick us d s) us).
  split;[apply compiled_arrangement|exact (itinerary_replay _ _ _ _ _ _ _ Good Done)].
Qed.

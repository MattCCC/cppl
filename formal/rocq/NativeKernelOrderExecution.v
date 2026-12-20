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
From CppL Require Import NativeKernelTraceReplay.
From CppL Require Import NativeKernelOrderPrefix NativeKernelOrderPartition NativeKernelOrderResults.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Lemma stop_first : forall d s u cause, act u d s = interrupted rv cause ->
  first_stop d s [u] cause.
Proof.
  intros * Step. exists [],u,s,[]. split;[reflexivity|split;[constructor|assumption]].
Qed.

Lemma stop_prepend : forall d s u t r rest cause, act u d s = Some (Returned t r) ->
  first_stop d t rest cause -> first_stop d s (u::rest) cause.
Proof.
  intros * Step (prefix & v & w & vs & -> & C & Stop).
  exists (u::prefix),v,w,(r::vs). split;[reflexivity|split;[econstructor;eauto|assumption]].
Qed.

Definition gathered pick fuel history us d s :=
  let steps := attempts pick fuel history us d s in
  valid_positions (length us) steps /\
  exists t vs, computed d (touched steps us) s t vs /\
    forall A k, choose_remaining A pick fuel history us k d s = k (restore steps vs) d t.

Definition halted pick fuel history us d s cause :=
  let steps := attempts pick fuel history us d s in
  first_stop d s (touched steps us) cause /\
  forall A k, choose_remaining A pick fuel history us k d s = interrupted A cause.

Lemma halted_head : forall pick fuel history head tail d s ls u rs cause,
  take_operand (pick history s head tail) head tail = (ls,u,rs) ->
  act u d s = interrupted rv cause ->
  halted pick (S fuel) history (head::tail) d s cause.
Proof.
  intros * Pick Step. unfold halted. cbn [attempts choose_remaining]. rewrite Pick.
  cbn [touched]. rewrite (take_at_position _ _ _ _ _ (proj1 (take_operand_split _ _ _ _ _ _ Pick))).
  split.
  - rewrite Step. destruct cause;apply stop_first;exact Step.
  - intros A k. unfold advance. now apply interrupted_chain.
Qed.

Lemma halted_tail : forall pick fuel history head tail d s ls u rs t r cause,
  take_operand (pick history s head tail) head tail = (ls,u,rs) ->
  act u d s = Some (Returned t r) ->
  halted pick fuel (r::history) (ls ++ rs) d t cause ->
  halted pick (S fuel) history (head::tail) d s cause.
Proof.
  intros * Pick Step [Stop Abort]. unfold halted. cbn [attempts choose_remaining].
  rewrite Pick,Step. cbn [touched].
  rewrite (take_at_position _ _ _ _ _ (proj1 (take_operand_split _ _ _ _ _ _ Pick))).
  split;[exact (stop_prepend _ _ _ _ _ _ _ Step Stop)|].
  intros A k. unfold advance,chain. rewrite Step. apply Abort.
Qed.

Lemma gathered_tail : forall pick fuel history head tail d s ls u rs t r,
  take_operand (pick history s head tail) head tail = (ls,u,rs) ->
  act u d s = Some (Returned t r) ->
  gathered pick fuel (r::history) (ls ++ rs) d t ->
  gathered pick (S fuel) history (head::tail) d s.
Proof.
  intros * Pick Step [Good (v & vs & C & Run)]. unfold gathered.
  cbn [attempts choose_remaining]. rewrite Pick,Step. split.
  - apply plan_step. split.
    + rewrite (proj2 (take_operand_split _ _ _ _ _ _ Pick)). apply Nat.le_min_r.
    + rewrite (take_operand_length _ _ _ _ _ _ Pick) in Good. exact Good.
  - exists v,(r::vs). cbn [touched].
    rewrite (take_at_position _ _ _ _ _ (proj1 (take_operand_split _ _ _ _ _ _ Pick))).
    split;[econstructor;eauto|]. intros A k. unfold advance,chain. rewrite Step.
    exact (Run A (splice A ls r k)).
Qed.

Theorem execution_split : forall pick fuel history us d s,
  length us <= fuel ->
  gathered pick fuel history us d s \/ exists cause, halted pick fuel history us d s cause.
Proof.
  intros pick fuel. induction fuel as [|fuel IH];intros history [|head tail] d s Bound;
    try solve [left;split;[apply plan_zero;reflexivity|exists s,[];split;[constructor|reflexivity]]].
  - cbn [length] in Bound. lia.
  - destruct (take_operand (pick history s head tail) head tail) as [[ls u] rs] eqn:Pick.
    destruct (act u d s) as [[t r|t e| |]|] eqn:Step.
    + destruct (IH (r::history) (ls ++ rs) d t
        ltac:(rewrite (take_operand_length _ _ _ _ _ _ Pick);cbn [length] in Bound;lia))
        as [Values|[cause Stop]].
      * left. exact (gathered_tail pick fuel history head tail d s ls u rs t r Pick Step Values).
      * right. exists cause. exact (halted_tail pick fuel history head tail d s ls u rs t r cause Pick Step Stop).
    + right. exists (Thrown t e). exact (halted_head pick fuel history head tail d s ls u rs (Thrown t e) Pick Step).
    + right. exists InvalidExecution. exact (halted_head pick fuel history head tail d s ls u rs InvalidExecution Pick Step).
    + right. exists ForcedTermination. exact (halted_head pick fuel history head tail d s ls u rs ForcedTermination Pick Step).
    + right. exists PendingDepth. exact (halted_head pick fuel history head tail d s ls u rs PendingDepth Pick Step).
Qed.

Theorem execution_exclusive : forall pick fuel history us d s,
  gathered pick fuel history us d s -> forall cause, ~ halted pick fuel history us d s cause.
Proof.
  intros * [_ (t & vs & C & _)] cause [Stop _].
  exact (stopped_not_computed _ _ _ _ Stop t vs C).
Qed.

Theorem execution_interruption_unique : forall pick fuel history us d s a b,
  halted pick fuel history us d s a -> halted pick fuel history us d s b -> a = b.
Proof.
  intros * [Stop _] [Stop' _]. exact (stop_unique _ _ _ _ _ Stop Stop').
Qed.

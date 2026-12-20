From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxLogic NativeCxxFrames NativeCxxHeapLogic.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


(* A successful move performs no allocation. Replay it with the same
   memory and an arbitrary fresh-cell counter. *)
Definition pull a M N x :=
  forall E j d, obtain E (RMove a) d (State M j) = Some (Returned (State N j) x).

Lemma loaded_at : forall a M j d t x,
  load a d (State M j) = Some (Returned t x) ->
  t = State M j /\ fetch M a = Some x /\
  forall k h, load a h (State M k) = Some (Returned (State M k) x).
Proof.
  intros * Run. unfold load in *. cbn [memory] in *.
  destruct (fetch M a) as [v|];[|discriminate].
  destruct v;try discriminate;injection Run as <- <-;repeat split.
Qed.

Lemma pull_effect : forall E a M j d t x,
  obtain E (RMove a) d (State M j) = Some (Returned t x) ->
  exists N, t = State N j /\ pull a M N x /\ fetch M a = Some x /\
    (N = M \/ assign false M a (moved_from x) = Some N).
Proof.
  intros * Run.
  cbn [obtain] in Run. unfold chain at 1 in Run.
  destruct (load a d (State M j)) as [[s v| | |]|] eqn:Step;try discriminate.
  destruct (loaded_at a M j d s v Step) as [-> [Read Again]].
  destruct (is_scalar v) eqn:Scalar.
  - injection Run as <- <-. exists M. split;[reflexivity|]. split;[|auto].
    intros F k h. cbn [obtain]. unfold chain at 1. now rewrite Again,Scalar.
  - cbv beta iota zeta delta [chain store memory next NativeCxxMachine.ret] in Run.
    destruct (assign false M a (moved_from v)) as [N|] eqn:SetAt;try discriminate.
    injection Run as <- <-. exists N. split;[reflexivity|]. split;[|auto].
    intros F k h. cbn [obtain]. unfold chain at 1. rewrite Again,Scalar.
    cbv beta iota zeta delta [chain store memory next NativeCxxMachine.ret]. now rewrite SetAt.
Qed.

Lemma pull_facts : forall a M N x, pull a M N x ->
  fetch M a = Some x /\ (N = M \/ assign false M a (moved_from x) = Some N).
Proof.
  intros * Step.
  destruct (pull_effect _ _ _ _ _ _ _ (Step plain_platform 0 0)) as (L & H & _ & Facts).
  injection H as ->. exact Facts.
Qed.

Lemma pull_fresh : forall a M N x j, pull a M N x -> below j M -> below j N.
Proof.
  intros * Step B. destruct (pull_facts _ _ _ _ Step) as [_ [->|Write]];[exact B|].
  exact (below_assign j M a (moved_from x) N B Write).
Qed.

Lemma pull_frame : forall a M N x p, pull a M N x ->
  root p <> root a -> fetch N p = fetch M p.
Proof.
  intros * Step Apart. destruct (pull_facts _ _ _ _ Step) as [_ [->|Write]];[reflexivity|].
  unfold fetch. now rewrite (assign_other _ _ _ _ _ Write Apart).
Qed.

Inductive pulls : heap -> list place -> heap -> list value -> Prop :=
| pull_empty : forall M, pulls M [] M []
| pull_cons : forall M a L v ps N vs, pull a M L v -> pulls L ps N vs ->
    pulls M (a::ps) N (v::vs).

Lemma pulls_fresh : forall M ps N vs, pulls M ps N vs ->
  forall j, below j M -> below j N.
Proof.
  intros * Seq. induction Seq as [M|M a L v ps N vs Step Tail IH];intros * B;[exact B|].
  exact (IH j (pull_fresh _ _ _ _ _ Step B)).
Qed.

Lemma pulls_preserve : forall M ps N vs, pulls M ps N vs ->
  forall p, Forall (fun a => root p <> root a) ps -> fetch N p = fetch M p.
Proof.
  intros * Seq. induction Seq as [M|M a L v ps N vs Step Tail IH];intros * Other;[reflexivity|].
  inversion Other as [|x l Apart Rest];subst.
  rewrite (IH p Rest). exact (pull_frame _ _ _ _ _ Step Apart).
Qed.

Lemma pulls_deterministic : forall M ps N vs, pulls M ps N vs ->
  forall N' vs', pulls M ps N' vs' -> N = N' /\ vs = vs'.
Proof.
  intros * Seq. induction Seq as [M|M a L v ps N vs Step Tail IH];intros * Other.
  - inversion Other. now split.
  - inversion Other as [|? ? L' v' ? ? rest One Next];subst.
    pose proof (Step plain_platform 0 0) as Eq.
    rewrite (One plain_platform 0 0) in Eq. injection Eq as -> ->.
    destruct (IH _ _ Next) as [-> ->]. now split.
Qed.

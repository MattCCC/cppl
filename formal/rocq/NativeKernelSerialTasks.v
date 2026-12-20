From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations
  NativeCxxArgumentOrder NativeCxxOperandSelection NativeCxxReadOrder.
From CppL Require Import NativeKernelParameterTasks.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Fixpoint serial_action (fs : list (rv -> operand)) (u : operand) : exec rv :=
  match fs with
  | [] => act u
  | f::rest => chain (act u) (fun r => serial_action rest (f r))
  end.

Definition packed a := Operand Name (serial_action (later a) (current a)) (spent (current a)).
Definition serial {A} xs (k : list rv -> exec A) := in_turn false (map packed xs) k.

(* Only continuations reached by an actual returned value are constrained. *)
Inductive reads_only (d : nat) (s : state) : task -> Prop :=
| blocked_stage u fs : act u d s = Some Undefined -> reads_only d s (Task u fs)
| final_stage u r : act u d s = Some (Returned s r) -> reads_only d s (Task u [])
| next_stage u f fs r : act u d s = Some (Returned s r) ->
    reads_only d s (resume f fs r) -> reads_only d s (Task u (f::fs)).

Lemma stage_read : forall d s a, reads_only d s a -> inspection d s (current a).
Proof.
  intros * Safe. destruct Safe as [u fs Bad|u r Hit|u f fs r Hit Rest].
  - right. exact Bad.
  - left. now exists r.
  - left. now exists r.
Qed.

Lemma single_stage : forall d s u, reads_only d s (Task u []) <-> inspection d s u.
Proof.
  intros. split.
  - intro Safe. exact (stage_read _ _ _ Safe).
  - intros [[r Hit]|Bad];[exact (final_stage _ _ _ _ Hit)|now constructor].
Qed.

Theorem stage_continuation : forall d s u f fs r, reads_only d s (Task u (f::fs)) ->
  act u d s = Some (Returned s r) -> reads_only d s (resume f fs r).
Proof.
  intros * Safe Hit. inversion Safe;subst;try congruence.
Qed.

Theorem compound_stage : forall d s u f fs, reads_only d s (Task u (f::fs)) <->
  inspection d s u /\ forall r, act u d s = Some (Returned s r) -> reads_only d s (resume f fs r).
Proof.
  intros. split.
  - intro Good. split;[exact (stage_read _ _ _ Good)|]. intros. now apply (stage_continuation _ _ u).
  - intros [[[r Step]|Bad] Rest];[eapply next_stage;eauto|now constructor].
Qed.

Theorem stage_pack : forall d s a, reads_only d s a -> inspection d s (packed a).
Proof.
  intros * Safe. induction Safe as [u fs Bad|u r Hit|u f fs r Hit Rest IH].
  - right. destruct fs;cbn [packed act later current serial_action];[exact Bad|].
    unfold chain. now rewrite Bad.
  - left. exists r. exact Hit.
  - unfold inspection. cbn [packed act later current serial_action]. unfold chain. rewrite Hit.
    exact IH.
Qed.

Theorem pack_all : forall d s xs, Forall (reads_only d s) xs -> Forall (inspection d s) (map packed xs).
Proof. intros * Good. induction Good;constructor;[now apply stage_pack|assumption]. Qed.

Theorem stage_split : forall d s ls a rs, Forall (reads_only d s) (ls ++ a::rs) ->
  Forall (reads_only d s) ls /\ reads_only d s a /\ Forall (reads_only d s) rs.
Proof. intros. now rewrite Forall_app,Forall_cons_iff in H. Qed.

Theorem serial_first : forall A d s ls a rs, Forall (reads_only d s) (ls ++ a::rs) ->
  forall k : list rv -> exec A,
  serial (ls ++ a::rs) k d s =
    chain (act (packed a)) (fun r => serial (finish_at ls rs)
      (fun values => k (put_result (length ls) r values))) d s.
Proof.
  intros * Good k. destruct (stage_split _ _ _ _ _ Good) as [L [Here R]].
  unfold serial,finish_at. rewrite !map_app. cbn [map].
  rewrite (inspect_first A _ _ _ d s (pack_all _ _ _ L) (stage_pack _ _ _ Here) k).
  now rewrite length_map.
Qed.

Theorem serial_finish : forall A d s ls u rs, Forall (reads_only d s) (ls ++ Task u []::rs) ->
  forall k : list rv -> exec A,
  serial (ls ++ Task u []::rs) k d s =
    chain (act u) (fun r => serial (finish_at ls rs)
      (fun values => k (put_result (length ls) r values))) d s.
Proof. intros. exact (serial_first _ _ _ _ _ _ H k). Qed.

Theorem serial_resume : forall A d s ls u f fs rs,
  Forall (reads_only d s) (ls ++ Task u (f::fs)::rs) ->
  forall k : list rv -> exec A,
  serial (ls ++ Task u (f::fs)::rs) k d s =
    chain (act u) (fun r => serial (replace_at ls (resume f fs r) rs) k) d s.
Proof.
  intros * Good k. destruct (stage_split _ _ _ _ _ Good) as [L [Here R]].
  rewrite (serial_first _ _ _ _ _ _ Good k).
  cbn [packed act later current serial_action]. unfold chain.
  destruct (stage_read _ _ _ Here) as [[r Hit]|Bad].
  - cbn [current] in Hit. rewrite Hit.
    assert (More : Forall (reads_only d s) (ls ++ resume f fs r::rs)).
    { apply Forall_app. split;[assumption|]. constructor;[|assumption].
      exact (stage_continuation _ _ _ _ _ _ Here Hit). }
    unfold replace_at. rewrite (serial_first _ _ _ _ _ _ More k). reflexivity.
  - cbn [current] in Bad. now rewrite Bad.
Qed.

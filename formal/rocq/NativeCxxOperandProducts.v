(* Separate safety of each operand from use of the resulting tuple.
   An exception in one position must not hide an invalid access in
   another position that could have been evaluated first. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section Products.
Variable M : heap.
Variable n : nat.
Variable X : exception_kind -> Prop.

Definition attainable (u : operand) (r : rv) :=
  exists m t, n <= m /\ ends (act u) (State M m) (Returned t r).

Lemma attainable_contract : forall u, argument_contract M n X u (fun _ => True) ->
  argument_contract M n X u (attainable u).
Proof.
  intros u Safe m L. destruct (Safe m L) as [o [Run Ok]].
  exists o. split; [exact Run|]. destruct o; try exact Ok.
  destruct Ok as [Eq [Time _]]. split; [exact Eq|]. split; [exact Time|].
  exists m, s. auto.
Qed.

Lemma attainable_list : forall us,
  Forall (fun u => argument_contract M n X u (fun _ => True)) us ->
  contracts M n X us (map attainable us).
Proof.
  intros us H. induction H; constructor; [now apply attainable_contract|assumption].
Qed.

Fixpoint feed (us : list operand) (K : list rv -> Prop) : Prop :=
  match us with
  | [] => K []
  | u :: rest => forall m, n <= m ->
      pure (act u) M m (fun r => feed rest (fun rs => K (r :: rs))) X
  end.

Lemma feed_values : forall us K,
  feed us K -> forall rs, results (map attainable us) rs -> K rs.
Proof.
  induction us as [|u us IH]; intros K H rs R; inversion R as [|? r ? tail Value More]; subst; [exact H|].
  destruct Value as (m & t & Le & d & Run).
  destruct (H m Le) as [o [[j End] Ok]].
  specialize (Run (j+d) ltac:(lia)). rewrite End in Run by lia.
  injection Run as ->. exact (IH _ (proj2 (proj2 Ok)) tail More).
Qed.

Lemma feed_known : forall kind r rest K,
  feed rest (fun rs => K (r :: rs)) ->
  feed (Operand kind (NativeCxxMachine.ret r) [] :: rest) K.
Proof.
  intros kind r rest K H m Le. apply wp_ret. split; [reflexivity|]. split; [apply le_n|exact H].
Qed.

Theorem products : forall A platform us (k : list rv -> exec A) Q E,
  Forall (fun u => argument_contract M n X u (fun _ => True)) us ->
  all_spent us = [] ->
  feed us (fun rs => forall j, n <= j -> wp (k rs) Q E (State M j)) ->
  (forall j e, n <= j -> X e -> E (State M j) e) ->
  wp (operands platform false us k) Q E (State M n) /\ all_orders us k Q E (State M n).
Proof.
  intros A platform us k Q E Safe Spent Next Fail.
  eapply argument_orders; [exact (attainable_list _ Safe)|exact Spent| |exact Fail].
  intros j rs Le R. exact (feed_values _ _ Next rs R j Le).
Qed.
End Products.

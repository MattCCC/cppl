(* A missing name can yield Undefined. A throwing operand may preempt
   that failure, but no order can pass a missing argument to the callee.
   With all names resolved, the full outcome agrees in every order. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxSingleAction.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition invalid_operand u := forall d s, act u d s = Some Undefined.
Definition constant_operand u :=
  spent u = [] /\ kind u <> Action /\ (fixed_result u \/ invalid_operand u).

Fixpoint sparse (us : list operand) : Prop :=
  match us with
  | [] => True
  | u :: rest => (constant_operand u /\ sparse rest) \/
                 (spent u = [] /\ Forall constant_operand rest)
  end.

Lemma constant_sparse : forall us, Forall constant_operand us -> sparse us.
Proof. intros us H. destruct H as [|u us [No _] T]; [exact I|right; auto]. Qed.

Lemma constant_control : forall us, Forall constant_operand us ->
  all_spent us = [] /\ forall b, trials_after false [] b us = [].
Proof.
  intros us H. induction H as [|u us [No [Kind _]] T [A B]]; [split; reflexivity|].
  cbn [trials_after all_spent]. rewrite No, A. destruct (kind u); try contradiction;
    split; first [reflexivity|apply B].
Qed.

Lemma sparse_control : forall us, sparse us ->
  all_spent us = [] /\ trials false us = [].
Proof.
  unfold trials. induction us as [|u us IH]; intros H; [split; reflexivity|].
  destruct H as [[[No [Kind _]] Tail]|[No Rest]].
  - destruct (IH Tail) as [A B]. cbn [trials_after all_spent]. rewrite No, A.
    destruct (kind u); [auto|auto|contradiction].
  - destruct (constant_control _ Rest) as [A B]. cbn [trials_after all_spent]. rewrite No, A.
    destruct (kind u); split; first [reflexivity|apply B].
Qed.

Lemma no_invalid : forall A us order run,
  arranged A us order run -> forall k d s t a,
  run k d s = Some (Returned t a) -> Forall (fun u => ~invalid_operand u) us.
Proof.
  intros A us order run Plan. induction Plan as [|left u right rest run P IH];
    intros k d s t a H; [constructor|].
  unfold chain in H. destruct (act u d s) as [[m r| | |]|] eqn:Step; try discriminate.
  specialize (IH _ _ _ _ _ H). apply Forall_app in IH as [L R].
  apply Forall_app. split; [exact L|]. constructor; [|exact R].
  intros Bad. rewrite Bad in Step. discriminate.
Qed.

Lemma sparse_action : forall us, sparse us ->
  Forall (fun u => ~invalid_operand u) us -> one_action us.
Proof.
  induction us as [|u us IH]; intros S Good; [exact I|].
  inversion Good as [|x xs G Tail]; subst.
  destruct S as [[[_ [_ [F|Bad]]] Rest]|[_ Others]].
  - left. split; [exact F|now apply IH].
  - contradiction.
  - right. apply Forall_forall. intros x I.
    apply Forall_forall with (x := x) in Others; [|exact I].
    apply Forall_forall with (x := x) in Tail; [|exact I]. unfold constant_operand in Others. tauto.
Qed.

Theorem sparse_returns : forall A us order run,
  arranged A us order run -> sparse us ->
  forall platform (k : list rv -> exec A) d s t a,
    run k d s = Some (Returned t a) <->
    operands platform false us k d s = Some (Returned t a).
Proof.
  intros A us order run Plan S platform k d s t a.
  destruct (sparse_control us S) as [Free Trials].
  split.
  - intros H. pose proof (no_invalid _ _ _ _ Plan _ _ _ _ _ H) as Good.
    rewrite <- (no_trials_order _ _ _ _ Plan (sparse_action us S Good) Free Trials). exact H.
  - intros H. assert (Good : Forall (fun u => ~invalid_operand u) us).
    { unfold operands in H. destruct (interfere us).
      - unfold among, tried in H. rewrite Free, Trials in H.
        destruct (turn platform (next s)); exact (no_invalid _ _ _ _ (source_order _ us) _ _ _ _ _ H).
      - exact (no_invalid _ _ _ _ (source_order _ us) _ _ _ _ _ H). }
    rewrite (no_trials_order _ _ _ _ Plan (sparse_action us S Good) Free Trials platform). exact H.
Qed.

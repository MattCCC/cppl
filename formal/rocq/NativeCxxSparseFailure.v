(* A failed name lookup cannot turn into a return by moving a different
   argument before it. That argument can interrupt the call first. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSingleAction NativeCxxSparseOrder NativeCxxOrderBridge.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition blocked us := exists u, In u us /\ invalid_operand u.

Lemma constant_cases : forall us, Forall constant_operand us ->
  Forall fixed_result us \/ blocked us.
Proof.
  intros us H. induction H as [|u us [_ [_ [Fixed|Invalid]]] Tail IH]; [left; constructor| |].
  - destruct IH as [All|[x [I Bad]]]; [left; now constructor|].
    right. exists x. split; [now right|exact Bad].
  - right. exists u. split; [now left|exact Invalid].
Qed.

Lemma sparse_cases : forall us, sparse us ->
  one_action us \/ exists l u r, us = l ++ u :: r /\
    Forall constant_operand (l ++ r) /\ blocked (l ++ r).
Proof.
  assert (Split : forall x xs, sparse (x :: xs) ->
    exists l u r, x :: xs = l ++ u :: r /\ Forall constant_operand (l ++ r)).
  { intros x xs. revert x. induction xs as [|y ys IH]; intros x H.
    - exists [], x, []. split; [reflexivity|constructor].
    - destruct H as [[C Tail]|[_ Rest]].
      + destruct (IH _ Tail) as [l [u [r [Eq All]]]].
        exists (x :: l), u, r. cbn [app]. rewrite Eq. split; [reflexivity|now constructor].
      + exists [], x, (y :: ys). auto. }
  intros [|x xs] H; [left; exact I|].
  destruct (Split _ _ H) as [l [u [r [Eq All]]]].
  destruct (constant_cases _ All) as [Fixed|Bad].
  - left. rewrite Eq. apply Forall_app in Fixed as [L R].
    clear H Eq All. induction L; [right; exact R|left; auto].
  - right. exists l, u, r. auto.
Qed.

Lemma blocked_tail : forall u us, fixed_result u -> blocked (u :: us) -> blocked us.
Proof.
  intros u us [r Good] [x [[Eq|Member] Bad]].
  - subst. specialize (Good 0 (State [] 0)). rewrite Bad in Good. discriminate.
  - now exists x.
Qed.

Lemma blocked_order : forall A us order run, arranged A us order run ->
  Forall constant_operand order -> blocked order ->
  forall k d s, run k d s = Some Undefined.
Proof.
  intros A us order run Plan. induction Plan as [|l u r tail run P IH].
  - intros _ [x [I _]]. contradiction.
  - intros All Bad k d s. inversion All as [|x xs [_ [_ [Fixed|Invalid]]] Rest]; subst.
    + destruct (blocked_tail _ _ Fixed Bad) as [v H].
      destruct Fixed as [b Step]. unfold chain. rewrite Step. apply IH; [exact Rest|now exists v].
    + unfold chain. now rewrite Invalid.
Qed.

Definition interrupted {A} u := chain (act u) (fun _ => @undefined A).

Lemma blocked_with_action : forall A us order run, arranged A us order run ->
  forall u xs, Permutation order (u :: xs) -> Forall constant_operand xs -> blocked xs ->
  forall k d s, run k d s = Some Undefined \/ run k d s = interrupted u d s.
Proof.
  intros A us order run Plan. induction Plan as [|l x r tail run P IH];
    intros u xs Perm All Bad k d s.
  - apply Permutation_nil in Perm. discriminate.
  - assert (Member : In x (u :: xs)) by (eapply Permutation_in; [exact Perm|now left]).
    destruct Member as [Eq|Member].
    + subst x. apply Permutation_cons_inv in Perm.
      assert (Always : forall k d s, run k d s = Some Undefined).
      { apply (blocked_order _ _ _ _ P).
        - eapply Permutation_Forall; [symmetry; exact Perm|exact All].
        - destruct Bad as [v [I Invalid]]. exists v. split; [|exact Invalid].
          eapply Permutation_in; [symmetry; exact Perm|exact I]. }
      unfold interrupted, chain. destruct (act u d s) as [[t a| | |]|]; auto.
    + apply in_split in Member as [a [b Eq]]. subst xs.
      assert (Move := Permutation_middle a b x).
      pose proof (Permutation_Forall (Permutation_sym Move) All) as Front.
      inversion Front as [|v vs [_ [_ [Fixed|Invalid]]] Rest]; subst.
      * assert (Remaining : blocked (a ++ b)).
        { apply (blocked_tail x _ Fixed). destruct Bad as [v [I Invalid]].
          exists v. split; [|exact Invalid]. eapply Permutation_in; [symmetry; exact Move|exact I]. }
        assert (Next : Permutation tail (u :: a ++ b)).
        { apply (Permutation_cons_inv (a := x)). eapply Permutation_trans; [exact Perm|].
          eapply Permutation_trans; [apply perm_skip; symmetry; exact Move|apply perm_swap]. }
        destruct Fixed as [v Good]. unfold chain. rewrite Good. now apply (IH u (a ++ b)).
      * left. unfold chain. now rewrite Invalid.
Qed.

(* The outcomes of m from a state s, where the arranged runs of the group
   start from begun us s. *)
Definition sparse_outcomes {A} us (k : list rv -> exec A) (m : exec A) :=
  (forall order run, arranged A us order run -> forall d s, run k d (begun us s) = m d s) \/
  (blocked us /\ exists u, In u us /\
    let possible := fun (o : exec A) (start : state -> state) => forall d s,
      o d s = Some Undefined \/ o d s = interrupted u d (start s) in
    possible m (begun us) /\ forall order run, arranged A us order run -> possible (run k) (fun s => s)).

Lemma sparse_source : forall A platform us (k : list rv -> exec A) s, sparse us ->
  exists order run, arranged A us order run /\
    forall d, operands platform false us k d s = run k d (begun us s).
Proof.
  intros A platform us k s H. exact (operands_arranged A platform us k s (proj1 (sparse_control us H))).
Qed.

Theorem sparse_failures : forall A platform us (k : list rv -> exec A), sparse us ->
  sparse_outcomes us k (operands platform false us k).
Proof.
  intros A platform us k H. destruct (sparse_cases _ H) as [One|[l [u [r [Eq [All Bad]]]]]].
  - left. intros order run Plan d s.
    destruct (sparse_source _ platform _ k s H) as (order' & run' & Plan' & Same). rewrite Same.
    now rewrite (single_action_order _ _ _ _ Plan One), (single_action_order _ _ _ _ Plan' One).
  - right. assert (Move : Permutation us (u :: l ++ r)) by
      (rewrite Eq; symmetry; apply Permutation_middle).
    split.
    + destruct Bad as [v [I Invalid]]. exists v. split; [|exact Invalid].
      eapply Permutation_in; [symmetry; exact Move|now right].
    + exists u. split; [eapply Permutation_in; [symmetry; exact Move|now left]|].
      split.
      * intros d s. destruct (sparse_source _ platform _ k s H) as (order' & run' & Plan' & Same). rewrite Same.
        exact (blocked_with_action _ _ _ _ Plan' u _
          (Permutation_trans (arrangement_permutation _ _ _ _ Plan') Move) All Bad k d (begun us s)).
      * intros order run Plan.
        exact (blocked_with_action _ _ _ _ Plan u _
          (Permutation_trans (arrangement_permutation _ _ _ _ Plan) Move) All Bad k).
Qed.

(* An invalid read after an exception is never reached. Its position
   matters even in the absence of moves and writes. *)
Definition missing_name := Operand Name undefined [].
Definition no_storage := Operand Action (raise AllocationFailure) [].

Example preempted_lookup :
  sparse [missing_name; no_storage] /\
  exists run, arranged rv [missing_name; no_storage] [no_storage; missing_name] run /\
    forall k d s,
      in_turn false [missing_name; no_storage] k d s = Some Undefined /\
      run k d s = Some (Raised s AllocationFailure).
Proof.
  split.
  - left. split.
    + split; [reflexivity|]. split; [discriminate|]. right. intros d s. reflexivity.
    + right. split; [reflexivity|constructor].
  - eexists. split.
    + exact (choose_argument rv [missing_name] no_storage [] [missing_name] _ (source_order _ [missing_name])).
    + intros. split; reflexivity.
Qed.

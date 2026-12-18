(* An evaluation order selects one remaining argument at each step.
   Placement in the parameter list follows the syntax even when identical
   expressions occur more than once. The allocator counter and exceptions
   follow the evaluation, with no reset between arguments. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition put_result (n : nat) (r : rv) (rs : list rv) :=
  firstn n rs ++ r :: skipn n rs.

Section Orders.
Variable A : Type.
Definition evaluation := (list rv -> exec A) -> exec A.

Inductive arranged : list operand -> list operand -> evaluation -> Prop :=
| no_arguments : arranged [] [] (fun k => k [])
| choose_argument left u right rest run :
    arranged (left ++ right) rest run ->
    arranged (left ++ u :: right) (u :: rest)
      (fun k => chain (act u) (fun r => run (fun rs => k (put_result (length left) r rs)))).

Lemma arrangement_permutation : forall us order run,
  arranged us order run -> Permutation order us.
Proof.
  intros us order run H. induction H as [|left u right rest run Step IH].
  - constructor.
  - eapply Permutation_trans; [apply perm_skip; exact IH|apply Permutation_middle].
Qed.

Theorem every_order : forall order us, Permutation order us -> exists run, arranged us order run.
Proof.
  induction order as [|u rest IH]; intros us P.
  - apply Permutation_nil in P. subst. eexists. constructor.
  - assert (In u us) as Found by (eapply Permutation_in; [exact P|now left]).
    apply in_split in Found as [left [right ->]].
    assert (Tail : Permutation rest (left ++ right)).
    { eapply Permutation_cons_inv. eapply Permutation_trans; [exact P|].
      symmetry. apply Permutation_middle. }
    destruct (IH _ Tail) as [run Step]. eexists. exact (choose_argument left u right rest run Step).
Qed.

Lemma source_order : forall us, arranged us us (in_turn false us).
Proof.
  induction us as [|u us IH]; [constructor|].
  exact (choose_argument [] u us us _ IH).
Qed.

(* Results have to meet their contracts at every reachable counter.
   This permits allocation and throwing, but a normal return or an
   exception must leave the caller's store intact. *)
Definition argument_contract M n X (u : operand) (P : rv -> Prop) :=
  forall m, n <= m -> pure (act u) M m P X.
Definition contracts M n X := Forall2 (argument_contract M n X).
Definition results := Forall2 (fun (P : rv -> Prop) r => P r).

Lemma split_contracts : forall M n X left u right Ps,
  contracts M n X (left ++ u :: right) Ps ->
  exists L P R, Ps = L ++ P :: R /\ length L = length left /\
    argument_contract M n X u P /\ contracts M n X (left ++ right) (L ++ R).
Proof.
  intros M n X left. induction left as [|v left IH]; intros u right Ps H.
  - inversion H as [|x p xs ps One Rest]; subst. exists [], p, ps. repeat split; assumption || reflexivity.
  - inversion H as [|x p xs ps One Rest]; subst.
    destruct (IH _ _ _ Rest) as [L [P [R [-> [Len [Ok More]]]]]].
    exists (p :: L), P, R. split; [reflexivity|]. split; [cbn; now rewrite Len|].
    split; [exact Ok|]. constructor; assumption.
Qed.

Lemma insert_result : forall L (P : rv -> Prop) R r rs,
  P r -> results (L ++ R) rs ->
  results (L ++ P :: R) (put_result (length L) r rs).
Proof.
  induction L as [|p L IH]; intros P R r rs Ok H.
  - constructor; assumption.
  - inversion H; subst. cbn [put_result length firstn skipn app]. constructor; [assumption|].
    now apply IH.
Qed.

Theorem ordered_arguments : forall us order run,
  arranged us order run ->
  forall M n X Ps, contracts M n X us Ps ->
  forall m (k : list rv -> exec A) Q E,
    n <= m ->
    (forall j rs, m <= j -> results Ps rs -> wp (k rs) Q E (State M j)) ->
    (forall j e, m <= j -> X e -> E (State M j) e) ->
    wp (run k) Q E (State M m).
Proof.
  intros us order run Plan. induction Plan as [|left u right rest run Step IH];
    intros M n X Ps H m k Q E Lo Resume Fail.
  - inversion H; subst. apply Resume; constructor.
  - destruct (split_contracts _ _ _ _ _ _ _ H) as [L [P [R [-> [Len [OK Tail]]]]]].
    apply wp_chain. eapply wp_pure; [exact (OK m Lo)| |exact Fail].
    intros j r Le Value. eapply IH; [exact Tail|lia| |].
    + intros i rs Bound Done. apply Resume; [lia|]. rewrite <- Len. now apply insert_result.
    + intros i e Bound Bad. apply Fail; [lia|exact Bad].
Qed.
End Orders.

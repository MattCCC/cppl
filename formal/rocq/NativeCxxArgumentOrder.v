(* The same operand contracts establish the group in whichever order the
   platform takes, and every permutation of the argument evaluations
   stated on its own. This covers arguments without a move, including
   copies that can throw. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma trial_contracts : forall M n X us Ps,
  contracts M n X us Ps -> all_spent us = [] ->
  forall E, (forall j e, n <= j -> X e -> E (State M j) e) ->
  forall before, all_alone E (State M n) (trials_after false [] before us).
Proof.
  intros M n X us Ps H. induction H as [|[role m names] P us Ps H Tail IH];
    intros Spent E Fail before; [exact I|].
  cbn [all_spent spent] in Spent. destruct names; [cbn [joined] in Spent|discriminate].
  assert (Safe : wp (alone [] (Operand role m [])) (fun _ _ => True) E (State M n)).
  { unfold alone, watched. apply wp_chain, wp_chain, wp_store_now, wp_chain.
    eapply wp_pure; [exact (H n (le_n n))| |exact Fail].
    intros j r Le OK. apply wp_chain_ret, wp_chain, wp_steady_here; [reflexivity|].
    apply wp_ret, wp_ret. exact I. }
  specialize (IH Spent E Fail).
  cbn [trials_after spent kind joined]. rewrite Spent. destruct role, before;
    cbn [joined all_alone]; first [apply IH|split; [exact Safe|apply IH]].
Qed.

Lemma spread_applies : forall A us (k : list rv -> exec A) rs,
  length us = length rs -> spread (X := operand) us k rs = k rs.
Proof.
  intros A us. induction us as [|u us IH]; intros k [|r rs] Len; try discriminate; [reflexivity|].
  cbn [spread]. apply (IH (fun xs => k (r :: xs)) rs). now injection Len.
Qed.

Lemma contract_length : forall M n X us Ps rs,
  contracts M n X us Ps -> results Ps rs -> length us = length rs.
Proof.
  intros M n X us Ps rs H R. revert rs R. induction H; intros rs R; inversion R; subst;
    [reflexivity|]. cbn [length]. f_equal. now apply IHForall2.
Qed.

(* An operand's contract, as the operand is evaluated in a group whose order is open. *)
Lemma operand_contract : forall M n X u P, argument_contract M n X u P ->
  forall j, n <= j ->
  wp (act u) (moved M j (fun _ _ r => P r)) (fun t e => memory t = M /\ n <= next t /\ X e) (State M j).
Proof.
  intros M n X u P H j L. specialize (H j L). unfold pure in H.
  eapply wp_mono; [exact H | |].
  - intros [N c] a (H1 & H2 & H3). cbn [memory next] in H1, H2. apply moved_later; [exact H1 | exact H2 | exact H3].
  - intros t e (H1 & H2 & H3). repeat split; [exact H1 | lia | exact H3].
Qed.
Lemma contracts_safe : forall M n X us Ps (E : state -> exception_kind -> Prop),
  contracts M n X us Ps -> all_spent us = [] ->
  (forall j e, n <= j -> X e -> E (State M j) e) -> Forall (safe E M n) us.
Proof.
  intros M n X us Ps E H. induction H as [|u P us Ps H Tail IH]; intros Spent Fail; [constructor|].
  cbn [all_spent] in Spent. destruct (spent u) eqn:Su; [cbn [joined] in Spent | discriminate Spent].
  constructor; [|exact (IH Spent Fail)]. intros j L.
  eapply wp_mono; [exact (operand_contract _ _ _ _ _ H j L) | |].
  - intros t r (H1 & d & H2 & _). exact (conj H1 (ex_intro _ d (conj H2 I))).
  - intros [M' c] e (H1 & H2 & H3). cbn [memory next] in H1, H2. subst M'. exact (Fail c e H2 H3).
Qed.
Lemma contracts_results : forall M n X us Ps gs,
  contracts M n X us Ps -> all_spent us = [] -> Forall2 (gave M n) us gs -> results Ps (map fst gs).
Proof.
  intros M n X us Ps gs H. revert gs. induction H as [|u P us Ps H Tail IH]; intros gs Spent F.
  - inversion F. constructor.
  - cbn [all_spent] in Spent. destruct (spent u) eqn:Su; [cbn [joined] in Spent | discriminate Spent].
    inversion F as [|u' g us' gs' (j & L & R) Fs]; subst. cbn [map]. constructor; [|exact (IH _ Spent Fs)].
    destruct (operand_contract _ _ _ _ _ H j L) as (o & R' & Pf).
    rewrite (ends_unique _ _ _ _ _ R' R) in Pf. destruct Pf as (_ & d & _ & Pf). exact Pf.
Qed.

Definition all_orders {A} us (k : list rv -> exec A) Q E s :=
  forall order, Permutation order us ->
    (exists run, arranged A us order run) /\
    forall run, arranged A us order run -> wp (run k) Q E s.

Theorem argument_orders : forall A platform us (k : list rv -> exec A) M n X Ps Q E,
  contracts M n X us Ps -> all_spent us = [] ->
  (forall j rs, n <= j -> results Ps rs -> wp (k rs) Q E (State M j)) ->
  (forall j e, n <= j -> X e -> E (State M j) e) ->
  wp (operands platform false us k) Q E (State M n) /\ all_orders us k Q E (State M n).
Proof.
  intros A platform us k M n X Ps Q E H Spent Done Fail.
  split.
  - unfold operands. destruct (interfere us).
    + apply wp_each_order.
      * unfold free. rewrite Spent. reflexivity.
      * exact (contracts_safe _ _ _ _ _ E H Spent Fail).
      * intros gs Gs. pose proof (contracts_results _ _ _ _ _ _ H Spent Gs) as R.
        rewrite (spread_applies _ _ _ _ (contract_length _ _ _ _ _ _ H R)). apply Done; [lia | exact R].
    + exact (ordered_arguments A _ _ _ (source_order A us) _ _ _ _ H n k Q E (le_n n) Done Fail).
  - intros order Perm. split; [now apply every_order|].
    intros run Plan. exact (ordered_arguments A _ _ _ Plan _ _ _ _ H n k Q E (le_n n) Done Fail).
Qed.

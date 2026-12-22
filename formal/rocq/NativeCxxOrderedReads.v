From Stdlib Require Import List Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxOperandProducts NativeCxxOperandSelection.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

(* The argument expressions end before the moves into the parameters.
   Capture the threshold for each read on the actual entry state. *)
Definition reads_operand s u :=
  wp (act u) (fun t _ => t = s) (fun _ _ => False) s.

Lemma all_reads_end : forall s us, Forall (reads_operand s) us ->
  exists h, forall d, h <= d -> Forall (inspection d s) us.
Proof.
  intros s us H. induction H as [|u us Head Tail IH].
  - exists 0. intros. constructor.
  - destruct Head as ([t r|t x| |] & (j & Read) & Post); try contradiction.
    subst t. destruct IH as (k & Next).
    exists (Nat.max j k). intros d D. constructor.
    + left. exists r. apply Read. lia.
    + apply Next. lia.
Qed.

Lemma select_reads : forall pick us k Q X s,
  Forall (reads_operand s) us ->
  wp (in_turn false us k) Q X s -> wp (selected pick us k) Q X s.
Proof.
  intros pick us k Q X s Reads (o & (j & Run) & Post).
  destruct (all_reads_end _ _ Reads) as (h & Ready).
  destruct (selected_run pick us k s) as (order & run & Plan & Chosen).
  exists o. split; [|exact Post]. exists (Nat.max j h).
  intros d D. rewrite Chosen, (inspect_order _ _ _ _ Plan _ _ (Ready d ltac:(lia))).
  apply Run. lia.
Qed.

(* Pass each result to the continuation once. Along the way establish
   that no evaluation raised, consumed storage or changed an input. *)
Definition read_then (s t : state) (P : Prop) := t = s /\ P.

Fixpoint feed_reads (us : list operand) (k : list rv -> exec rv) Q X s : Prop :=
  match us with
  | [] => wp (k []) Q X s
  | u :: rest =>
      wp (act u)
        (fun t a => read_then s t (feed_reads rest (fun rs => k (a :: rs)) Q X s))
        (fun _ _ => False) s
  end.

Lemma fed_reads : forall us k Q X s,
  feed_reads us k Q X s -> Forall (reads_operand s) us /\ wp (in_turn false us k) Q X s.
Proof.
  induction us as [|u us IH]; intros k Q X s H; [split; [constructor|exact H]|].
  cbn [feed_reads] in H.
  destruct H as ([t a|t e| |] & Run & Post); try contradiction.
  destruct Post as [-> Rest].
  destruct (IH _ _ _ _ Rest) as [Reads Next].
  split.
  - constructor; [exists (Returned s a); split; [exact Run | reflexivity] | exact Reads].
  - cbn [in_turn]. apply wp_chain. exists (Returned s a). split; [exact Run|exact Next].
Qed.

Lemma read_orders : forall pick us k Q X s,
  feed_reads us k Q X s -> wp (selected pick us k) Q X s.
Proof. intros. apply fed_reads in H as [Reads Next]. exact (select_reads _ _ _ _ _ _ Reads Next). Qed.


Lemma fed_results : forall us k Q X s rs,
  feed_reads us k Q X s -> Forall2 (fun u r => ends (act u) s (Returned s r)) us rs -> wp (k rs) Q X s.
Proof.
  induction us as [|u us IH]; intros k Q X s rs H F; inversion F as [|u' r us' rs' R Fs]; subst; [exact H|].
  cbn [feed_reads] in H. destruct H as ([t a|t e| |] & Run & Post); try contradiction.
  destruct Post as [-> Rest].
  pose proof (ends_unique _ _ _ _ _ R Run) as Same. injection Same as ->.
  exact (IH (fun rs => k (a :: rs)) Q X s rs' Rest Fs).
Qed.
(* The reads in whichever order the platform takes: from any later counter,
   since the group asks the platform at a counter of its own. *)
Theorem any_order_reads : forall E us k Q X M n,
  free false us = true ->
  (forall j, n <= j -> feed_reads us k Q X (State M j)) -> wp (among E false us k) Q X (State M n).
Proof.
  intros E us k Q X M n F H.
  apply wp_still_order; [exact F | |].
  - apply Forall_forall. intros u I j L.
    destruct (fed_reads _ _ _ _ _ (H j L)) as [Reads _].
    destruct (proj1 (Forall_forall _ _) Reads u I) as ([t r|t e| |] & Run & Post); try contradiction. subst t.
    exists (Returned (State M j) r). split; [exact Run | reflexivity].
  - intros rs Rs. exact (fed_results us k Q X _ rs (H (S n) ltac:(lia)) Rs).
Qed.

Example reads_reject_undefined : forall s, ~ reads_operand s (Operand Action undefined []).
Proof. intros s (o & (d & Run) & Post). specialize (Run d (le_n d)). injection Run as <-. exact Post. Qed.

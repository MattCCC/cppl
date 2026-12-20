From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations
  NativeCxxArgumentOrder NativeCxxOperandSelection.
From CppL Require Import NativeKernelOperandChoice.
From CppL Require Import NativeKernelAdaptiveOrder.
From CppL Require Import NativeKernelScriptedOrder.
From CppL Require Import NativeKernelOrderBallots.
From CppL Require Import NativeKernelOrderCompiler.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


(* Finitely many positional scripts give a single bound even when the
   actual policy observes intermediate states. No extraction of witnesses
   from Prop into Type or choice principle is needed. *)
Lemma common_tail : forall (T : Type) (xs : list T) (P : T -> nat -> Prop),
  (forall x, In x xs -> exists n, forall d, n <= d -> P x d) ->
  exists n, forall d, n <= d -> forall x, In x xs -> P x d.
Proof.
  intros T xs P. induction xs as [|x xs IH];intros All.
  - exists 0. intros d High y Bad. contradiction.
  - destruct (All x (or_introl eq_refl)) as [m Head].
    destruct (IH (fun y Hy => All y (or_intror Hy))) as [n Tail].
    exists (Nat.max m n). intros d High y [<-|InTail].
    + apply Head. lia.
    + apply Tail;[lia|assumption].
Qed.

Definition meets_exit {A} (Q : state -> A -> Prop) (E : state -> exception_kind -> Prop)
  (o : outcome state A) : Prop :=
  match o with
  | Returned t r => Q t r
  | Raised t e => E t e
  | _ => False
  end.

Definition finished_by {A} n (m : exec A) Q E s :=
  exists o, meets_exit Q E o /\ forall d, n <= d -> m d s = Some o.

Theorem finished_wp : forall A (m : exec A) Q E s,
  wp m Q E s <-> exists n, finished_by n m Q E s.
Proof.
  intros. split.
  - intros (o & [n Done] & Post). exists n,o. now split.
  - intros (n & o & Post & Done). exists o. split;[now exists n|assumption].
Qed.

Lemma finished_after : forall A (m : exec A) Q E s n,
  finished_by n m Q E s -> forall j, n <= j -> finished_by j m Q E s.
Proof.
  intros * (o & Post & Done) j High. exists o. split;[assumption|].
  intros. apply Done. lia.
Qed.

Lemma finished_same : forall A (m m' : exec A) Q E s n,
  finished_by n m Q E s -> (forall d, n <= d -> m d s = m' d s) ->
  finished_by n m' Q E s.
Proof.
  intros * (o & Post & Done) Same. exists o. split;[assumption|].
  intros d High. now rewrite <- Same,Done.
Qed.

Definition common_finish {A} n us (k : list rv -> exec A) Q E s :=
  forall order run, arranged A us order run -> finished_by n (run k) Q E s.

Theorem ballot_finish : forall A n us (k : list rv -> exec A) Q E s,
  common_finish n us k Q E s <->
  forall plan, In plan (ballots (length us)) -> finished_by n (compile_plan A plan us k) Q E s.
Proof.
  intros. split.
  - intros All plan _. exact (All _ _ (compiled_arrangement A plan us)).
  - intros Check order run Arr.
    destruct (compiled_surjection _ _ _ _ Arr) as (plan & Good & _ & Same).
    apply (finished_same _ _ _ _ _ _ _ (Check plan (proj2 (ballot_membership _ _) Good))).
    intros. apply Same.
Qed.

Theorem orders_common_finish : forall A us (k : list rv -> exec A) Q E s,
  all_orders us k Q E s <-> exists n, common_finish n us k Q E s.
Proof.
  intros. split.
  - intros All.
    destruct (common_tail _ (ballots (length us))
      (fun p d => finished_by d (compile_plan A p us k) Q E s)) as [n At].
    + intros p _. pose proof (compiled_arrangement A p us) as Run.
      pose proof (proj2 (All _ (plan_permutation p us)) _ Run) as W.
      apply finished_wp in W. destruct W as [m Done].
      exists m. exact (finished_after _ _ _ _ _ _ Done).
    + exists n. apply ballot_finish. exact (At n (le_n _)).
  - intros [n All] order Perm. split;[now apply every_order|].
    intros run Arr. apply finished_wp. exists n. exact (All _ _ Arr).
Qed.

Theorem ballot_wp : forall A us (k : list rv -> exec A) Q E s,
  all_orders us k Q E s <->
  forall plan, In plan (ballots (length us)) -> wp (compile_plan A plan us k) Q E s.
Proof.
  intros. split.
  - intros All plan _. exact (proj2 (All _ (plan_permutation plan us)) _ (compiled_arrangement A plan us)).
  - intros Check order Perm. split;[now apply every_order|]. intros run Arr.
    destruct (compiled_surjection _ _ _ _ Arr) as (p & Good & _ & Same).
    destruct (proj1 (finished_wp _ _ _ _ _) (Check p (proj2 (ballot_membership _ _) Good))) as [n Done].
    apply finished_wp. exists n. eapply finished_same;[exact Done|]. intros. apply Same.
Qed.

Theorem adaptive_finish_point : forall A n us (k : list rv -> exec A) Q E s,
  common_finish n us k Q E s -> forall pick d, n <= d ->
  exists o, adaptive_order A pick us k d s = Some o /\ meets_exit Q E o.
Proof.
  intros * All pick d High.
  destruct (adaptive_arranged A pick us d s) as (order & run & Arr & _ & Eq).
  destruct (All _ _ Arr) as (o & Post & Done).
  exists o. split;[now rewrite Eq,Done|assumption].
Qed.

Theorem adaptive_uniform : forall A us (k : list rv -> exec A) Q E s,
  all_orders us k Q E s ->
  exists n, forall pick d, n <= d ->
  exists o, adaptive_order A pick us k d s = Some o /\ meets_exit Q E o.
Proof.
  intros * All. apply orders_common_finish in All. destruct All as [n All].
  exists n. exact (adaptive_finish_point _ _ _ _ _ _ _ All).
Qed.

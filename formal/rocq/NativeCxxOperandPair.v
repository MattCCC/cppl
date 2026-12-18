(* A leading constant occupies its position in the result but needs
   no branch of its own. In each of the two possible action orders,
   inserting the constant between actions or last gives the same WP. *)
From Stdlib Require Import List Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeCxxOperands NativeCxxPermutations NativeCxxSingleAction NativeCxxOperandSelection NativeCxxOperandSplits.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma insert_first : forall pick kind r names b c k Q X s,
  branches 2 [b; c] (fun rs => k (r :: rs)) Q X s ->
  wp (selected pick [Operand kind (NativeCxxMachine.ret r) names; b; c] k) Q X s.
Proof.
  intros pick kind r names b c k Q X s H.
  apply selected_branches.
  cbn [branches each_split length app act put_result firstn skipn] in H |- *.
  split; [apply wp_ret; exact H |]. destruct H as [B [C _]].
  split; [|split; [|exact I]].
  - eapply wp_mono; [exact B| |auto].
    intros t x [Next _]. split; [apply wp_ret; auto|]. split; [|exact I].
    eapply wp_mono; [exact Next| |auto]. intros u y End. split; [now apply wp_ret|exact I].
  - eapply wp_mono; [exact C| |auto].
    intros t x [Next _]. split; [apply wp_ret; auto|]. split; [|exact I].
    eapply wp_mono; [exact Next| |auto]. intros u y End. split; [now apply wp_ret|exact I].
Qed.

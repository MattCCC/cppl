(* A finite argument list suffices to check order choices even when an
   argument consumes a local object. Each branch continues in the store
   left by that argument, with the result in its original position. *)
From Stdlib Require Import List Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeCxxOperands NativeCxxPermutations NativeCxxSingleAction NativeCxxOperandSelection.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Fixpoint each_split (P : list operand -> operand -> list operand -> Prop)
    (prefix pending : list operand) :=
  match pending with
  | [] => True
  | u :: us => P prefix u us /\ each_split P (prefix ++ [u]) us
  end.

Lemma split_holds : forall P xs u ys prefix,
  each_split P prefix (xs ++ u :: ys) -> P (prefix ++ xs) u ys.
Proof.
  intros P xs. induction xs as [|a xs IH]; intros u ys prefix [Here Rest].
  - now rewrite app_nil_r.
  - specialize (IH u ys (prefix ++ [a]) Rest). now rewrite <- app_assoc in IH.
Qed.

Fixpoint branches (n : nat) (us : list operand) (k : list rv -> exec rv)
    (Q : state -> rv -> Prop) (X : state -> exception_kind -> Prop) (s : state) :=
  match n with
  | 0 => wp (k []) Q X s
  | S m =>
      each_split (fun left u right =>
        wp (act u) (fun t r => branches m (left ++ right)
          (fun rs => k (put_result (length left) r rs)) Q X t) X s) [] us
  end.

Lemma run_branch : forall us order run, arranged rv us order run ->
  forall k Q X s, branches (length us) us k Q X s -> wp (run k) Q X s.
Proof.
  intros us order run Plan. induction Plan as [|left u right rest run Pick IH];
    intros k Q X s H; [exact H|].
  replace (length (left ++ u :: right)) with (S (length (left ++ right))) in H
    by (rewrite !app_length; cbn; lia).
  cbn [branches] in H.
  pose proof (split_holds _ left u right [] H) as One.
  apply wp_chain. eapply wp_mono; [exact One| |auto].
  intros t r More. exact (IH _ _ _ _ More).
Qed.

Theorem selected_branches : forall pick us k Q X s,
  branches (length us) us k Q X s -> wp (selected pick us k) Q X s.
Proof.
  intros pick us k Q X s Ready. apply wp_selected.
  intros order P. split; [now apply every_order|].
  intros run Plan. exact (run_branch _ _ _ Plan k Q X s Ready).
Qed.

(* Avoid expanding equivalent branches at calls where at most one
   argument changes the store or has a result that depends on it. *)
Theorem selected_single : forall pick us k Q X s,
  one_action us -> wp (in_turn false us k) Q X s -> wp (selected pick us k) Q X s.
Proof.
  intros pick us k Q X s One [o [[d End] Post]].
  destruct (selected_run pick us k s) as (order & run & Plan & Run).
  exists o. split; [|exact Post]. exists d. intros j Le.
  rewrite Run, (single_action_order _ _ _ _ Plan One). now apply End.
Qed.

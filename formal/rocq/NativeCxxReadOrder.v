(* If a read fails, reordering it with other reads cannot hide the
   failure. When all succeed, even the allocator counter is unchanged.
   No invariance under changes to the store is needed. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition inspection d s (u : operand) :=
  (exists r, act u d s = Some (Returned s r)) \/ act u d s = Some Undefined.

Lemma inspect_first : forall A left u right d s,
  Forall (inspection d s) left -> inspection d s u ->
  forall k : list rv -> exec A,
  in_turn false (left ++ u :: right) k d s =
    chain (act u) (fun r => in_turn false (left ++ right)
      (fun rs => k (put_result (length left) r rs))) d s.
Proof.
  intros A left u right d s H U.
  induction H as [|x xs X Rest IH]; intros k; [reflexivity|].
  cbn [app in_turn]. unfold chain at 1.
  destruct X as [[a One]|Bad].
  - rewrite One. rewrite IH. unfold chain at 1 2.
    destruct U as [[b Two]|Bad]; [rewrite Two|now rewrite Bad].
    unfold chain at 1. rewrite One. reflexivity.
  - rewrite Bad. unfold chain at 1.
    destruct U as [[b Two]|Fail]; [rewrite Two|now rewrite Fail].
    unfold chain at 1. now rewrite Bad.
Qed.

Theorem inspect_order : forall A us order run,
  arranged A us order run -> forall d s,
  Forall (inspection d s) us -> forall k, run k d s = in_turn false us k d s.
Proof.
  intros A us order run Plan. induction Plan as [|left u right rest run P IH];
    intros d s H k; [reflexivity|].
  apply Forall_app in H as [L Tail]. inversion Tail as [|x xs One R]; subst.
  rewrite (inspect_first A _ _ _ _ _ L One). unfold chain at 1 2.
  destruct One as [[a Read]|Bad]; [rewrite Read|now rewrite Bad].
  apply IH. now apply Forall_app.
Qed.

Theorem inspected_arguments : forall A us (k : list rv -> exec A) Q E s,
  (forall d, Forall (inspection d s) us) ->
  wp (in_turn false us k) Q E s -> all_orders us k Q E s.
Proof.
  intros A us k Q E s H [o [[n More] Post]] order Perm.
  split; [now apply every_order|]. intros run Plan.
  exists o. split; [|exact Post]. exists n. intros d Le.
  now rewrite (inspect_order _ _ _ _ Plan _ _ (H d)), More.
Qed.

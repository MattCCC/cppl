From Stdlib Require Import List.
From CppL Require Import NativeCxxValue NativeCxxMachine.
Import ListNotations.
Local Open Scope exec_scope.

(* A successful read rules out the null origin. The generation of
   every indexed place still comes from the live backing object. *)
Lemma backed_span_places : forall M sp v f n, fetch M sp = Some v ->
  span_places sp f n =
    (q <- part sp (PIdx 0) ;
     ret (map (fun i => Place (root sp) (version q) (path sp ++ [PIdx i])) (seq f n))).
Proof.
  intros M [a g [|st tail]] v f n F; [reflexivity|]. destruct st; try reflexivity.
  unfold fetch in F. cbn [root path] in F. destruct (lookup a M) as [c|]; [|discriminate].
  destruct (current _ _); [destruct (contents c)|]; discriminate.
Qed.

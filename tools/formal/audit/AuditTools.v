(* Reading theorems mechanically: what a theorem assumes, whether that can be
   met, and whether it says more than it assumes. Used by the files
   verify_native_obligations.sh generates. *)
From Stdlib Require Import List.

(* `exists` in place of every quantifier and premise of a statement: what a
   witness of its premises has to prove. *)
Ltac premises_of T :=
  lazymatch T with
  | forall x : ?A, @?B x =>
      let y := fresh "y" in
      let body := constr:(fun y : A => ltac:(let b := eval cbv beta in (B y) in let r := premises_of b in exact r)) in
      constr:(@ex A body)
  | _ => constr:(True)
  end.
Abbreviation satisfiable P := ltac:(let T := eval hnf in P in let r := premises_of T in exact r) (only parsing).

(* Whether the conclusion holds trivially, is one of the premises, also under
   quantifiers, or the premises contradict one another on their face. *)
Ltac premise_closes :=
  intros;
  solve [ assumption | contradiction | discriminate | congruence
        | match goal with H : _ |- _ => solve [eapply H; eassumption | eapply H; eauto 2] end ].
(* `hnf` would normalize the conclusion under the products and so hide that it
   is a premise: a statement is opened one definition at a time. *)
Ltac follows_from_its_premises := first [ premise_closes | red; premise_closes | red; red; premise_closes ].
(* assert_fails would do nothing here: no goal is left for its failure. *)
Ltac says_more :=
  tryif (assert_succeeds follows_from_its_premises) then fail 1 "the conclusion says no more than the premises" else idtac.

(* The relations a theorem is conditional on and the ones it concludes, one
   line each, through quantifiers, conjunctions and existentials. A relation
   that is a variable is `abstract`. *)
Ltac head_of T := lazymatch T with ?f _ => head_of f | _ => T end.
Ltac each_relation P k :=
  lazymatch P with
  | ?A /\ ?B => each_relation A k; each_relation B k
  | @ex ?A ?B => each_relation (forall x : A, B x) k
  | forall x : ?A, @?B x =>
      let y := fresh "y" in
      let walked := constr:(fun y : A => ltac:(let b := eval cbv beta in (B y) in each_relation b k; exact I)) in idtac
  | _ => let h := head_of P in k h
  end.
Tactic Notation "report" string(name) :=
  intros;
  try match goal with
      | H : ?P |- _ =>
          lazymatch type of P with
          | Prop => each_relation P ltac:(fun h => first [is_var h; idtac "premise" name "abstract" | idtac "premise" name h])
          end; fail
      end;
  lazymatch goal with
  | |- ?G => each_relation G ltac:(fun h => first [is_var h; idtac "conclusion" name "abstract" | idtac "conclusion" name h])
  end.

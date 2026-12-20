From Stdlib Require Import Bool Arith Lia.
Local Open Scope nat_scope.

(* The upper endpoint is known to succeed. Every smaller depth
   than the lower endpoint has already been ruled out. *)
Definition increasing_test (test : nat -> bool) :=
  forall d e, d <= e -> test d = true -> test e = true.

Definition first_success (test : nat -> bool) d :=
  test d = true /\ forall e, e < d -> test e = false.

Fixpoint narrow_depth (test : nat -> bool) rounds lo hi :=
  match rounds with
  | 0 => lo
  | S k =>
      if lo <? hi then
        let mid := (lo+hi)/2 in
        if test mid then narrow_depth test k lo mid
        else narrow_depth test k (S mid) hi
      else lo
  end.

Definition search_depth (test : nat -> bool) cap :=
  if test cap then Some (narrow_depth test (S (Nat.log2 (S cap))) 0 cap) else None.

Theorem first_depth_unique : forall test d e,
  first_success test d -> first_success test e -> d = e.
Proof.
  intros * [A Less] [B Earlier]. destruct (Nat.lt_trichotomy d e) as [Lt|[Eq|Gt]].
  - rewrite (Earlier d Lt) in A. discriminate.
  - exact Eq.
  - rewrite (Less e Gt) in B. discriminate.
Qed.

Theorem first_depth_cut : forall test d, increasing_test test -> first_success test d ->
  forall e, test e = true <-> d <= e.
Proof.
  intros * Inc [Hit Small] e;split.
  - intro Good. destruct (Nat.lt_ge_cases e d) as [Lt|Ge];[|assumption].
    rewrite (Small _ Lt) in Good. discriminate.
  - intro Le. exact (Inc _ _ Le Hit).
Qed.

Theorem narrow_depth_correct : forall test, increasing_test test ->
  forall rounds lo hi, lo <= hi -> hi < lo + 2^rounds ->
  (forall n, n < lo -> test n = false) -> test hi = true ->
  first_success test (narrow_depth test rounds lo hi).
Proof.
  intros test Inc rounds. induction rounds as [|k IH];intros lo hi Le Size Past Hit.
  - cbn [Nat.pow] in Size. assert (lo = hi) by lia. subst hi. exact (conj Hit Past).
  - cbn [narrow_depth]. destruct (lo <? hi) eqn:Cmp.
    + apply Nat.ltb_lt in Cmp. rewrite Nat.pow_succ_r' in Size.
      assert (Pos : 2 <> 0) by discriminate.
      pose proof (Nat.div_mod (lo+hi) 2 Pos) as Div.
      pose proof (Nat.mod_upper_bound (lo+hi) 2 Pos) as Rem.
      destruct (test ((lo+hi)/2)) eqn:Mid.
      * apply IH;try assumption;lia.
      * apply IH;try assumption;try lia.
        intros n Small. destruct (test n) eqn:Test;[|reflexivity].
        assert (LeMid : n <= (lo+hi)/2) by lia.
        rewrite (Inc _ _ LeMid Test) in Mid. discriminate.
    + apply Nat.ltb_ge in Cmp. assert (lo = hi) by lia. subst hi. exact (conj Hit Past).
Qed.

Theorem search_depth_exact : forall test, increasing_test test -> forall cap d,
  search_depth test cap = Some d <-> first_success test d /\ d <= cap.
Proof.
  intros test Inc cap d. unfold search_depth. destruct (test cap) eqn:Hit.
  - assert (Bound : cap < 0 + 2 ^ S (Nat.log2 (S cap))).
    { pose proof (Nat.log2_spec (S cap) (Nat.lt_0_succ cap)) as [Lo Hi]. lia. }
    pose proof (narrow_depth_correct _ Inc _ _ _ (Nat.le_0_l _) Bound
      (fun n Less => False_rect _ (Nat.nlt_0_r _ Less)) Hit) as First.
    split.
    + injection 1 as <-. split;[exact First|]. exact (proj1 (first_depth_cut _ _ Inc First cap) Hit).
    + intros [Other _]. f_equal. exact (first_depth_unique _ _ _ First Other).
  - split;[discriminate|]. intros [[Done _] Le]. rewrite (Inc _ _ Le Done) in Hit. discriminate.
Qed.

Theorem search_depth_none : forall test, increasing_test test -> forall cap,
  search_depth test cap = None <-> forall d, d <= cap -> test d = false.
Proof.
  intros test Inc cap. unfold search_depth. destruct (test cap) eqn:Hit.
  - split;[discriminate|]. intro All. rewrite (All _ (le_n _)) in Hit. discriminate.
  - split;[|reflexivity]. intros _ d Le. destruct (test d) eqn:Try;[|reflexivity].
    rewrite (Inc _ _ Le Try) in Hit. discriminate.
Qed.

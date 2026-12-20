#!/usr/bin/env bash
# Evaluate the import correspondences in the pinned MathComp environment.
# Only C++L proof replay can establish an imported target.
set -euo pipefail
export LC_ALL=C
work=$(mktemp -d "${1:?scratch}/bridges.XXXXXXXX")
rocq top -quiet > "$work/log" 2>&1 <<'ROCQ'
From Stdlib Require Import ZArith NArith PeanoNat Lia POrderedType.
Lemma binary_nat :
  (forall n, N.of_nat (N.to_nat n) = n) /\
  (forall n, N.to_nat (N.of_nat n) = n) /\
  (forall x y, N.to_nat (x + y) = N.to_nat x + N.to_nat y) /\
  (forall x y, N.to_nat (x * y) = N.to_nat x * N.to_nat y) /\
  (forall x y, N.to_nat (x - y) = N.to_nat x - N.to_nat y) /\
  (forall x y, N.to_nat (x / y) = N.to_nat x / N.to_nat y) /\
  (forall x y, N.to_nat (x mod y) = N.to_nat x mod N.to_nat y) /\
  (forall x, N.to_nat (N.succ x) = S (N.to_nat x)) /\
  (forall x, N.to_nat (N.pred x) = Nat.pred (N.to_nat x)).
Proof.
  repeat split.
  - exact N2Nat.id.
  - exact Nat2N.id.
  - exact N2Nat.inj_add.
  - exact N2Nat.inj_mul.
  - exact N2Nat.inj_sub.
  - exact N2Nat.inj_div.
  - exact N2Nat.inj_mod.
  - exact N2Nat.inj_succ.
  - exact N2Nat.inj_pred.
Qed.
Lemma positive_carrier :
  (forall p, 0 < Pos.to_nat p) /\
  (forall p, Pos.of_nat (Pos.to_nat p) = p) /\
  (forall n, n <> 0 -> Pos.to_nat (Pos.of_nat n) = n) /\
  (forall p, Pos.to_nat (xI p) = S (2 * Pos.to_nat p)) /\
  (forall p, Pos.to_nat (xO p) = 2 * Pos.to_nat p) /\
  (forall x y, Pos.to_nat (x + y) = Pos.to_nat x + Pos.to_nat y) /\
  (forall x y, Pos.to_nat (x * y) = Pos.to_nat x * Pos.to_nat y) /\
  (forall p, Pos.to_nat (Pos.succ p) = S (Pos.to_nat p)).
Proof.
  repeat split.
  - exact Pos2Nat.is_pos.
  - exact Pos2Nat.id.
  - exact Nat2Pos.id.
  - exact Pos2Nat.inj_xI.
  - exact Pos2Nat.inj_xO.
  - exact Pos2Nat.inj_add.
  - exact Pos2Nat.inj_mul.
  - exact Pos2Nat.inj_succ.
Qed.
Lemma order_and_sub :
  (forall x y, (x <= y)%N <-> N.to_nat x <= N.to_nat y) /\
  (forall x y, (x < y)%N <-> N.to_nat x < N.to_nat y) /\
  (forall x y, (x <= y)%positive <-> Pos.to_nat x <= Pos.to_nat y) /\
  (forall x y, (x < y)%positive <-> Pos.to_nat x < Pos.to_nat y) /\
  (forall x y, Pos.to_nat (x - y) = Nat.max 1 (Pos.to_nat x - Pos.to_nat y)).
Proof.
  repeat split; intros; lia.
Qed.
Lemma signed_constructors p :
  Zpos p = Z.of_nat (Pos.to_nat p) /\ Zneg p = (- Z.of_nat (Pos.to_nat p))%Z.
Proof. split; lia. Qed.
Lemma zero_divisor :
  (forall n, Nat.div n 0 = 0 /\ Nat.modulo n 0 = n) /\
  (forall n, Z.quot n 0 = 0%Z /\ Z.rem n 0 = n).
Proof.
  split.
  - intro n. split. apply Nat.div_0_r. apply Nat.mod_0_r.
  - intros [|p|p]; split; reflexivity.
Qed.
Lemma divides_nat d n : Nat.divide d n <-> Nat.modulo n d = 0.
Proof.
  destruct d.
  - rewrite Nat.mod_0_r. unfold Nat.divide. split.
    + intros [q H]. lia.
    + intro H. exists 0. lia.
  - symmetry. apply Nat.mod_divide. lia.
Qed.
Lemma divides_binary d n : (d | n)%N <-> N.modulo n d = 0%N.
Proof.
  destruct d.
  - rewrite N.mod_0_r. unfold N.divide. split.
    + intros [q H]. lia.
    + intro H. exists 0%N. lia.
  - symmetry. apply N.mod_divide. lia.
Qed.
Lemma divides_signed d n : (d | n)%Z <-> Z.rem n d = 0%Z.
Proof.
  destruct (Z.eq_dec d 0) as [-> | H].
  - rewrite (proj2 (proj2 zero_divisor n)). unfold Z.divide. split.
    + intros [q H]. lia.
    + intro H. exists 0%Z. lia.
  - symmetry. exact (Z.rem_divide _ _ H).
Qed.
(* SCHEMA-037, SCHEMA-044. For negative divisors use the positive
   divisor on both negated arguments. At zero preserve the dividend. *)
Module ScalarModels.
Open Scope Z_scope.
Lemma floor_pair (a b : Z) :
  (a / b, a mod b) =
  if b <? 0 then ((-a) / (-b), - ((-a) mod (-b))) else (a / b, a mod b).
Proof.
  destruct (b <? 0) eqn:E; [|reflexivity].
  apply Z.ltb_lt in E.
  rewrite Z.div_opp_opp, Z.mod_opp_opp by lia. now rewrite Z.opp_involutive.
Qed.
Lemma positive_divisor a b q r :
  0 < b -> a = b*q+r -> 0 <= r < b -> (q,r) = (a/b,a mod b).
Proof.
  intros. f_equal.
  - apply Z.div_unique with r; auto.
  - apply Z.mod_unique with q; auto.
Qed.
Lemma zero_pair a : (a / 0, a mod 0) = (0,a).
Proof. rewrite Z.div_0_r, Z.mod_0_r. reflexivity. Qed.
Lemma integer_parity a :
  (Z.Even a <-> a mod 2 = 0) /\ (Z.Odd a <-> a mod 2 = 1).
Proof.
  unfold Z.Even, Z.Odd. split; split.
  - intros [x H]. symmetry. apply Z.mod_unique with x; lia.
  - intro E. exists (a / 2). pose proof (Z.div_mod a 2). lia.
  - intros [x H]. symmetry. apply Z.mod_unique with x; lia.
  - intro E. exists (a / 2). pose proof (Z.div_mod a 2). lia.
Qed.
Lemma casts (x : N) : Z.of_N x = Z.of_nat (N.to_nat x).
Proof. lia. Qed.
Close Scope Z_scope.
Lemma nat_parity a :
  (Nat.Even a <-> a mod 2 = 0) /\ (Nat.Odd a <-> a mod 2 = 1).
Proof.
  unfold Nat.Even, Nat.Odd. split; split.
  - intros [x H]. symmetry. apply Nat.mod_unique with x; lia.
  - intro E. exists (a / 2). pose proof (Nat.div_mod a 2). lia.
  - intros [x H]. symmetry. apply Nat.mod_unique with x; lia.
  - intro E. exists (a / 2). pose proof (Nat.div_mod a 2). lia.
Qed.
Lemma binary_parity a :
  (N.Even a <-> (a mod 2 = 0)%N) /\ (N.Odd a <-> (a mod 2 = 1)%N).
Proof.
  unfold N.Even, N.Odd. split; split.
  - intros [x H]. symmetry. apply N.mod_unique with x; lia.
  - intro E. exists (a / 2)%N. pose proof (N.div_mod a 2). lia.
  - intros [x H]. symmetry. apply N.mod_unique with x; lia.
  - intro E. exists (a / 2)%N. pose proof (N.div_mod a 2). lia.
Qed.
Lemma from_nat n : Pos.to_nat (Pos.of_nat n) = if n =? 0 then 1 else n.
Proof. destruct n; [reflexivity|]. exact (Nat2Pos.id (S n) (Nat.neq_succ_0 n)). Qed.
Lemma pred_pos p : Pos.to_nat (Pos.pred p) =
  if Pos.to_nat p <=? 1 then 1 else Pos.to_nat p - 1.
Proof.
  destruct (Pos.to_nat p <=? 1) eqn:E.
  - apply Nat.leb_le in E. assert (p = 1%positive) by lia. now subst.
  - apply Nat.leb_gt in E. rewrite Pos2Nat.inj_pred by lia. lia.
Qed.
Lemma divides_pos p q :
  Pos.divide p q <-> Nat.divide (Pos.to_nat p) (Pos.to_nat q).
Proof.
  unfold Pos.divide, Nat.divide. split.
  - intros [r Hr]. exists (Pos.to_nat r). rewrite Hr. apply Pos2Nat.inj_mul.
  - intros [r Hr]. assert (r <> 0) by (intro H; rewrite H in Hr; lia).
    exists (Pos.of_nat r). apply Pos2Nat.inj. rewrite Pos2Nat.inj_mul, Nat2Pos.id by assumption. exact Hr.
Qed.
Lemma aliases :
  Positive_as_OT.le = Pos.le /\ Positive_as_DT.le = Pos.le /\
  Positive_as_OT.lt = Pos.lt /\ Positive_as_DT.lt = Pos.lt /\
  Positive_as_OT.min = Pos.min /\ Positive_as_DT.min = Pos.min /\
  Positive_as_OT.max = Pos.max /\ Positive_as_DT.max = Pos.max /\
  Positive_as_OT.succ = Pos.succ /\ Positive_as_DT.succ = Pos.succ /\
  Positive_as_OT.add = Pos.add /\ Positive_as_DT.add = Pos.add /\
  Positive_as_OT.mul = Pos.mul /\ Positive_as_DT.mul = Pos.mul /\
  Positive_as_OT.sub = Pos.sub /\ Positive_as_DT.sub = Pos.sub /\
  Positive_as_OT.pred = Pos.pred /\ Positive_as_DT.pred = Pos.pred /\
  Positive_as_OT.compare = Pos.compare /\ Positive_as_DT.compare = Pos.compare /\
  Positive_as_OT.leb = Pos.leb /\ Positive_as_DT.leb = Pos.leb /\
  Positive_as_OT.ltb = Pos.ltb /\ Positive_as_DT.ltb = Pos.ltb /\
  Positive_as_OT.eqb = Pos.eqb /\ Positive_as_DT.eqb = Pos.eqb /\
  Positive_as_OT.divide = Pos.divide /\ Positive_as_DT.divide = Pos.divide.
Proof. repeat split; reflexivity. Qed.
Definition compare_labels (a b : nat) :=
  if Nat.ltb a b then Lt else if Nat.eqb a b then Eq else Gt.
Lemma compare_nat a b : Nat.compare a b = compare_labels a b.
Proof.
  unfold compare_labels. destruct (Nat.ltb_spec a b), (Nat.eqb_spec a b);
    first [apply Nat.compare_eq_iff | apply Nat.compare_lt_iff | apply Nat.compare_gt_iff]; lia.
Qed.
Lemma compare_pos p q : Pos.compare p q = compare_labels (Pos.to_nat p) (Pos.to_nat q).
Proof. rewrite <- compare_nat. exact (Pos2Nat.inj_compare p q). Qed.
Lemma compare_bin a b : N.compare a b = compare_labels (N.to_nat a) (N.to_nat b).
Proof. rewrite <- compare_nat. exact (N2Nat.inj_compare a b). Qed.
Lemma compare_int a b : Z.compare a b =
    if Z.ltb a b then Lt else if Z.eqb a b then Eq else Gt.
Proof.
  destruct (Z.ltb_spec a b), (Z.eqb_spec a b);
    first [apply Z.compare_eq_iff | apply Z.compare_lt_iff | apply Z.compare_gt_iff]; lia.
Qed.
End ScalarModels.
Print Assumptions ScalarModels.floor_pair.
Print Assumptions ScalarModels.positive_divisor.
Print Assumptions ScalarModels.zero_pair.
Print Assumptions ScalarModels.integer_parity.
Print Assumptions ScalarModels.casts.
Print Assumptions ScalarModels.nat_parity.
Print Assumptions ScalarModels.binary_parity.
Print Assumptions ScalarModels.from_nat.
Print Assumptions ScalarModels.pred_pos.
Print Assumptions ScalarModels.divides_pos.
Print Assumptions ScalarModels.aliases.
Print Assumptions ScalarModels.compare_nat.
Print Assumptions ScalarModels.compare_pos.
Print Assumptions ScalarModels.compare_bin.
Print Assumptions ScalarModels.compare_int.

(* SCHEMA-068 and SCHEMA-069. A finite list of observations is available
   for each valuation, even for an infinite carrier. Equality is a local
   hypothesis about the admitted sort, never a global choice principle. *)
From Stdlib Require Import List.
Module Observations.
Section Sort.
Context {A : Type} (eqA : forall x y : A, {x = y} + {x <> y}).
Fixpoint index (x : A) (xs : list A) : nat :=
  match xs with
  | nil => 0
  | y :: ys => if eqA x y then 0 else S (index x ys)
  end.

Definition label (xs : list A) (x : A) : Z := Z.of_nat (index x xs).

Lemma hit (xs : list A) x : In x xs -> nth_error xs (index x xs) = Some x.
Proof.
  induction xs as [|y ys IH]; simpl; [contradiction|].
  destruct (eqA x y) as [->|Hneq].
  - reflexivity.
  - intros [Heq|Hin]; [congruence|exact (IH Hin)].
Qed.

Lemma faithful xs x y : In x xs -> In y xs ->
  (label xs x = label xs y <-> x = y).
Proof.
  intros hx hy. split; [|intros ->; reflexivity].
  unfold label. intro E. apply Nat2Z.inj in E.
  pose proof (hit xs x hx) as H. rewrite E, (hit xs y hy) in H. congruence.
Qed.

Context {B : Type}.
Definition graph (xs : list A) (f : A -> B) (encode : B -> Z)
    (key : Z) : option Z :=
  if Z.ltb key 0 then None
  else option_map (fun x => encode (f x)) (nth_error xs (Z.to_nat key)).

Lemma lookup xs (f : A -> B) encode x : In x xs ->
  graph xs f encode (label xs x) = Some (encode (f x)).
Proof.
  intro H. unfold graph, label.
  destruct (Z.ltb_spec (Z.of_nat (index x xs)) 0); [lia|].
  rewrite Nat2Z.id, (hit xs x H). reflexivity.
Qed.

Lemma outside xs (f : A -> B) encode key :
  (key < 0 \/ Z.of_nat (length xs) <= key)%Z ->
  graph xs f encode key = None.
Proof.
  unfold graph. destruct (Z.ltb_spec key 0); [reflexivity|].
  intro Hbound. rewrite (proj2 (nth_error_None xs (Z.to_nat key))) by lia.
  reflexivity.
Qed.

Lemma transfer xs (f : A -> B) encode (P : Prop) :
  (forall g : Z -> option Z,
    (forall key, (key < 0 \/ Z.of_nat (length xs) <= key)%Z -> g key = None) ->
    (forall x, In x xs -> g (label xs x) = Some (encode (f x))) -> P) -> P.
Proof.
  intro checked. exact (checked _ (outside xs f encode) (lookup xs f encode)).
Qed.
End Sort.

(* Reflect equality after application using independent labels for the
   domain and codomain. A graph restricted to a single sample cannot
   discharge the hypothesis quantified over every graph. *)
Lemma equality_transfer {A B : Type} (eqA : forall x y : A, {x=y}+{x<>y})
    (eqB : forall x y : B, {x=y}+{x<>y}) (f : A -> B) (x y : A)
    (checked : forall (g : Z -> option Z) i j a b,
        g i = Some a -> g j = Some b -> i = j -> a = b) :
    x = y -> f x = f y.
Proof.
  pose (xs := x :: y :: nil).
  pose (ys := f x :: f y :: nil).
  assert (hx : In x xs) by (unfold xs; simpl; auto).
  assert (hy : In y xs) by (unfold xs; simpl; auto).
  assert (ha : In (f x) ys) by (unfold ys; simpl; auto).
  assert (hb : In (f y) ys) by (unfold ys; simpl; auto).
  intro H.
  apply (proj1 (faithful eqB ys _ _ ha hb)).
  apply (transfer eqA xs f (label eqB ys)).
  intros g _ observe.
  exact (checked g _ _ _ _ (observe x hx) (observe y hy)
    (proj2 (faithful eqA xs _ _ hx hy) H)).
Qed.
End Observations.
Print Assumptions Observations.faithful.
Print Assumptions Observations.lookup.
Print Assumptions Observations.transfer.
Print Assumptions Observations.equality_transfer.

From mathcomp Require Import all_boot.
Lemma ssr_operations :
  addn = Init.Nat.add /\ muln = Init.Nat.mul /\ subn = Init.Nat.sub /\
  (forall x y, is_true (x <= y) <-> (x <= y)%coq_nat).
Proof.
  split; first exact addnE. split; first exact mulnE. split; first exact subnE.
  intros x y. split; [exact: (elimT leP) | exact: (introT leP)].
Qed.
Lemma ssr_division m d :
  m %/ d = Nat.div m d /\ m %% d = Nat.modulo m d.
Proof.
  destruct d as [|d].
  - rewrite divn0 modn0 Nat.div_0_r Nat.mod_0_r. split; reflexivity.
  - have h : (m %% d.+1 < d.+1)%coq_nat by apply/ltP; exact: ltn_pmod.
    have e := divn_eq m d.+1.
    rewrite mulnC addnE mulnE in e.
    split. exact (Nat.div_unique _ _ _ _ h e). exact (Nat.mod_unique _ _ _ _ h e).
Qed.
Lemma ssr_bits n : n./2 = Nat.div n 2 /\ uphalf n = Nat.div (S n) 2 /\
  n.*2 = Init.Nat.mul 2 n /\ (odd n = true <-> Nat.modulo n 2 = 1).
Proof.
  rewrite -divn2 uphalfE -divn2 -mul2n mulnE.
  rewrite (proj1 (ssr_division n 2)) (proj1 (ssr_division (S n) 2)).
  rewrite -(proj2 (ssr_division n 2)) modn2. by case: (odd n).
Qed.
Print Assumptions ssr_bits.
Lemma ssr_divides d n : is_true (d %| n) <-> Nat.modulo n d = 0.
Proof.
  rewrite -divides_nat. split.
  - move/dvdnP => [q H]. exists q. by rewrite mulnE in H.
  - move=> [q H]. apply/dvdnP. exists q. by rewrite mulnE.
Qed.
Print Assumptions divides_nat.
Print Assumptions divides_binary.
Print Assumptions divides_signed.
Print Assumptions ssr_divides.
Print Assumptions binary_nat.
Print Assumptions positive_carrier.
Print Assumptions order_and_sub.
Print Assumptions signed_constructors.
Print Assumptions zero_divisor.
Print Assumptions ssr_operations.
Print Assumptions ssr_division.
ROCQ
if grep -q 'Error:\|Axioms:' "$work/log" ||
    [[ $(grep -c 'Closed under the global context' "$work/log") != 31 ]]; then
    grep -B2 -A4 -m3 'Error:\|Axioms:' "$work/log" >&2 || true
    echo "Bridge check failed, see $work/log" >&2
    exit 1
fi
echo '31 Rocq bridges closed under the global context'
